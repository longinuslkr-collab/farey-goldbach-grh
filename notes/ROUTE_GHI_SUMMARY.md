# Route G–H–I Verified Research Summary

This branch (`route-ghi`) consolidates five independently red-team-verified (`ACCEPT`) analytic and Lean 4.36.0 milestones extending the `route-f` v2.0.0 release along two complementary fronts.

## Track A — Unconditional Trilinear Möbius–Kloosterman & Truncated Goldbach

1. **G1 — Purely Elementary `6/13` Threshold & Exact 2D Unbalanced Region**
   - **Lean 4 module**: [`lean/FareyGoldbach/ElementarySixThirteenths.lean`](../lean/FareyGoldbach/ElementarySixThirteenths.lean) (namespace `MobiusKloosterman`, 21 theorems).
   - **Result**: Factored-modulus Cauchy–Schwarz (moving $\mu$ to the modulus via inverse reciprocity) combined with a Type I cutoff $r=(x-c)/3$ and joint fourth-moment estimate yields
     $$|S(X,J)| \ll_{\Phi,\theta,\varepsilon} \|\beta\|_\infty X^2 N^{-(13\theta-6)/8+\varepsilon} \qquad (6/13 < \theta \le 1/2)$$
     purely elementarily (no spectral theory, no sixth moment), with an exact 4-segment unbalanced boundary $\alpha > 2/5, \beta > f(\alpha)$, an exact $2k$-th moment obstruction at $(j,t)=(x/7, 3x/7)$, and RH truncated Goldbach up to $Y=Z=N^{7/13-\varepsilon}$ (and asymmetric $Y=N^{3/5-\varepsilon}, Z=N^{1/2+\varepsilon}$).

2. **I2a — Spectral `5/11` Threshold & RH Sharp-Cutoff Truncated Goldbach to $N^{6/11-\varepsilon}$**
   - **Proof note**: [`notes/SpectralFiveElevenths_Proof.md`](SpectralFiveElevenths_Proof.md)
   - **Lean 4 module**: [`lean/FareyGoldbach/SpectralFiveElevenths.lean`](../lean/FareyGoldbach/SpectralFiveElevenths.lean) (namespace `SpectralFiveElevenths`, 23 theorems).
   - **Result**: Grouping by $s=(d,P_*)$ to keep $(P,q)=1$, retaining the signed frequency difference $\Delta=h_1 v - h_2 u$ inside the BHM Kuznetsov trace formula (with BHM Lemma 1(a) / Bessel ODE decay covering the turning zone, Hecke merging retaining $\chi_{0,q_0}$ at ramified primes, Pascadi Lemma G/H, Kıral–Young oldforms, holomorphic forms, and the BHM Hecke-eigenbasis continuous spectrum), yields
     $$\sigma(\theta) = \frac{11\theta - 5}{8} \qquad \left(\frac{5}{11} < \theta \le \frac{6}{13}\right),$$
     strictly improving the `6/13` critical block by $-3/104$, pinpointing the `4/9` diagnostic gap at $+1/72$, and proving the RH sharp-cutoff divisor correlation asymptotic $\mathcal{R}_{Y,Z}(N) = N\widehat{f_0}(0)\mathfrak{S}(N) + O(N^{1-\sigma(\theta)+\varepsilon})$ up to $Y=Z=N^{6/11-\varepsilon}$.

## Track B — Self-Contained Quantitative GRH Reflected Chowla, Half-Goldbach & Rough Parity

3. **G2a — Self-Contained Quantitative Reflected Binary Chowla ($N(\log N)^{-1+\varepsilon}$)**
   - **Proof note**: [`notes/QuantitativeTarget3A_Proof.md`](QuantitativeTarget3A_Proof.md)
   - **Lean 4 module**: [`lean/FareyGoldbach/QuantitativeTarget3A.lean`](../lean/FareyGoldbach/QuantitativeTarget3A.lean) (namespace `QuantitativeTarget3A`, 17 theorems).
   - **Result**: Eliminates external Kátai–BSZ and preprint black boxes via a uniform exponential-moment gcd cutoff, two-sided GRH exceptional sieve, and fully self-contained Type I/II minor-arc estimates, proving $|C_N(w)| \ll_{\varepsilon,w} N(\log N)^{-1+\varepsilon}$ uniformly for all integers $N \ge 3$ under GRH.

4. **H1 — Reflected Hardy–Littlewood–Chowla / Prime–Möbius ($\pi(N)(\log N)^{-1/2+\varepsilon}$)**
   - **Proof note**: [`notes/ReflectedPrimeMoebius_Proof.md`](ReflectedPrimeMoebius_Proof.md)
   - **Lean 4 module**: [`lean/FareyGoldbach/ReflectedPrimeMoebius.lean`](../lean/FareyGoldbach/ReflectedPrimeMoebius.lean) (namespace `ReflectedPrimeMoebius`, 38 public theorems + 10 private helpers).
   - **Result**: Via a rough 4-term Vaughan identity, single-unit-slice reduction, and single-sided GRH Bonferroni exceptional sieve, proves $|S_N(w)| \le C_\varepsilon \|w\|_{\mathrm{BV}} N(\log N)^{-1/2+\varepsilon}$ and $|\sum_{p<N} \mu(N-p)| \le C'_\varepsilon \pi(N)(\log N)^{-1/2+\varepsilon}$ uniformly for all $N \ge 3$ under GRH, together with an explicit squarefree zero-hit lower bound explaining the $1/2$ barrier.

5. **I1 — Rough Reflected Prime Parity, Unrestricted Liouville & Fixed-Power Dickman Bias**
   - **Proof note**: [`notes/RoughPrimeParity_Proof.md`](RoughPrimeParity_Proof.md)
   - **Lean 4 module**: [`lean/FareyGoldbach/RoughPrimeParity.lean`](../lean/FareyGoldbach/RoughPrimeParity.lean) (namespace `RoughPrimeParity`, 28 theorems).
   - **Result**:
     - Under GRH, establishes uniform relative parity cancellation for $f \in \{\mu,\lambda\}$ on $y$-rough reflected shifts at stretched-exponential cutoffs $y = \exp((\log N)^{\alpha_0})$ ($0 < \alpha_0 < 1/2$), handling primorial density inflation $D_N(y) \ll (\log\log N)/\log y$.
     - Under GRH, establishes unrestricted ($y=1$) reflected prime–Liouville bounds $|\sum_{p<N}\lambda(N-p)| \ll_\varepsilon \pi(N)(\log N)^{-1/2+\varepsilon}$.
     - Unconditionally, proves that for every fixed power $y = N^\delta$ ($0 < \delta < 1$), $\sum_{X<N\le 2X} P_f(N, N^\delta) = -(3/2+o_\delta(1))\rho_{\mathrm{D}}(1/\delta-1)X^2/(\log X)^2 < 0$, ruling out uniform $o(\pi(N)/\log(N^\delta))$ cancellation on even integers.

## Lean 4.36.0 Unified Verification

All 5 modules are imported by [`lean/FareyGoldbach.lean`](../lean/FareyGoldbach.lean) and audited across all **127** public theorems in [`lean/tests/RouteGHIAudit.lean`](../lean/tests/RouteGHIAudit.lean) with `-DwarningAsError=true` and `--trust=0`, depending strictly on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
