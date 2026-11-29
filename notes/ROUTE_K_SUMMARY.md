# Route K Verified Research Summary (`v5.0.0`)

This branch (`route-k`) consolidates three independently cold-start-audited (`ACCEPT`) manuscripts and three Lean 4.36.0 formalization modules (**391** newly audited public theorems — **496** audited public declarations total including all helper definitions in `RouteK9Audit` — plus **335** private auxiliary lemmas under `--trust=0`), extending the `route-j` (`v4.0.0`) release to **802** cumulative audited extension theorems across `v2.0.0`–`v5.0.0`.

## Paper 7 — Asymmetric Binary Goldbach with a Logarithmically Small Prime

- **Manuscript**: *Asymmetric Binary Goldbach with a Logarithmically Small Prime* ([PDF](../paper/AsymmetricBinaryGoldbach_SmallPrime.pdf), [TeX](../paper/AsymmetricBinaryGoldbach_SmallPrime.tex), 33 pages).
- **Proof draft**: [`notes/PAPER7_ASYMMETRIC_GOLDBACH_DRAFT.md`](PAPER7_ASYMMETRIC_GOLDBACH_DRAFT.md).
- **Lean 4.36.0 module**: [`lean/FareyGoldbach/AsymmetricGoldbach.lean`](../lean/FareyGoldbach/AsymmetricGoldbach.lean) (6,380 lines, namespace `FareyGoldbach.AsymmetricGoldbach`, **44** audited public theorems grouped `9 + 5 + 10 + 12 + 8` + **130** private auxiliary lemmas; frozen commit `2a5fbd23556d19477fcd843189998fab88797074`; audit file [`lean/tests/RouteK7Audit.lean`](../lean/tests/RouteK7Audit.lean)).
- **Main Results**:
  1. **Global sharp cutoff (Theorem 1, assuming Dirichlet GRH)**: Establishes the Hardy–Littlewood asymptotic $R_M(N) = M\mathfrak{S}_2(N) + o(M)$ on a single density-one set of even targets in $[X, 2X]$, simultaneously for all $M_0 \le M \le X$ whenever $M_0/((\log X)^2(\log\log X)^4) \to \infty$, together with the uniform fixed-cutoff exceptional-set bound $E_M(X) \ll_C X (\log X)(\log(2M))^2/\sqrt{M}$ for $L^2\ell^C \le M \le X$ ($C > 4$) and an explicit tolerance bound $E_M(X;\eta)$.
  2. **Prescribed output windows and prime-gap obstruction (Theorem 2 & Proposition 2.1, assuming Dirichlet GRH)**: Establishes two sufficient regions for prescribed short output windows $[X, X+H]$ with small prime cutoff $M$ (reaching polylogarithmic windows $H \gg (\log X)^6\omega$ alongside partner cutoff $M \gg \sqrt{X}\log X (\log\log X)^2\omega$, and power-scale phase union $m > \min(1/2, 1-\theta)$), plus an unconditional consecutive-prime-gap obstruction for the unresolved region.
  3. **Zero-exception pointwise ternary Goldbach (Corollary 2.2, assuming Dirichlet GRH)**: Every sufficiently large odd integer $N$ satisfies $T_{H,M}(N) = HM\mathfrak{S}_3(N) + o(HM)$ with $p_1 \le H$, $p_2 \le M$ ($1 \le H \le N/4$, $M \le N-H$), down to $H/((\log N)^6(\log\log N)^2)\to\infty$ and $M/(\sqrt{N}\log N(\log\log N)^2)\to\infty$ (and dyadic $Y < p_2 \le 2Y$).
  4. **Unconditional classical comparison (Theorem 3, GRH-free)**: Using classical zero-density estimates, proves the global asymptotic for every fixed $\varepsilon > 0$ and $X^{2/15+\varepsilon} \le M \le X$ unconditionally.

## Paper 8 — Extremely Asymmetric Binary Goldbach in Arithmetic Progressions

- **Manuscript**: *Extremely Asymmetric Binary Goldbach in Arithmetic Progressions* ([PDF](../paper/APAsymmetricBinaryGoldbach_SmallPrime.pdf), [TeX](../paper/APAsymmetricBinaryGoldbach_SmallPrime.tex), 19 pages).
- **Proof draft**: [`notes/PAPER8_AP_ASYMMETRIC_GOLDBACH_DRAFT.md`](PAPER8_AP_ASYMMETRIC_GOLDBACH_DRAFT.md).
- **Lean 4.36.0 module**: [`lean/FareyGoldbach/APAsymmetricGoldbach.lean`](../lean/FareyGoldbach/APAsymmetricGoldbach.lean) (10,496 lines, namespace `FareyGoldbach.APAsymmetricGoldbach`, **165** audited public theorems grouped `26 + 30 + 11 + 67 + 31` + **163** private auxiliary lemmas; frozen commit `7bf05d88a65c35c62c59352c2b83e1fd892eaaf3`; audit file [`lean/tests/RouteK8Audit.lean`](../lean/tests/RouteK8Audit.lean)).
- **Main Results**:
  1. **Simultaneous sharp-cutoff asymptotic in arbitrary progressions (Theorem 1, assuming Dirichlet GRH)**: For any modulus $r \ge 1$ (prime or composite, odd or even) and any reduced classes $b_1, b_2 \bmod r$, establishes a three-term mean-square residual bound in progression coordinates, the fixed-cutoff exceptional-set bounds (including $E_{M,r}(X; b_1, b_2) \ll (X/r)\min\{1, F(M)\}$ uniformly for $1 \le r, M \le X$), and a single density-one compatible target set supporting all $M_0 \le M \le X$ whenever $F(M_0) \to 0$, with exact local factor $1$ at $p=2$ for even $r$ and $2$ for odd $r$.
  2. **Three explicit modulus regimes (Corollary 2)**:
     - Polylogarithmic moduli $r \asymp L^B$: $M_0 \gg_\omega r^3 L^2 \ell^4$.
     - Power-sized moduli $r \asymp X^\theta$ ($0 < \theta < 1/3$): $M_0 \gg_\omega r^3 L^6$.
     - Full-scale cutoff $M_0 \asymp X$: refined condition $r(\varphi(r)/r)^2 L^2 / X^{1/3} \to 0$ (recovering the $r \le X^{1/3-\varepsilon}$ power range with totient savings).

## Paper 9 — The Nine-Eighths Threshold for Unconditional Sharp-Cutoff Truncated Goldbach Correlations

- **Manuscript**: *The nine-eighths threshold for unconditional sharp-cutoff truncated Goldbach correlations* ([PDF](../paper/SpectralNineEighths_UnconditionalTruncatedGoldbach.pdf), [TeX](../paper/SpectralNineEighths_UnconditionalTruncatedGoldbach.tex), 25 pages).
- **Proof draft**: [`notes/UNCONDITIONAL_NINE_EIGHTHS_DRAFT.md`](UNCONDITIONAL_NINE_EIGHTHS_DRAFT.md).
- **Lean 4.36.0 module**: [`lean/FareyGoldbach/SpectralNineEighths.lean`](../lean/FareyGoldbach/SpectralNineEighths.lean) (3,314 lines, namespace `SpectralNineEighths`, **182** audited public theorems grouped `50 + 16 + 16 + 45 + 40 + 15` and **287** total `--trust=0` audited public declarations + **42** private auxiliary lemmas; frozen commit `9d13ce6a60f4d03f2767a95c2c801a5bb330d628`; audit file [`lean/tests/RouteK9Audit.lean`](../lean/tests/RouteK9Audit.lean)).
- **Main Results**:
  1. **Unconditional cutoff-product breakthrough to $9/8$ (Theorems 1–3)**: Advances the maximum unconditional sharp-cutoff truncated Goldbach product exponent $a+b$ from $46/41 \approx 1.12195$ (Route GHI / Route J) to **$9/8 = 1.125$** (a strict increment of $1/328$) across the open region
     $$\mathcal{D}_{9/8} = \{1 < a + b < 9/8,\; b < 6/11,\; 5a + 2b < 4\}$$
     and its reflection, expanding the directed outer boundary to six exact vertices $(2/5, 3/5), (5/9, 5/9), (25/44, 6/11), (51/88, 6/11), (7/12, 13/24), (2/3, 1/3)$.
  2. **Uniform nonzero-frequency power saving along the entire contracted $9/8$ edge**: Along $a = 9/8 - \theta - \eta$, $b = \theta - \eta$ ($13/24 \le \theta \le 6/11$, $0 < \eta \le 10^{-5}$), obtains the uniform nonzero-frequency bound $O_{f_0, \eta, \varepsilon}(N^{1 - \eta + \varepsilon})$ (and the full RH error bound $O_{f_0, \eta, \varepsilon}(N^{1 - \eta + \varepsilon})$ uniformly in $\theta$).
  3. **Core analytic mechanism**: Signed full-conductor root-number folding (eliminating $\ell$-Gauss factors first via two-dimensional additive Fourier separation before applying physical Poisson summation to fold $q_0 = \alpha\beta$), prime-by-prime CRT residue-graph Parseval counting with true populations, weight-2 reverse Kuznetsov/Petersson tail splicing at the unified transition $h_* = 39/880$, and low-level zero-axis absorption.

## Lean 4.36.0 Unified Verification

All three Route K modules are imported by [`lean/FareyGoldbach.lean`](../lean/FareyGoldbach.lean) and verified with `-DwarningAsError=true --trust=0` via [`lean/tests/RouteK7Audit.lean`](../lean/tests/RouteK7Audit.lean) (44 theorems), [`lean/tests/RouteK8Audit.lean`](../lean/tests/RouteK8Audit.lean) (165 theorems), and [`lean/tests/RouteK9Audit.lean`](../lean/tests/RouteK9Audit.lean) (182 theorems / 287 public declarations), alongside the regression audits `RouteJ49Audit.lean` (54), `RouteJ5Audit.lean` (107), `RouteGHIAudit.lean` (171), and `RouteFAudit.lean` (79). Every audited declaration depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero custom axioms.
