# Route J Verified Research Summary (`v4.0.0`)

This branch (`route-j`) consolidates two independently cold-start-audited (`ACCEPT`) manuscripts and two Lean 4.36.0 formalization modules (**161** audited public theorems and **34** private auxiliary lemmas under `--trust=0`), extending the `route-ghi` (`v3.0.0`) release along both tracks.

## Track A — Unconditional Spectral `4/9` Truncated Goldbach

- **Manuscript**: *The spectral $4/9$ threshold for unconditional sharp-cutoff Goldbach correlations* ([PDF](../paper/SpectralFourNinths_UnconditionalTruncatedGoldbach.pdf), [TeX](../paper/SpectralFourNinths_UnconditionalTruncatedGoldbach.tex), 33 pages).
- **Proof draft**: [`notes/UNCONDITIONAL_FOUR_NINTHS_DRAFT.md`](UNCONDITIONAL_FOUR_NINTHS_DRAFT.md).
- **Lean 4.36.0 module**: [`lean/FareyGoldbach/SpectralFourNinths.lean`](../lean/FareyGoldbach/SpectralFourNinths.lean) (namespace `SpectralFourNinths`, **54** audited public theorems + **19** private auxiliary lemmas; frozen commit `2dd75eae42fb554075d28968a247b7ccf1054b9a`; audit file [`lean/tests/RouteJ49Audit.lean`](../lean/tests/RouteJ49Audit.lean)).
- **Main Results**:
  - Establishes an **unconditional** asymptotic formula for smoothed sharp-cutoff logarithmic Möbius divisor correlations $\mathcal{R}_{Y,Z}(N) = N\widehat{f_0}(0)\mathfrak{S}(N) + O_{f_0,a,b}(N\exp(-c_0(\log N)^{3/5}(\log\log N)^{-1/5}))$ throughout $\mathcal{D}_{\mathrm{new}} \cup \mathcal{D}_{\mathrm{new}}^{\mathrm{swap}}$, where
    $$\mathcal{D}_{\mathrm{new}} = \{a+b>1,\; 5a+2b<4,\; 4a+5b<5,\; 2a+7b<5\}.$$
  - Advances the balanced cutoff from $5/11$ ($Y=Z=N^{6/11-\eta}$) to **$4/9$** ($Y=Z=N^{5/9-\eta}$, product $YZ=N^{10/9-2\eta}$) for every fixed $0<\eta<5/9$, with explicit nonzero-frequency power saving $O_{f_0,\eta,\varepsilon}(N^{1-9\eta/8+\varepsilon})$ for $0<\eta\le 1/99$ (and the full error bound $O_{f_0,\eta,\varepsilon}(N^{1-9\eta/8+\varepsilon})$ under RH).
  - Applies a forward Kuznetsov/Petersson trace formula to the second spectral square from Kuznetsov inversion, followed by double $k$-ladder Poisson summation, stationary-phase bounds, and a non-unit gcd average at large primitive level $q_0>2X_1$, filling the central V-notch of $\mathcal{D}_{\mathrm{spec}} \cup \mathcal{D}_{\mathrm{spec}}^{\mathrm{swap}}$ around $(6/11, 6/11)$.

## Track B — GRH Sharp Möbius Boxes & Localized Rough-Prime Parity

- **Manuscript**: *Sharp Möbius Boxes and Localized Rough-Prime Parity under GRH* ([PDF](../paper/MidscaleSharpBox_LocalizedRoughParity_GRH.pdf), [TeX](../paper/MidscaleSharpBox_LocalizedRoughParity_GRH.tex), 36 pages).
- **Proof draft**: [`notes/PAPER5_GRH_MIDSCALE_LOCALIZED_DRAFT.md`](PAPER5_GRH_MIDSCALE_LOCALIZED_DRAFT.md).
- **Lean 4.36.0 module**: [`lean/FareyGoldbach/MidscaleLocalizedParity.lean`](../lean/FareyGoldbach/MidscaleLocalizedParity.lean) (namespace `MidscaleLocalizedParity`, **107** audited public theorems grouped `33 + 21 + 23 + 16 + 14` + **15** private auxiliary lemmas; frozen commit `827caf6a6b130c1376203894da7a84c50a0ab822`; audit file [`lean/tests/RouteJ5Audit.lean`](../lean/tests/RouteJ5Audit.lean)).
- **Main Results**:
  1. **Sharp-cutoff Möbius boxes and short windows (Theorem 1)**: Under Dirichlet GRH, $\|\widehat{F_U}\|_\infty \ll_\varepsilon X^{b(\gamma)+\varepsilon}$ with $b(\gamma) = \max\{(1+\gamma)/2, \min(1-\gamma, 3/4)\}$ ($b(1/3)=2/3$, improving $5/6$ and sharp up to $X^\varepsilon$ for $1/3\le\gamma\le 1$, including an unconditional lower bound at $\gamma=1$), yielding uniform $X^{1/2+\eta}$ short-window exceptional-set bounds for $1\le U\le X^{5/11}$ and $X^{1/3+\eta}$ at $U=X^{1/3}$.
  2. **Ternary rough-prime parity past $\exp(\sqrt{\log N})$ (Theorem 2)**: Under Dirichlet GRH, for $P\ge L^{C(A)}$ (covering every $P=\exp(L^\beta)$ and $P=N^\theta$), $T_f(N;P,y) \ll_{A,\alpha,c} \pi(P)\pi(N)L^{-A}$ across $1\le y\le \exp(L^\alpha)$ and $1\le y\le N^{c/\log L}$; establishes the exact Dickman transition threshold ($u\log u/\log L\to\infty$), fixed-power Dickman main terms at $y=N^\delta$ ($0<\delta<1$, strictly negative on odd $N$), and pure power saving $N^{-\theta/32}$ at $y=1, P=N^\theta$.
  3. **Fixed-power rough parity in polylogarithmic short windows (Theorem 3)**: Under Dirichlet GRH, for fixed $0<\delta<1/2$ and $f\in\{\mu,\lambda\}$, in every window $[X, X+H]$ with $H/(\log X)^6\to\infty$, all but $o_\delta(H)$ even $N$ satisfy $P_f(N, N^\delta) = -\rho_{\mathrm{D}}(1/\delta-1)\mathfrak{S}_2(N)N/(\log N)^2 + o_\delta(X/(\log X)^2)$.
  4. **Joint arithmetic-progression and short-interval localization (Theorem 4)**: Under Dirichlet GRH, localizes reflected prime and Möbius correlations simultaneously to an interval of length $H$ and residue class modulo $r$ for $Nr/H \le L^B$, including primorial density asymptotics.
  5. **Unconditional shared-cofactor diagonalization (Theorem 5)**: Unconditionally proves $A_1 = A_2$ and $x_1 = x_2$ whenever $\min(3Y, H/q_0) < r_0/(r_0, q_0)$ (including $Y=0$), establishes the localized raw square and labeled edge-chain propagation, and gives two explicit sharpness counterexamples.

## Lean 4.36.0 Unified Verification

Both Route J modules are imported by [`lean/FareyGoldbach.lean`](../lean/FareyGoldbach.lean) and verified with `-DwarningAsError=true --trust=0` via [`lean/tests/RouteJ49Audit.lean`](../lean/tests/RouteJ49Audit.lean) (54 theorems) and [`lean/tests/RouteJ5Audit.lean`](../lean/tests/RouteJ5Audit.lean) (107 theorems), alongside the regression audits [`lean/tests/RouteGHIAudit.lean`](../lean/tests/RouteGHIAudit.lean) (171 theorems) and [`lean/tests/RouteFAudit.lean`](../lean/tests/RouteFAudit.lean) (79 declarations). Every audited declaration depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero custom axioms.
