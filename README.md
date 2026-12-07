# Binary Goldbach Exceptional Set in Arithmetic Progressions of Arbitrary Modulus under GRH (Lean 4 Formalization & Paper)

[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue.svg)](https://lean-lang.org/)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.36.0-blueviolet.svg)](https://github.com/leanprover-community/mathlib4)
[![License](https://img.shields.io/badge/License-Apache_2.0-green.svg)](LICENSE)

**Author:** KenRui Lin (Independent Researcher, Guangzhou, China — `longinuslkr@gmail.com`)

This repository contains a Lean 4 / Mathlib formalization and accompanying manuscripts on the binary Goldbach exceptional set in arithmetic progressions under Dirichlet GRH, asymmetric binary and ternary Goldbach problems with small prime summands, trilinear Möbius–Kloosterman sums and truncated Goldbach correlations, reflected Möbius/prime/Liouville correlations, parity-resolved Dirichlet $L$-function ratios and single-piece Möbius twisted second moments at prime moduli, one-sided prime marking for binary Goldbach, mod-$p^2$ and prime-power $p^k$ Weil compressions and pointwise depth-3 bounds, major-arc stripping and incomplete Eisenstein / Schatten-4 bounds, fixed-twist closed-horocycle Möbius and semiprime cancellation and fixed-level Kuznetsov bilinear estimates, unconditional sharp-cutoff one-sided and two-sided Möbius twisted second moments at and near the central point (up to $\kappa < 6/11$ under height averages), the global $[0,1]^2$ divisor-block coverage map and residual criterion for Goldbach at $N=2q$, the $\mathrm{PD}(1)$ law for Goldbach complements $N-p$ (uniformly in polylogarithmic residue classes with closure of the bounded pretentious branch), quantitative bad-scale bounds, single-prime phase transitions, explicit rational certificates, and non-stationary dynamical extremals for odd-order Chowla correlations, subexponential prime-modulus Bombieri–Vinogradov bounds for two-point Chowla correlations, pointwise quantitative reflected Chowla and prime-reflection bounds under $\Re s>7/8$, uniform reflected prime-cycle packings, and unconditional disjoint common-root $(q, P_3)$ pairing for $n^2+1$. The `route-q` (`v11.0.0`) release extends `route-p` (`v10.0.0`), `route-o` (`v9.0.0`), `route-n` (`v8.0.0`), `route-m` (`v7.0.0`), `route-l` (`v6.0.0`), `route-k` (`v5.0.0`), `route-j` (`v4.0.0`), `route-ghi` (`v3.0.0`), and `route-f` (`v2.0.0`) with three independently blind-refereed (`0/0/0 ACCEPT`) preprints (**82 pages**), three pure-`Init` Lean 4.36.0 modules (**108** newly audited public theorems / **216** audited public declarations / **633** owned constants under `-DwarningAsError=true --trust=0` and `leanchecker`, bringing the full library to **88** modules and pushing the cumulative audited extension suite past 4,000 to **4,092** audited public theorems / **6,592** audited public declarations across **30** audit files), reproducible Python/Node.js verification suites, and an open-frontier technical archive.

## Route Q Preprints (`v11.0.0`)

1. **Odd-Order Ordinary Chowla Extremals: The Single-Prime Phase Transition, Effective All-Order Gaps, Explicit Rational Certificates, and Countermodels** ([PDF](paper/OddChowlaSinglePrimePhaseTransition_Prime.pdf), [TeX](paper/OddChowlaSinglePrimePhaseTransition_Prime.tex), 33 pages; [Reproduction guide](notes/README_PAPER31.md)). Establishes the **single-prime phase transition** (100% self-contained & unconditional) for consecutive 3-point affine-two-point-orthogonal prefix extremals: every odd prime $p\ge 3$ attains $1/2$ exactly, whereas prime $2$ has the strict effective gap $\alpha_{3,\mathrm{pref}}^{\perp}(\{2\}) \le \frac{1}{2} - \frac{27947}{11221119573450 \cdot 2^{1383}}$ (via an exhaustive 376-term integer separator over all `8,148,910` canonical width-49 deep-saturation words and $T=1378$ telescoping shifts, also proving infeasibility of the original free dyadic system at width $3\cdot 2^{1383}+1$). Combines Paper 27 (Zenodo DOI `10.5281/zenodo.24868579`) with prefix monotonicity and $\mathbb F_2[z]$ polynomial division to prove effective ordinary gaps $<1/2$ for all odd-length arithmetic progressions and $<1-1/\ell$ for arbitrary odd shift sets; certifies zero-float rational bounds for real ordinary Liouville correlations using the 2026 affine two-point input ($|C_3|\le 64355458109477/136080000000000 < 0.473$, $|C_5|\le 1188188556555947/2381265810000000 < 0.499$, $|C_7|\le 23918715411137303/47878689501315000 < 1/2$); and proves single-interval even-cycle sharpness, stride-5 value $13/30$, $\alpha_{3,\mathrm{pref}}^{\perp}(\{2,3\})\ge 68179/209952$, and a positive barrier $\ge \frac{1}{6}\prod_{p\in T}(1-1/p)$ for every summable infinite prime set $T$.
2. **Uniform Reflected Prime-Cycle Packings, Polylogarithmic Residue-Class Poisson--Dirichlet Laws, and Closure of the Bounded Pretentious Branch** ([PDF](paper/ReflectedSquarePackingAndPretentiousClosure_Prime.pdf), [TeX](paper/ReflectedSquarePackingAndPretentiousClosure_Prime.tex), 31 pages; [Audit suite](scripts/route_q/paper32_audits/README_PAPER32.md)). Unconditionally packs $X^{1/d-o(1)}$ prime-label-disjoint pairs of vertex-simple `(1,0)` triangles and `(0,1)` quadrilaterals with all seven reflected complements $N^\delta$-smooth nonsquares for all but $O_{\delta,d,B}(X/\log^B X)$ even $N\in[X/2,X]$ uniformly in the minimal missing odd prime $t(N)\nmid N$; establishes square-center ($N=s^2$) quadrilateral packings and Xiao $s^2-3m^4$ ($\delta=1/4$) hard-root packings, the finite $N=784$ three-label obstruction, and fixed $k$-core spectral collapse $1+\lambda_j(B_k)\ll_{j,k}\log\log N/(\log N)^2$. Conditional on Paper 26 (Zenodo DOI `10.5281/zenodo.24868569`), extends the reflected $\ell^1$-$\mathrm{PD}(1)$ law uniformly to reduced residue classes $p\equiv a\pmod d$ ($d\le(\log N)^C$), closes **every** completely multiplicative assignment at bounded observable distance $\widetilde{\mathbb D}(f,\chi;N^\delta)\le K$ without scale separation (covering arbitrary moving subpower bands), and proves the pointwise smooth square-class rank exponent $\operatorname{rank} A = N^{\delta+o(1)}$.
3. **Unconditional Disjoint Common-Root Pairing of Primes and $P_3$ Almost-Primes for $n^2+1$** ([PDF](paper/QuadraticCommonRootP3_Prime.pdf), [TeX](paper/QuadraticCommonRootP3_Prime.tex), 18 pages; [Standalone certificate](scripts/route_q/paper33/README_PAPER33.md)). **100% pure classical unconditional** (relying solely on Iwaniec 1980, Merikoski JEMS 2023, and Grimmelt–Merikoski 2025 — zero GRH, zero 2026 preprints): for all sufficiently large $X$, constructs at least **$1.75\times 10^{-6} X$** pairs of mutually distinct endpoints $(n_i, u_i)\in[X/2,X]^2$ ($n_i$ even, $u_i$ odd) with odd $m_i$, prime $q_i > X^{1.27}$, and $V_i > 2X$ satisfying $n_i^2+1=m_i q_i$, $u_i^2+1=2m_i V_i$, $n_i\equiv u_i\pmod{m_i}$, $\Omega(V_i)\le 3$, and $P^-(V_i)>X^{0.23}$ (and $\gg X/\log X$ disjoint pairs in some dyadic modulus interval), certified via an exact BigInt (`3,767` pair boxes + `113,906,883` triple boxes) and rational-interval certificate (`> 1.75735e-6`) with sharp right-endpoint degrees `6` and `10`.
4. **Open-Frontier Technical Archive** ([`ARCHIVE_SHIFTED_PRIME_TWO_POINT_CHOWLA.md`](notes/ARCHIVE_SHIFTED_PRIME_TWO_POINT_CHOWLA.md), [Audit bundle](scripts/route_q/archive_w4/verify_archive_w4.py)): records unconditional/conditional reductions, explicit branch-cover and trace counterwitnesses, and three concrete next-stage open interfaces for $\sum_{p\le X}\lambda(p+1)\lambda(p+2)=o(\pi(X))$ and $\sum_{n\le X}\lambda(n)\lambda(n+1)=o(X/\log X)$.

### Route Q Formal Verification Scope (108 Newly Audited Public Theorems / 216 Audited Public Declarations)

All three pure-`Init` Route Q modules are imported by [FareyGoldbach.lean](lean/FareyGoldbach.lean) (`lake --log-level=error build +FareyGoldbach:olean`: **88** modules, **19,402** jobs, exit code 0) alongside all earlier formalizations.

| Module | Audited public theorems (Declarations) | Paper | Kernel-checked content |
| :--- | ---: | :--- | :--- |
| [OddChowlaSinglePrimePhaseTransition](lean/FareyGoldbach/OddChowlaSinglePrimePhaseTransition.lean) | 43 (57) | Paper 31 | Boolean endpoint & dyadic drift identities, universal `Rat` weighted drift & subtraction-free telescoping, exact prime-2 gap reduction `27947/(11221119573450·2^1383)`, $\mathbb F_2[z]$ polynomial endpoint cancellations, exact 3/5/7-point & ablation threshold comparisons, and finite Bellman path/cycle soundness (`31` axiom-free; `115` owned constants). |
| [ReflectedSquarePackingAndPretentiousClosure](lean/FareyGoldbach/ReflectedSquarePackingAndPretentiousClosure.lean) | 31 (66) | Paper 32 | Seven-polynomial exponent tuple `(1,4,3,6,10,14,11)`, `(1,0)`/`(0,1)` signatures & local admissibility, $N=784$ three-label obstruction, observable quotient & shared-factor $D_R$ phase cancellation, weighted Cauchy–Schwarz & bounded-pretentious truncation bounds, and finite rational Rayleigh-quotient cut inequalities (`36` checked incl. 5 private theorems; `212` owned constants). |
| [QuadraticCommonRootP3](lean/FareyGoldbach/QuadraticCommonRootP3.lean) | 34 (93) | Paper 33 | Universal sharp target-degree theorems (`≤ 6` small-modulus & `≤ 10` union with sharpness witnesses), universal `6/10` minimax pairing, `L_2` antitone ordering & fractional knapsack weights, Richert support & concavity sign kernel, negative Pell unit bound, `P_3` signed-moment identity, strong bridge `GHigh/Y < gLow`, and full 32-term `atanh` rational certificate chain (`> 1.75735e-6`; `306` owned constants). |

[RouteQ31Audit.lean](lean/tests/RouteQ31Audit.lean), [RouteQ32Audit.lean](lean/tests/RouteQ32Audit.lean), and [RouteQ33Audit.lean](lean/tests/RouteQ33Audit.lean) verify all owned declarations and transitive axioms with `-DwarningAsError=true --trust=0` alongside `leanchecker`; every audited declaration depends strictly on a subset of `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `ContDiff ℝ ⊤`).

```powershell
cd lean
$env:LEAN_NUM_THREADS="3"
lake --log-level=error build +FareyGoldbach:olean
lake --log-level=error env lean -DwarningAsError=true --trust=0 tests/RouteQ31Audit.lean
lake --log-level=error env lean -DwarningAsError=true --trust=0 tests/RouteQ32Audit.lean
lake --log-level=error env lean -DwarningAsError=true --trust=0 tests/RouteQ33Audit.lean
lake --log-level=error env leanchecker FareyGoldbach.OddChowlaSinglePrimePhaseTransition
lake --log-level=error env leanchecker FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure
lake --log-level=error env leanchecker FareyGoldbach.QuadraticCommonRootP3
```

See [ROUTE_Q_SUMMARY.md](notes/ROUTE_Q_SUMMARY.md) for the Route Q summary, exact SHA-256 digests, and supplement details.

---

## Route P Preprints (`v10.0.0`)

1. **Prime-Power Weil Compressions: Short-Window Recovery, Spectral Moments, and Congruence Depth** ([PDF](paper/PrimePowerWeilCompressions_Prime.pdf), [TeX](paper/PrimePowerWeilCompressions_Prime.tex), 40 pages). Unconditionally (sieve-free) computes the split 4-dimensional Weil compression modulo odd prime powers $q=p^k$ ($k\ge 2$): establishes conductor onion splitting, exact depth-$k\ge 3$ short-window identity synthesis with optimal $\ell^1$ mass $\Theta(q)$ (overcoming Paper 15's mod-$p^2$ $(1-1/p)/2$ obstruction) versus synchronous-window rigidity, the balanced even-depth compression bound $\|PT_1P\|\ll_\varepsilon q^{-9/16+\varepsilon}$, top-two-digit frequency averaging yielding $(\mathbb E_b\|PT_bP\|^4)^{1/4}\ll p^{3/4}/q$ and the exact Marchenko--Pastur second moment $2+O(\sqrt{\log p/p})$ (with GOE/IPR checks across 71 primes), squarefree CRT tensoring and adelic congruence-depth projections, and the unconditional depth-3 fixed-frequency bound **$\|PT_bP\|\ll p^{1-1/15}/p^3$** uniformly over all $p\nmid b$ (from $E_3(W)\ll p^{17/5}$ via a 5-dimensional quotient lattice, multiquadratic completion, and rational-function Weil bounds; elementary $1/18$ saving from $E_3(W)\ll p^{7/2}$), alongside the growing even-depth limit $2(p-1)/p^k$.
2. **The Poisson--Dirichlet Law for Goldbach Complements** ([PDF](paper/GoldbachComplements_PD1_Prime.pdf), [TeX](paper/GoldbachComplements_PD1_Prime.tex), 31 pages). Conditional on the four preprint inputs listed for Theorem A in Aquila's §2.2 and a zero-free half-plane for Dirichlet $L$-functions ($\Re s>7/8$, or $\Re s>11/12$ via a local radius-$1/64$ change; Aquila's `RE1`/`RE2` are unnecessary), proves that as $N\to\infty$ through even integers with $p$ uniform among primes below $N$, the decreasing normalized logarithmic prime factors of $N-p$ converge in law in $\ell^1$ to **$\mathrm{PD}(1)$**, uniformly in the factorization of $N$, via exact Bonferroni--CRT principal-character centering on inner boxes, multiplication-invariant bounded observables, positive-sieve and reflected-graph comparisons, and the Bharadwaj--Rodgers $\ell^1$ stick-breaking criterion.
3. **Quantitative Bad-Scale Bounds and One-Sided Drift Equivalence for Odd-Order Chowla Correlations** ([PDF](paper/QuantitativeOddChowla_Scales_Prime.pdf), [TeX](paper/QuantitativeOddChowla_Scales_Prime.tex), 22 pages). Unconditionally (relying only on the published JEMS 2025 von Mangoldt uniformity estimate of Tao--Teräväinen, with zero GRH and zero unrefereed 2026 preprints), proves that for every fixed odd order $k\ge 3$, every fixed tuple of shifts $\mathbf h$, and $f\in\{\mu,\lambda\}$, the unweighted correlation has uniform logarithmic-window mean $\sup_{|I|=R}\frac1R\int_I|C_{k,\mathbf h}(e^t)|\,dt\ll_{\mathbf h}(\log\log R)^{-c_k}$ ($c_k=\min\{1/2,\gamma_k\}>0$) with bad dyadic scale count $\ll_{\mathbf h}\varepsilon^{-2}J(\log\log J)^{-c_k}$, and proves that full-scale convergence $C_{k,\mathbf h}(X)\to 0$ is equivalent to either one-sided doubling-drift condition $\limsup(C_{k,\mathbf h}(2X)-C_{k,\mathbf h}(X))\le 0$ or $\liminf\ge 0$.
4. **Subexponential Prime-Modulus Bombieri--Vinogradov Bounds for Two-Point Chowla Correlations at Worst Nondegenerate Residue Classes** ([PDF](paper/SubexponentialChowlaBV_Prime.pdf), [TeX](paper/SubexponentialChowlaBV_Prime.tex), 24 pages). Without GRH or unproved conjectures, proves for every fixed $c>0$, $\theta\in[1/2,1)$, and $\varepsilon>0$ that $\sum_{3\le p\le\exp(c(\log X)^\theta)}\max_{p\nmid a(a+1)}|\sum_{n\le X,\,n\equiv a\,(p)}\mu(n)\mu(n+1)|\ll_{c,\theta,\varepsilon} X(\log X)^{-2(1-\theta)+\varepsilon}$, matching Lichtman's $(\log X)^{-1+\varepsilon}$ saving at $\theta=1/2$ with an independent worst nondegenerate residue class at every prime, by extending the prime-lifetime determinant method to exterior congruence labels via aggregated Mellin--Bessel major arcs, exact double-unit shear centering, and rectangular matrix Bernstein contraction.
5. **Quantitative Reflected Chowla** ([PDF](paper/QuantitativeReflectedChowla_Prime.pdf), [TeX](paper/QuantitativeReflectedChowla_Prime.tex), 41 pages). Using only the independently kernel-checked Dirichlet zero-free half-plane $\Re s>7/8$ (no full GRH), proves pointwise $O_{a,c}(N(\log N)^{-c})$ cancellation for every fixed $0<c<1$ and every $N\ge 3$ across all four additive reflections ($\lambda*\lambda$, $\mu*\mu$, $\lambda*\mu$, and fixed affine $\sum\lambda(n)\lambda(N-an)$), pointwise prime-reflection bounds $|\sum_{p<N}\lambda(N-p)|+|\sum_{p<N}\mu(N-p)|\ll_c N(\log N)^{-1-c}$ for every fixed $0<c<1/2$ and all sufficiently large **even and odd** $N$ (matching the GRH $1/2$ exponent), and pointwise quantitative Corrádi--Kátai four-sign equidistribution $N/4+O_c(N(\log N)^{-c})$, via index-$N$ lattice determinant moments, rough Vaughan decomposition, a two-dimensional Selberg sieve, active-line-weighted root averaging, and exact rational path regression checks.
6. **Non-Stationary Odd-Order Chowla Dynamical Extremals: Universal Single-Prime Laws, Exact All-Depth Dyadic Theory, Divisible Exact Values, and Multi-Prime Coupling Gaps** ([PDF](paper/OddChowlaDynamicalExtremals_Prime.pdf), [TeX](paper/OddChowlaDynamicalExtremals_Prime.tex), 63 pages). Unconditionally introduces and solves the non-stationary odd-order Chowla dynamical extremal constants $\alpha_m(\mathcal S)\in[0,1]$: establishes compactness equivalence ($\inf_{\mathcal S}\alpha_3(\mathcal S)=0\implies$ consecutive 3-point Chowla), 2-point orthogonality and Banach-density gating, and stationary collapse $\inf_{\mathcal S}\alpha_m^{\rm stat}(\mathcal S)=0$; proves the universal odd-order single-prime law $\alpha_m(\{p\})\le(ph-1)/(ph+1)$ with exact equality criterion $N(m,p)\ge h(m,p)$, short-tile deficit formula, and sharp sporadic bound $p\le m(m-3)+1$; evaluates all 3-point single primes ($\alpha_3(\{2\})=4/7$ with exact all-depth formulas $d_k,m_k$, $\alpha_3(\{3\})=5/6$, $\alpha_3(\{p\})=(2p-1)/(2p+1)$ for $p\ge 5$); proves the exact divisible 5-point value **$\alpha_5(\{5\})=1847/1950$** and strict coupling gap $\alpha_5(\{7,11\})\le 10/11-2/8397081$; and establishes the four-level strictly decreasing 3-point certificate ladder $4/7>41395/72576>931307/1632960>1490087/2612736$ with six reproducible Appendix Python verification scripts.

### Route P Formal Verification Scope (693 Newly Audited Public Theorems / 975 Audited Public Declarations)

All seven Route P modules are imported by [FareyGoldbach.lean](lean/FareyGoldbach.lean) (`lake --log-level=error build +FareyGoldbach:olean`: **85** modules, **19,396** jobs, exit code 0) alongside all earlier formalizations.

| Module | Audited public theorems (Declarations) | Paper | Kernel-checked content |
| :--- | ---: | :--- | :--- |
| [PrimePowerWeilCompressions](lean/FareyGoldbach/PrimePowerWeilCompressions.lean) | 186 (222) | Paper 24 | Conductor onion block decomposition, primitive unitary Mellin involution & opposite-sign Kloosterman convolution, depth-$k\ge 3$ Bruhat short-window synthesis vs synchronous-window obstruction, valuation-sensitive $9/16$ balanced exponent, top-two-digit Marchenko--Pastur second-moment algebra, squarefree CRT tensor identity ($Q=3$ counterexample), and adelic congruence-depth projections (`381` owned constants). |
| [PrimePowerWeilPointwise](lean/FareyGoldbach/PrimePowerWeilPointwise.lean) | 87 (140) | Paper 24 | Depth-3 common projection $W\subset\mathbb Z/p^2\mathbb Z\times\mathbb F_p$, 5-dimensional unimodular quotient lattice reduction, paired six-tuple and signed-word counting, multiquadratic algebraic $E_3(W)\ll p^{7/2}$ ($1/18$ saving) and rational-function Weil $E_3(W)\ll p^{17/5}$ ($1/15$ saving) assembly (`theorem7_algebraic_seven_halves`, `theorem7_weil_seventeen_fifths`), and growing even-depth sharpness (`422` owned constants). |
| [GoldbachComplementsPD1](lean/FareyGoldbach/GoldbachComplementsPD1.lean) | 202 (298) | Paper 26 | Truncated Bonferroni inequalities & radius-$1/64$ half-plane shift (`11/12 < 59/64`), exact inner-box CRT principal-character cancellation & multiplication-invariant bounded observables, stick-breaking simplex integrals & $\ell^1$ tail convergence, and conditional $\mathrm{PD}(1)$ convergence `goldbach_complements_pd1` (`146` named authored theorems, signature fingerprint `15160554120726067550`). |
| [QuantitativeOddChowlaScales](lean/FareyGoldbach/QuantitativeOddChowlaScales.lean) | 113 (148) | Paper 27 | Finite cyclic entropy decrement & variance bounds, exact moving-endpoint local Gowers block comparison, scale-endpoint logarithmic mass budgets, quantitative window-defect assembly, bad dyadic scale counting (`bad_dyadic_scales_count`), and one-sided doubling-drift equivalence (`full_chowla_iff_one_sided_drift`). |
| [SubexponentialChowlaBV](lean/FareyGoldbach/SubexponentialChowlaBV.lean) | 35 (49) | Paper 28 | Non-circular strict-interior Pareto parameter ledger ($\varrho,\beta,\jmath,\alpha$), dyadic log budgets, double-unit shear centering & resonant determinant checks, and conditional assembly `subexponential_prime_chowla_bv_of_inputs` / `sqrt_log_prime_chowla_bv_of_inputs` (`174` owned constants). |
| [QuantitativeReflectedChowla](lean/FareyGoldbach/QuantitativeReflectedChowla.lean) | 33 (60) | Paper 29 | Strict-interior prime-window & active-line-weighted exponent budgets, odd/even parity-completion counts, finite reflected lattice interfaces, and conditional assemblies `convolution_theorem`, `prime_reflection_theorem`, and `four_symbol_theorem` (`181` owned constants). |
| [OddChowlaDynamicalExtremals](lean/FareyGoldbach/OddChowlaDynamicalExtremals.lean) | 37 (58) | Paper 30 | All 37 theorems locked verbatim in §7.1: universal single-prime column-weight and short-tile deficit laws, exact all-depth dyadic recursion $d_k,m_k$, $7\mid J_k$, sharp three-layer bound $4/3$, `delete32` monotonicity for $\alpha_3(\{3\})=5/6$, 8 anchor transitions on four explicit 625-bit tiles for $\alpha_5(\{5\})=1847/1950$, 28-bit empty intersection for $\alpha_5(\{7,11\})$, and the four-level 3-point certificate ladder (`336` owned constants). |

[RouteP24Audit.lean](lean/tests/RouteP24Audit.lean), [RouteP24PointwiseAudit.lean](lean/tests/RouteP24PointwiseAudit.lean), [RouteP26Audit.lean](lean/tests/RouteP26Audit.lean), [RouteP27Audit.lean](lean/tests/RouteP27Audit.lean), [RouteP28Audit.lean](lean/tests/RouteP28Audit.lean), [RouteP29Audit.lean](lean/tests/RouteP29Audit.lean), and [RouteP30Audit.lean](lean/tests/RouteP30Audit.lean) verify all owned declarations and transitive axioms with `-DwarningAsError=true --trust=0` alongside `leanchecker`; every audited declaration depends strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `ContDiff ℝ ⊤`).

```powershell
cd lean
$env:LEAN_NUM_THREADS="3"
lake --log-level=error build +FareyGoldbach:olean
lake --log-level=error env lean -DwarningAsError=true --trust=0 tests/RouteP24Audit.lean
lake --log-level=error env lean -DwarningAsError=true --trust=0 tests/RouteP24PointwiseAudit.lean
lake --log-level=error env lean -DwarningAsError=true --trust=0 tests/RouteP26Audit.lean
lake --log-level=error env lean -DwarningAsError=true --trust=0 tests/RouteP27Audit.lean
lake --log-level=error env lean -DwarningAsError=true --trust=0 tests/RouteP28Audit.lean
lake --log-level=error env lean -DwarningAsError=true --trust=0 tests/RouteP29Audit.lean
lake --log-level=error env lean -DwarningAsError=true --trust=0 tests/RouteP30Audit.lean
lake --log-level=error env leanchecker FareyGoldbach.PrimePowerWeilCompressions
lake --log-level=error env leanchecker FareyGoldbach.PrimePowerWeilPointwise
lake --log-level=error env leanchecker FareyGoldbach.GoldbachComplementsPD1
lake --log-level=error env leanchecker FareyGoldbach.QuantitativeOddChowlaScales
lake --log-level=error env leanchecker FareyGoldbach.SubexponentialChowlaBV
lake --log-level=error env leanchecker FareyGoldbach.QuantitativeReflectedChowla
lake --log-level=error env leanchecker FareyGoldbach.OddChowlaDynamicalExtremals
```

See [ROUTE_P_SUMMARY.md](notes/ROUTE_P_SUMMARY.md) for the Route P summary, exact SHA-256 digests, and links to the proof drafts.

---

## Route O Preprints (`v9.0.0`)

1. **The Six-Elevenths Threshold for Height Averages of Hard-Cutoff Möbius-Twisted Second Moments** ([PDF](paper/TwistedMoment_SixElevenths_Prime.pdf), [TeX](paper/TwistedMoment_SixElevenths_Prime.tex), 35 pages). Unconditionally advances single-piece two-sided **hard-cutoff** Möbius-twisted second moments of primitive Dirichlet $L$-functions modulo odd primes $q$ under height averaging past Paper 20's $15/28$ to **$\kappa < 6/11 \approx 0.54545$** ($+3/308$ past $15/28$, $+45/1111$ past [BPRZ]'s $51/101$) for each parity and independent sharp cutoffs $2\le X_1, X_2\le q^\kappa$. Proves $q$-power saving for real even entire windows of controlled exponential type ($\tau^{-1}=o(\log q)$, $B_{\rm win}/\tau=o(\log q)$) and arbitrary logarithmic power saving $O_A((\log q)^{-A})$ for any fixed even $w\in C_c^\infty(\mathbb R)$ at $\tau=(\log q)^{-b_{\rm win}}$ ($1/2<b_{\rm win}<1$) or $\tau=1$, by separating the two length contributions of the inverse spectral large sieve before summing the spectral parameter, completing the reciprocal phase at exact integer endpoints, and pairing a per-block adaptive numerator threshold with local denominator Möbius splitting.
2. **Semiprime Cancellation on Expanding Closed Horocycles and Spectral Estimates for a Balanced Kernel** ([PDF](paper/HorocycleSemiprime_Spectrum_Prime.pdf), [TeX](paper/HorocycleSemiprime_Spectrum_Prime.tex), 32 pages). Proves unconditional $o(q^{3/2}/\log q)$ cancellation for both $K(p_1p_2)$ and stripped $J_D(p_1p_2)$ across the closed semiprime exponent band **$[25/167, 3/19]$** on sharp proportional intervals $I_q$, together with weighted rough-number bounds giving $O_{\xi,c}(q^{3/2}/(\log q)^{3/2})$ on fixed-ratio semiprime bands ($O(\sqrt m\,q^{3/2}/(\log q)^{3/2})$ on $m=o(\log q)$ bands). Refines fixed-level Kuznetsov via conductor-wise Young orthogonal Eisenstein aggregation ($|\mathcal E_{\rm cont}|\ll_\varepsilon q^{3/2+\varepsilon}B^{5/2}$, $\gamma<1/3$) and modulus-divisibility zero-mode estimates ($|\mathcal E_{\ell=0}|\ll_\varepsilon q^{3/2+\varepsilon}B^2$, $\gamma<1/2$), plus an arbitrary-scale sharp variable-interval Type I estimate ($\gamma>1/2$) and joint cuspidal budget $3\gamma+\lambda<1$. Analyzes the incomplete Eisenstein pairing $H$ (sharp cusp projection scale $\|P_{\rm cont}H\|_2\asymp R^{-1/2}$ for nonzero weights, continuous nonzero-frequency bound $O_\varepsilon(q^{-1/2+\varepsilon}R)$, old cuspidal bound $O_\varepsilon(q^{-3/8+\varepsilon}R^{15/8})$, full cuspidal mass $\|P_{\rm cusp}H\|_2^2=\|F_D\|_2^4+o(1)$), quantitative conditions for crossing $1/6$, fixed-twist rough-sector Möbius reductions, and Khalil–Luethi / Ford–Maynard comparisons.

### Route O Formal Verification Scope (1,160 Newly Audited Public Theorems / 2,659 Audited Public Declarations)

Both Route O modules are imported by [FareyGoldbach.lean](lean/FareyGoldbach.lean) (`lake --log-level=error build +FareyGoldbach:olean`: 78 modules, 19,384 jobs, exit code 0) alongside all earlier formalizations.

| Module | Public / Owned theorems (Declarations) | Frozen `route-o` commit | Kernel-checked content |
| :--- | ---: | :--- | :--- |
| [TwistedMomentSixElevenths](lean/FareyGoldbach/TwistedMomentSixElevenths.lean) | 879 / 1,104 (1,964 / 2,335) | [`d195a8c`](https://github.com/longinuslkr-collab/farey-goldbach-grh/commit/d195a8c2515e76468a7fb6a1d942468454c68604) | Strict chain & $6/11$ endpoint geometry / balanced $5/9$ obstruction (`1/72`, `1/18`), denominator Möbius split (`v=4,6`) & four Type II channels, dyadic factor & spectral subdyad grouping (`v=30`, `(17,17)` vs `(17,19)`), unramified `(P,Q)=1` and exact discrete support vanishing (`(17,5,5,1)` vs `(2,2)`), separated dyadic spectral layer summation, Type I sharp-interval endpoint & zero-input regressions, `gcd⁻¹`-weighted block assembly, punctured-disk holomorphy via Mathlib differentiation under the integral, and `entireHeightMoment` $\to$ `envelopeMomentBound` $\to$ `compactHeightMoment` (`208` core public theorems, `10` `Prop` contracts, `22` predicates, `183` transitive dependency obligations across `52` declaration bodies, `1,137` declarations reached by `entireHeightMoment`, `0` `ContDiff ℝ ⊤`). |
| [HorocycleSemiprimeSpectrum](lean/FareyGoldbach/HorocycleSemiprimeSpectrum.lean) | 281 / 441 (695 / 889) | [`44ea9b8`](https://github.com/longinuslkr-collab/farey-goldbach-grh/commit/44ea9b8206f23709863f903c2bf145bea283100e) | All 12 finite algebraic/counting certificates ($\mathrm{SL}_2$ conjugacy, cover dilation, primitive rays, Selberg density, gcd completion, Ramanujan divisibility, coprime-allocated conductor divisors, centered residue fibres, four-cover traces, alias counts, prime-pair variance, rough-sector factorization), 13 rational exponent certificates (`25/167 < 3/19 < 1/6 < 1/3 < 1/2`, Sarnak–Ubis, Kim–Sarnak, joint loss `3\gamma+\lambda<1`, continuous/old-cusp/principal-cover/rough-sieve budgets), Poisson & Kuznetsov non-degeneracy regressions, and `routeO22_assembly` (`86` core theorems, `29` analytic contracts, `28` predicates, `207` same-module theorem dependencies, `ContDiff ℝ ∞` = 4 / `⊤` = 0). |

[RouteO21Audit.lean](lean/tests/RouteO21Audit.lean) and [RouteO22Audit.lean](lean/tests/RouteO22Audit.lean) verify all owned declarations and transitive axioms with `-DwarningAsError=true --trust=0` alongside `leanchecker`; every audited declaration depends strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero custom axioms, zero `ContDiff ℝ ⊤`).

```powershell
cd lean
$env:LEAN_NUM_THREADS="3"
lake --log-level=error build +FareyGoldbach:olean
lake --log-level=error env lean -DwarningAsError=true --trust=0 tests/RouteO21Audit.lean
lake --log-level=error env lean -DwarningAsError=true --trust=0 tests/RouteO22Audit.lean
lake --log-level=error env leanchecker FareyGoldbach.TwistedMomentSixElevenths
lake --log-level=error env leanchecker FareyGoldbach.HorocycleSemiprimeSpectrum
```

See [ROUTE_O_SUMMARY.md](notes/ROUTE_O_SUMMARY.md) for the Route O summary and links to the proof drafts.

---

## Route N Preprints (`v8.0.0`)

1. **Supercontraction for the Split Seesaw Modulo $p^2$** ([PDF](paper/ModP2SeesawSupercontraction_Prime.pdf), [TeX](paper/ModP2SeesawSupercontraction_Prime.tex), 26 pages). Proves double-short supercontraction $\|T_o\|\ll_\varepsilon p^{-9/8+\varepsilon}$ on odd short unit slots at $N=2p$ (yielding Weyl period decay $|W_p|\ll_\varepsilon p^{-1/8+\varepsilon}\to 0$ and a sharp $p^{9/8-\varepsilon}$ arbitrary-input double-short recovery lower bound), establishes $\asymp p^2$ Bruhat big-cell coefficient mass for short-identity synthesis alongside a uniform $(1-1/p)/2$ high-digit approximation obstruction for all $p\ge 11$ (verified across 93 primes $5\le p\le 499$, RMS `0.554068`, and 396 shear / 20,334,204 tangent-vector checks), lifts the orthogonal root coefficient to a full-rank $\mathrm{SL}_2$ Poincaré series with Kuznetsov unfolding, and proves the exact finite circle/Dirichlet detector and two-way $2\eta$ ratios threshold equivalence with Paper 10.
2. **Major-Arc Stripping and Averaged Schatten Bounds for a Balanced Exponential Kernel** ([PDF](paper/MajorArcStripping_Schatten4_Prime.pdf), [TeX](paper/MajorArcStripping_Schatten4_Prime.tex), 37 pages). Constructs explicit $\{0,1\}$ endpoint obstructions at $A=1, B=q/2$ ($|S|\gg q^{3/2}$), smooth rational zero-mode stripping $J=K-K_{\rm maj}$ at $D=q^{1/2-\eta}$ ($\ell^1$ cost $O_\varepsilon(q^{3/2-\eta+\varepsilon})$, $\|J\|_\infty\ll q/D$), and raw fourth-moment spikes $\gg q^4$ (fixed $h=1$ via Koukoulopoulos and twist-averaged); proves the unconditional twist-averaged fourth Schatten bound $\mathbb E_h \mathcal T_4(h)\ll_\varepsilon q^{23/6+\varepsilon}$ via Petrow–Young giving simultaneous $q^{3/2-\delta+\varepsilon}$ ($0<\delta<1/24$) bilinear bounds outside $O_\varepsilon(q^{5/6+4\delta+\varepsilon})$ twists, and sharp GRH $O_\varepsilon(q^{7/2+\varepsilon})$ matching an unconditional $\gg_\eta q^{7/2}(\log q)^2$ floor; rules out generic size-only $h=1$ proofs via $C_*(u)=1+\chi(u-1)$; establishes the exact incomplete Eisenstein unification $J(t)/H=F_D(g_{t,q}\mathbb Z^2)$ (orthogonal to all cusp forms, $\sum|\rho_b|^2\ll_\varepsilon q^{1/2+\varepsilon}$) reducing $h=1$ to the short-arc discrepancy criterion $\sum w_{b_1}w_{b_2}|\mathcal D_b|^2\ll_\varepsilon q^{5/6+\varepsilon}$; and reports reproducible checks on 1,204 primes plus $q=25{,}601$.
3. **Fixed-Twist Möbius Cancellation and Bilinear Estimates for a Balanced Exponential Kernel** ([PDF](paper/HorocycleMoebius_BalancedKernel_Prime.pdf), [TeX](paper/HorocycleMoebius_BalancedKernel_Prime.tex), 28 pages). Breaks the fixed-$h=1$ $q^{3/2}$ barrier unconditionally to **$|S_\mu(q)|\ll q^{3/2}/\log q$** (and the same for stripped $J$, with zero $\log\log q$ loss) via Siegel transforms on $\mathrm{SL}_2(\mathbb R)/\mathrm{SL}_2(\mathbb Z)$, Hecke conjugacy on $\Gamma^0(pr)$, Kim–Sarnak, Khalil–Luethi short-arc sampling, and highest-prime-block stratification with a shared Selberg square weight in both Cauchy–Schwarz factors; pushes unconditional fixed-$h=1$ arbitrary-coefficient bilinear power saving to **$0<\gamma<25/167$** (peak $q^{3/2-25/462+\varepsilon}$ at $\gamma=25/231$, $\Delta(1/8)=33/1024$) via fixed-level $\Gamma_0(rv)$ Kuznetsov, corrected $(1+T)^2+N/L$ oldform spectral large sieve, and Young's orthogonal Eisenstein basis; and proves uniform $O(q/\log q)$ moving-horocycle ($1\le h\le q^\xi$) equidistribution for all bounded multiplicative weights $|f|\le 1$ (including Liouville sign classes $\lambda=\pm 1$) plus unconditional $\sum_{d\in I_q}\Lambda(d)|K(d)|, \sum_{0<d<2q}\Lambda(d)\Lambda(2q-d)|K(d)|\ll q^{3/2}$.
4. **An Unconditional One-Sided Möbius Moment at Vanishing Height** ([PDF](paper/OneSidedMoebiusMoment_VanishingHeight_Prime.pdf), [TeX](paper/OneSidedMoebiusMoment_VanishingHeight_Prime.tex), 21 pages). Proves unconditionally that under a shrinking even smooth height average of width $\tau=(\log q)^{-b}$ ($1/2<b<1$), the sharp-cutoff one-sided Möbius twisted second moment of complete $|L(1/2+it,\chi)|^2$ modulo odd primes $q$ satisfies $\mathcal M(q,X;w_\tau)=1+O_{w,b,k}(\ell^{1-2b}+\ell^{b+k/2-1}\log\ell)$ past $X=q$ up to **$X=q(\log q)^k$** ($0\le k<2(1-b)$, benchmark $X=q(\log q)^{1/3}$ at $b=2/3$), combining height-integrated product AFE decay, partitioned Shiu bounds, multi-period rectangular Siegel-orbit sampling with $(q+D)$ cusp tails and $\sqrt{z^2+|G_T|^2}$ sieve envelopes, and finite-polynomial $B_{q,X}(s)$ diagonal contour shifting, alongside unconditional zero-height ($X=q/(\log q)^A, A>4$) and positive-displacement ($X=q^{1+\delta}, \delta<2\eta/(1-2\eta)$) companions.
5. **Goldbach at Twice a Prime: Exact Detector Inversion, Divisor-Block Coverage, and a Residual Criterion** ([PDF](paper/GoldbachTwicePrime_CoverageResidual.pdf), [TeX](paper/GoldbachTwicePrime_CoverageResidual.tex), 31 pages). Inverts Paper 10's scalar remainder $H^{2\sigma}\mathscr E_\eta(q)$ to physical space, resolves the explicit principal-character tail left by $X=q^2$ ($T_{q^2}=-\frac{H^2}{q-2}(I_c+o(1))$, eliminated at $X=q^2(\log q)^B$) and fixed-power product imbalance; proves unconditional arbitrary log-power cancellation $O_{A,\beta,V}(q(\log q)^{-A})$ and RH power saving in symmetric $2/2$ divisor blocks across **$4/9<\beta<1$** (four layers: fixed-modulus Baker $1/170100$, averaged Baker $1/24$ & Paper 3 $1/16$, Bloom–Maynard $6/13$, Paper 6 spectral transfer $4/9$); combines Paper 13's six-piece boundary $F(r)$ (extremum $3422/3037$) with GRH strips $\min(u,v)<1/2$ to compress the entire uncovered region into $\mathcal U_{\rm rem}\subset [1/2,1]^2$; and proves under Dirichlet GRH that $\lim_{\delta\downarrow 0}\limsup_q |\operatorname{Res}_\rho(q;f_\delta)|/q=0$ is necessary and sufficient for $R_\Lambda(2q)=2q\mathfrak S(2q)+o(q)$ and the distinct-prime count asymptotic.
6. **Hard-Cutoff Möbius Twists of the Dirichlet Second Moment at and Near the Central Point** ([PDF](paper/HardCutoffTwistedMoment_1529_1528_Prime.pdf), [TeX](paper/HardCutoffTwistedMoment_1529_1528_Prime.tex), 37 pages). Unconditionally advances single-piece two-sided **hard-cutoff** Möbius twisted second moments modulo odd primes $q$ past Paper 11's $27/53$ twice: (i) at the exact **central point $t=0$**, proves a $q$-power-saving asymptotic up to **$\kappa < 15/29 \approx 0.51724$** ($+12/1537$ past $27/53$, removing GRH from sharp cutoffs and raising the single-piece central nonvanishing bound to **$15/44$**) via $AM\le BN$ orientation, one-sided Möbius decomposition, integer-point logarithmic interpolation, and finite modular Fourier completion; and (ii) under height averaging, combines oriented complex contour shifts $\Im t=H_\eta\epsilon_B\operatorname{sgn}(r)$, per-block thresholds $c=2a/3+\rho$ (reaching $9/17$ elementarily), and Paper 6's full inverse Kuznetsov spectrum to reach **$\kappa < 15/28 \approx 0.53571$** ($+39/1484$ past $27/53$) with $q$-power saving for exponential-type entire windows ($\tau^{-1}=o(\log q)$) and arbitrary log-power saving $O_A((\log q)^{-A})$ for any fixed even $w\in C_c^\infty(\mathbb R)$ at $\tau=(\log q)^{-b}$ ($1/2<b<1$) or $\tau=1$.

### Route N Formal Verification Scope (904 Explicit Public Theorems / 1,350 Audited Public Declarations)

All six Route N modules are imported by [FareyGoldbach.lean](lean/FareyGoldbach.lean) (`lake build +FareyGoldbach:olean`: 76 modules, 19,378 jobs, exit code 0) alongside all earlier formalizations.

| Module | Explicit / Audited public | Frozen `route-n` commit | Kernel-checked content |
| :--- | ---: | :--- | :--- |
| [ModP2SeesawSupercontraction](lean/FareyGoldbach/ModP2SeesawSupercontraction.lean) | 254 / 353 | [`59d855a`](https://github.com/longinuslkr-collab/farey-goldbach-grh/commit/59d855a6bb0fc3deac018af3ace0b6f1ab75b59d) | Complex-linear unitary equivalence of the short high block, fourth-trace & Weyl decay / $p^{-9/8+\varepsilon}$ supercontraction & $p^{9/8-\varepsilon}$ recovery lower bound (from explicit `ShortBoxLatticeInput` and `KatzTwistedKloostermanInput`), Bruhat big-cell exact synthesis & $(1-1/p)/2$ high-digit obstruction (shifted witness $4^2=2\cdot 8=16$), lower congruence shear, and exact finite circle/character detectors & two-way $2\eta$ threshold equivalence (`8 + 143 + 39 + 88 + 18 + 54` public, `+ 77` private). |
| [MajorArcSchatten4](lean/FareyGoldbach/MajorArcSchatten4.lean) | 126 / 150 | [`8fb7d85`](https://github.com/longinuslkr-collab/farey-goldbach-grh/commit/8fb7d8533a045dfe643074b4030dd5befe279d09) | Gram fourth-moment & bilinear Schatten-4 bounds, hard-window monotonicity, Markov simultaneous exceptional-set bound ($23/6$, $5/6+4\delta<1$), GRH $7/2$ vs rank-floor $7/2$, additive/multiplicative/twist Parseval, quadratic-character $q^4$ countermodel, shifted-divisor criterion, and full D3 incomplete Eisenstein / Hecke degree / zero-mode equivalence (`85` required core theorems verified, `+ 43` private, `199` internal). |
| [HorocycleMoebiusBalanced](lean/FareyGoldbach/HorocycleMoebiusBalanced.lean) | 112 / 167 | [`1c55c68`](https://github.com/longinuslkr-collab/farey-goldbach-grh/commit/1c55c6822ad6ed19507fc01a1d225f2308e1440a) | All **23** typed Appendix A Specs and **22** analytic contracts: $\mathrm{SL}_2$ conjugacy, $\Gamma^0(pr)$ period & $(p+1)(r+1)$ Hecke cover, moving-stride $1\le J\le q$ rebase, stratified Ramaré & bilateral Selberg square sieve (including general $|f|\le 1$ square-factor error), Atkin–Lehner inverse Kloosterman reindexing, Hecke inversion & $(1+T)^2+N/L$ oldform density, $25/167$ / $25/231$ / $25/462$ / $33/1024$ exponent ledger, Heath–Brown $k=3$, parity characters, and Theorems 1–3 assembly (`487` module constants, `+ 36` private). |
| [OneSidedMoebiusMoment](lean/FareyGoldbach/OneSidedMoebiusMoment.lean) | 99 / 157 | [`4dec2c4`](https://github.com/longinuslkr-collab/farey-goldbach-grh/commit/4dec2c4b55ed88262f66d1a04926f1704cdc882c) | Feasible domain $1/2<b<1, 0\le k<2(1-b)$ & benchmark $(2/3,1/3)$, primitive parity orthogonality & root-number product, partitioned Shiu exponents, balanced determinant-1 lattice & multi-period $(q+D)$ tail, Ramaré square correction, Selberg $z$-preservation, Abel summation, double-pole residue & even-height cancellation, and conditional moment assembly using Mathlib `ContDiff ℝ ∞` and `1 ≤ S.lo` (`478` module declarations, `+ 28` explicit / `186` audited private). |
| [N2QCoverageResidual](lean/FareyGoldbach/N2QCoverageResidual.lean) | 186 / 253 | [`41d32b2`](https://github.com/longinuslkr-collab/farey-goldbach-grh/commit/41d32b2e55f4ef297f51c66487a2b1c5ebf1df71) | Signed parity kernel & $A+B=2q\implies AB\le q^2$, $\eta$-independence & $X=q^2(\log q)^B$ tail, four-layer symmetric $\beta>4/9$ budgets ($1/170100, 1/24, 1/16, 6/13, 4/9$) & sharp-endpoint smoothing/tail inequalities, six-piece $F(r)$ joins & unique $3422/3037$ extremum & $\mathcal U_{\rm rem}\subset [1/2,1]^2$, non-unit reduction, and Theorem 4 bidirectional Hardy–Littlewood & distinct-prime equivalence (`598` declarations, `35 + 43 + 39 + 62 + 56 + 11` public, `+ 40` private). |
| [TwistedMoment1528](lean/FareyGoldbach/TwistedMoment1528.lean) | 127 / 270 | [`56caae7`](https://github.com/longinuslkr-collab/farey-goldbach-grh/commit/56caae71f69097361957c3b6b34ee1fdddfc25ed) | Strict chain $27/53<15/29<9/17<15/28<5/9$ & $15/44$, all 6 central-point rows & finite completion/summation-by-parts/parity-residue identities, oriented complex displacement $\Im t=H_\eta\epsilon_B\operatorname{sgn}(r)$ & Gamma strip bounds, per-block $c=2a/3+\rho$ & residual clearance, exact $\chi=0$ (`rawSpectralExact`) & padded $+2\chi$ (`rawSpectralPadded`) spectral budgets, `criticalBlock` $(27/56,15/28)$ equivalence, `CompactWindow` (`ContDiff ℝ ∞`), and `entireHeightMoment` $\to$ `envelopeMomentBound` $\to$ `compactHeightMoment` transfer (`628` declarations, `81` core theorems + `16` `Prop` contracts, `+ 25` private). |

[RouteM15Audit.lean](lean/tests/RouteM15Audit.lean) and [RouteN16Audit.lean](lean/tests/RouteN16Audit.lean)–[RouteN20Audit.lean](lean/tests/RouteN20Audit.lean) verify the transitive axiom dependencies of all Route N theorems with `-DwarningAsError=true --trust=0`; every reported set is strictly a subset of `propext`, `Classical.choice`, and `Quot.sound` (zero `sorryAx`, zero custom axioms).

```powershell
cd lean
$env:LEAN_NUM_THREADS="3"
lake build +FareyGoldbach:olean
lake env lean -DwarningAsError=true --trust=0 tests/RouteM15Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteN16Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteN17Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteN18Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteN19Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteN20Audit.lean
```

See [ROUTE_N_SUMMARY.md](notes/ROUTE_N_SUMMARY.md) for the Route N summary and links to the proof drafts.

---

## Route M Preprints (`v7.0.0`)

1. **Beyond the nine-eighths threshold for unconditional sharp-cutoff truncated Goldbach correlations** ([PDF](paper/Spectral3422_UnconditionalTruncatedGoldbach.pdf), [TeX](paper/Spectral3422_UnconditionalTruncatedGoldbach.tex), 25 pages). Unconditionally advances the maximum sharp-cutoff truncated Goldbach cutoff-product exponent $a+b$ past Paper 9's $9/8$ barrier to **$3422/3037 \approx 1.12677 = 9/8 + 43/24296$** across $\mathcal{D}_{3422/3037}=\{a+b>1,\; b<6/11,\; 5a+2b<4,\; 264a+713b<542\}$ (vertices $(5/11,6/11)$, $(421/726,6/11)$, $(1768/3037,1654/3037)$, $(2/3,1/3)$, LP certificate $a+b=\frac{449}{3037}(5a+2b)+\frac{3}{3037}(264a+713b)$, outer two-wall ceiling $62/55$). Replaces the low-level geometric length row with Paper 6's complete inverse spectral old-density row, splits the high-level integer-lift guard at $\ell_0=1/200$ via the corrected lift bound $R_O\le 3\ell+7a+9b-9p-S-V_d-\Delta_k\le -5089/607400$, establishes an exhaustive case-routing partition across all equality boundaries, and introduces a parent-dependent weight-2 switch $h_*\in(h_-,h_+)$ yielding uniform nonzero-frequency power saving $O_{f_0,\eta,\varepsilon}(N^{1-\eta+\varepsilon})$ (and the same full error under RH) along the entire contracted frontier $P_1P_2$.
2. **Short-Support Seesaw Contraction Modulo $p^2$, Global Theta-Period Extraction, and a Sharp $p^1$ Inversion Obstruction at $N=2p$** ([PDF](paper/ModP2SeesawContraction_Prime.pdf), [TeX](paper/ModP2SeesawContraction_Prime.tex), 15 pages). For any odd prime $p$, $m=p^2$, and $N=p\nu$ ($\nu\in\mathbb{F}_p^\times$), proves that the finite-ring seesaw slot operator $T=C^*\mathcal{F}C$ splits orthogonally into a high-digit block $T_{\rm hi}$ equal to $p^{-1}$ times an explicit unitary permutation (singular value $p^{-1}$, inverse singular value $p$) and a zero-digit block $T_0$ controlled by Katz Theorem 4.1.1 ($\beta_{p,\nu}\le 2p^{-1/2}$), yielding $\|P_{I_2}TP_{I_1}\|\le p^{-1}+2\sqrt{L(I_1)L(I_2)}\,p^{-3/2}$ ($p^{-1}+2p^{-3/2}$ on odd short support $I_{\rm odd}$ and an elementary $3/p$ bound). Establishes the exact high-frequency mass identity ($1-1/p$ on $I_{\rm odd}$, with $p=5$ the unique deviation for full short-support $\Lambda(M)\Lambda(2p-M)$) and norm-preserving primitive root-unipotent projections $C^*U_bC=\phi^{-1}\Pi_{\rm hi}$ (plus exact $1/\phi, 1/(p-1)$ eigenvalues at $v_p(b)=1$), lifts both the arithmetic Goldbach form $\langle v,a\rangle$ and Weyl pairing $\langle v,T_o a\rangle$ into zero-tail global adelic theta periods at $N=2p$, and proves a sharp $p^1$ arbitrary-input inversion obstruction isolating the centered discrepancy $G(2p)-2p\mathfrak{S}(2p)=\Delta_p+\langle v,T_o a\rangle$ ($|\langle v,T_o a\rangle|=O(\log p)$).

### Route M Formal Verification Scope (352 Explicit Public Theorems / 412 Audited Declarations)

Both Route M modules are imported by [FareyGoldbach.lean](lean/FareyGoldbach.lean) (`lake build +FareyGoldbach:olean`: 19,366 jobs, exit code 0) alongside all earlier formalizations.

| Module | Explicit public theorems | Frozen `route-m` commit | Kernel-checked content |
| :--- | ---: | :--- | :--- |
| [Spectral3422](lean/FareyGoldbach/Spectral3422.lean) | 123 | [`2477b81`](https://github.com/longinuslkr-collab/farey-goldbach-grh/commit/2477b81280d0fa387aeb0ed6701ac3285de12b2c) | 4-vertex geometry, 6-vertex directed union, symmetric increment, LP bound `3422/3037`, `+43/24296`, `62/55` outer ceiling, and `IsLUB` (`42`), ten-variable ledger, low-level & high-level small-lift `-5089/607400` replacements, `5/88` non-unit margins, and `7/11` spacing (`36`), 17-row four-vertex table and exhaustive Proposition 5.1 routing with all equalities (`12`), and corner contraction, parent-dependent weight-2 switch, inward `P_1P_2` strip `-4\eta`, and padding absorption (`33`) (+ 20 private helpers; 456 total theorem constants audited). |
| [ModP2Seesaw](lean/FareyGoldbach/ModP2Seesaw.lean) | 229 | [`2b23fad`](https://github.com/longinuslkr-collab/farey-goldbach-grh/commit/2b23fad611bada81b75d9f22dc1bdf92f706e7b8) | End-to-end concrete finite-ring seesaw operator `T = C^* F C`: unit-slot orthonormality, double Kloosterman kernel, mod-$p^2$ stationary phase and root lift, orthogonal block split `T = T_hi + T_0`, `(p-1)^2`-dim high-digit `p^{-1}` scaled unitary & `p` two-sided inverse, square-class even convolution, short-support compression from explicit `KatzEvenKloostermanBound` alone & unconditional elementary `3/p` bound, high-frequency mass identity & `p=5` criterion, concrete primitive root-unipotent `C^* U_b C = \phi^{-1}\Pi_{\rm hi}`, norm-preserving direct sum & pairing, `v_p(b)=1` eigenvalues `1/\phi, 1/(p-1)`, and sharp rank-nullity inversion lower bound & high-frequency exact inversion (+ 56 private helpers; 289 audited public theorem declarations). |

[RouteM13Audit.lean](lean/tests/RouteM13Audit.lean) (123 explicit public / 456 theorem constants) and [RouteM14Audit.lean](lean/tests/RouteM14Audit.lean) (229 explicit public / 289 audited public theorem declarations + 24 explicit `#print axioms`) verify the transitive axiom dependencies of all Route M theorems with `-DwarningAsError=true --trust=0`; every reported set is a subset of `propext`, `Classical.choice`, and `Quot.sound` (zero `sorryAx`, zero custom axioms).

```powershell
cd lean
$env:LEAN_NUM_THREADS="3"
lake build FareyGoldbach
lake env lean -DwarningAsError=true --trust=0 tests/RouteM13Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteM14Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteL10Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteL11Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteL12Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteK7Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteK8Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteK9Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteJ49Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteJ5Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteGHIAudit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteFAudit.lean
```

See [ROUTE_M_SUMMARY.md](notes/ROUTE_M_SUMMARY.md) for the Route M summary and links to the proof drafts.

---

## Route L Preprints (`v6.0.0`)

1. **Hyperbolic Truncation and Parity-Resolved Ratios of Dirichlet $L$-Functions at Prime Conductors under GRH** ([PDF](paper/HyperbolicDirichletRatios_GRH.pdf), [TeX](paper/HyperbolicDirichletRatios_GRH.tex), 21 pages). Assuming Dirichlet GRH, proves parity-resolved `2/2` and `2/1` ratios of Dirichlet $L$-functions modulo odd primes $q$ on independent logarithmic height boxes $|\Im|\le C\log q$ with error $O(q^{-\eta+\varepsilon})$, obtains the merged right-line bound $O(q^{-2\eta+\varepsilon})$ and three-lines strip bound $O(q^{-(\eta+\theta)+\varepsilon})$ ($0<\theta<\eta$) separating the swapped term on the absolute scale $o(q^{-2\theta})$, and establishes the exact $2\eta$ pointwise scalar Goldbach transfer criterion at $N=2q$ via Barnes's first lemma and conductor projection.
2. **Twisted Second Moments of Dirichlet $L$-Functions Modulo a Prime with a Single-Piece Möbius Mollifier Beyond $51/101$** ([PDF](paper/SinglePieceMoebiusTwistedMoment_Prime.pdf), [TeX](paper/SinglePieceMoebiusTwistedMoment_Prime.tex), 21 pages). Unconditionally advances the prime-modulus twisted second moment for a single-piece smooth Möbius mollifier $w_n=\mu(n)W(n/X)$ ($X=q^\kappa$) from $51/101$ to **$\kappa < 27/53$** (an improvement of $24/5353$, with explicit rational benchmark $(\kappa,c)=(127/250,7/20)$ and saving $\Delta=7/200000$) via a completely self-contained proof combining equal-cutoff Möbius convolution, an elementary fourth-moment bound, and all-signs classical Weil bounds; under Dirichlet GRH, upgrades the smooth cutoff to the sharp cutoff $w_n=\mu(n)\mathbf{1}_{n\le X}$ across $0<\kappa<27/53$ with positive saving $\Delta_{\rm sharp}(\kappa,C_0,C_1)$.
3. **One-Sided Prime Marking for Binary Goldbach: Sharp Averaged Variance, Rough-Slope Benchmarks, One-Sided Vaughan Reductions, and Countermodel Boundaries** ([PDF](paper/OneSidedPrimeMarking_BinaryGoldbach.pdf), [TeX](paper/OneSidedPrimeMarking_BinaryGoldbach.tex), 20 pages). Proves an unconditional almost-all-$N$ common-box $(1+o(1))T$ theorem for one-sided prime marking, an unconditional fixed-$N$ rough-slope variance cancellation $o(T)$ ($B\ge 1$) with an explicit primorial counterexample achieving $(1-B)^2$ on $0<B<1$, a fixed-$N$ one-sided Vaughan constant-$1$ reduction $\mathcal{S}=T+B_{\rm II}+o(T)$ alongside an EH balanced-block evaluation and a Bettin–Chandee §9 smooth model ($\theta<1/78$), and a countermodel dichotomy ($2P<y$ Hoeffding vs. fixed-power EH detection with Selberg remainder $O(P^{1/2}(\log P)^5)$) together with the $z=N^{1/3}$ rough-semiprime parity barrier.

### Route L Formal Verification Scope (73 Audited Public Theorems)

All three Route L modules are imported by [FareyGoldbach.lean](lean/FareyGoldbach.lean) alongside the original formalization, Route F, Route GHI, Route J, and Route K modules.

| Module | Audited public theorems | Frozen `route-l` commit | Kernel-checked content |
| :--- | ---: | :--- | :--- |
| [DirichletRatios](lean/FareyGoldbach/DirichletRatios.lean) | 28 | [`bd50012`](https://github.com/longinuslkr-collab/farey-goldbach-grh/commit/bd50012e49c24bfdf0764e5ff7f6dd457b4ac01c) | Primitive parity counts and orthogonality (`4`), unique diagonal witness (`1`), local Euler factorizations and reciprocal zeta at $1$ (`6`), Gamma reflection $X_{q,j}(a)X_{q,j}(1-a)=1$, pole cancellation, and coalesced-pole division (`5`), hyperbolic/merged/three-lines exponents (`8`), and scalar transfer and pointwise $N=2q$ threshold reductions (`4`) (+ 10 private helpers, 3 private defs; `DirichletGRHInput ↔ FareyGoldbach.DirichletGRH`). |
| [MoebiusTwistedMoment](lean/FareyGoldbach/MoebiusTwistedMoment.lean) | 28 | [`8b37974`](https://github.com/longinuslkr-collab/farey-goldbach-grh/commit/8b37974dc95996e41fad2a988976ee4a2fbe644a) | Equal-cutoff Möbius convolution, three-factor block splitting, forward/reverse Poisson and mixed-block exponent ledger, all-signs Weil/Ramanujan exponents, strict $27/53$ feasibility and $+24/5353$ improvement over $51/101$, explicit $(127/250, 7/20)$ rational certificate ($\Delta=7/200000$), and sharp-cutoff exponent reductions (`28` public theorems, `0` private helpers). |
| [OneSidedPrimeMarking](lean/FareyGoldbach/OneSidedPrimeMarking.lean) | 17 | [`4634d15`](https://github.com/longinuslkr-collab/farey-goldbach-grh/commit/4634d153ca05385c1bf219beb370be94338e35fc) | Row sums and exact variance expansion (`2`), unique marking and good-row isolation (`4`), odd-prime and 2-adic singular-series local averages (`5`), and Bettin–Chandee balanced-scale exponents ($\theta<1/78$), logarithmic constant bound, and cubic-root rough-semiprime parity split (`6`) (+ 1 private helper `pow_length_le_prod`). |

[RouteL10Audit.lean](lean/tests/RouteL10Audit.lean) (28 theorems), [RouteL11Audit.lean](lean/tests/RouteL11Audit.lean) (28 theorems), and [RouteL12Audit.lean](lean/tests/RouteL12Audit.lean) (17 theorems) verify the transitive axiom dependencies of all **73** Route L public theorems with `-DwarningAsError=true --trust=0`; every reported set is a subset of `propext`, `Classical.choice`, and `Quot.sound` (zero `sorryAx`, zero custom axioms).

```powershell
cd lean
$env:LEAN_NUM_THREADS="3"
lake build FareyGoldbach
lake env lean -DwarningAsError=true --trust=0 tests/RouteL10Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteL11Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteL12Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteK7Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteK8Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteK9Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteJ49Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteJ5Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteGHIAudit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteFAudit.lean
```

See [ROUTE_L_SUMMARY.md](notes/ROUTE_L_SUMMARY.md) for the Route L summary and links to the proof drafts.

---

## Route K Preprints (`v5.0.0`)

1. **Asymmetric Binary Goldbach with a Logarithmically Small Prime** ([PDF](paper/AsymmetricBinaryGoldbach_SmallPrime.pdf), [TeX](paper/AsymmetricBinaryGoldbach_SmallPrime.tex), 33 pages). Assuming Dirichlet GRH, proves the Hardy–Littlewood asymptotic $R_M(N) = M\mathfrak{S}_2(N) + o(M)$ on a single density-one set of even targets in $[X,2X]$, simultaneously for all $M_0 \le M \le X$ whenever $M_0/((\log X)^2(\log\log X)^4)\to\infty$, together with the uniform fixed-cutoff exceptional-set bound $E_M(X)\ll_C X(\log X)(\log(2M))^2/\sqrt{M}$ ($L^2\ell^C \le M \le X$, $C>4$). Establishes two sufficient regions for prescribed output windows $[X,X+H]$ (including polylogarithmic $H$ just above $(\log X)^6$ alongside partner cutoff $M$ near $\sqrt{X}$ times explicit log factors, and an unconditional consecutive-prime-gap obstruction), deduces a zero-exception pointwise ternary Goldbach asymptotic with $p_1 \le H$, $p_2 \le M$ ($1\le H\le N/4$, $M\le N-H$) down to $H/((\log N)^6(\log\log N)^2)\to\infty$ and $M/(\sqrt{N}\log N(\log\log N)^2)\to\infty$, and gives a separate unconditional zero-density proof for $X^{2/15+\varepsilon}\le M\le X$.
2. **Extremely Asymmetric Binary Goldbach in Arithmetic Progressions** ([PDF](paper/APAsymmetricBinaryGoldbach_SmallPrime.pdf), [TeX](paper/APAsymmetricBinaryGoldbach_SmallPrime.tex), 19 pages). Assuming Dirichlet GRH, proves a simultaneous density-one Hardy–Littlewood asymptotic for labelled prime pairs $N=p+p'$ with $p\le M$, $p\equiv b_1\pmod r$, and $p'\equiv b_2\pmod r$ for arbitrary composite moduli $r\ge 1$ and arbitrary reduced residue classes $b_1, b_2 \bmod r$ (with exact local factor $1$ at $p=2$ for even $r$ and $2$ for odd $r$). Establishes a three-term progression-coordinate mean-square bound, uniform fixed-cutoff exceptional-set estimates $E_{M,r}(X;b_1,b_2)\ll (X/r)\min\{1,F(M)\}$, and three explicit ranges: $M_0\gg_\omega r^3(\log X)^2(\log\log X)^4$ for $r\asymp (\log X)^B$, $M_0\gg_\omega r^3(\log X)^6$ for $r\asymp X^\theta$ ($0<\theta<1/3$), and $r(\varphi(r)/r)^2(\log X)^2/X^{1/3}\to 0$ at $M_0\asymp X$.
3. **The nine-eighths threshold for unconditional sharp-cutoff truncated Goldbach correlations** ([PDF](paper/SpectralNineEighths_UnconditionalTruncatedGoldbach.pdf), [TeX](paper/SpectralNineEighths_UnconditionalTruncatedGoldbach.tex), 25 pages). Advances the maximum unconditional sharp-cutoff truncated Goldbach product exponent $a+b$ from $46/41$ (Route GHI / Route J) to **$9/8$** (a strict increment of $1/328$) throughout $\mathcal{D}_{9/8}=\{1<a+b<9/8,\; b<6/11,\; 5a+2b<4\}$ and its reflection, expanding the directed outer boundary to six exact vertices $(2/5,3/5)$, $(5/9,5/9)$, $(25/44,6/11)$, $(51/88,6/11)$, $(7/12,13/24)$, $(2/3,1/3)$. Achieves the uniform nonzero-frequency power saving $O_{f_0,\eta,\varepsilon}(N^{1-\eta+\varepsilon})$ (and the same full error under RH, uniformly in $\theta$) along the entire contracted $9/8$ edge $a=9/8-\theta-\eta$, $b=\theta-\eta$ ($13/24\le\theta\le 6/11$, $0<\eta\le 10^{-5}$) by combining signed full-conductor root-number folding, prime-local CRT residue-graph Parseval bounds, weight-2 reverse Kuznetsov/Petersson splicing at $h_*=39/880$, and low-level zero-axis absorption.

### Route K Formal Verification Scope (391 Audited Public Theorems)

All three Route K modules are imported by [FareyGoldbach.lean](lean/FareyGoldbach.lean) alongside the original formalization, Route F, Route GHI, and Route J modules.

| Module | Audited public theorems | Frozen `route-k` commit | Kernel-checked content |
| :--- | ---: | :--- | :--- |
| [AsymmetricGoldbach](lean/FareyGoldbach/AsymmetricGoldbach.lean) | 44 | [`2a5fbd2`](https://github.com/longinuslkr-collab/farey-goldbach-grh/commit/2a5fbd23556d19477fcd843189998fab88797074) | Major/minor arc geometry and global budget (`9`), sharp bracketing and geometric-grid common exceptional set (`5`), Ramanujan/Euler/discrete-model/window-tail identities (`10`), 2D phase diagram, prime-gap obstruction, and ternary Corollary 2.2 reductions (`12`), and classical `2/15` density margin + Theorems 1–3 assembly (`8`) (+ 130 private helpers). |
| [APAsymmetricGoldbach](lean/FareyGoldbach/APAsymmetricGoldbach.lean) | 165 | [`7bf05d8`](https://github.com/longinuslkr-collab/farey-goldbach-grh/commit/7bf05d88a65c35c62c59352c2b83e1fd892eaaf3) | Progression coordinates, compatible targets, and prime powers (`26`), character projection and numerator orthogonality (`30`), coprime singular series, local factors at $2$, and square-mean tails (`11`), lattice kernels, arc completion, three-row budgets, and grid interpolation (`67`), and fixed-cutoff bounds, simultaneous density-one asymptotics, and Corollary 2's three modulus ranges via `Paper8AnalyticInputs` (`31`) (+ 163 private helpers). |
| [SpectralNineEighths](lean/FareyGoldbach/SpectralNineEighths.lean) | 182 | [`9d13ce6`](https://github.com/longinuslkr-collab/farey-goldbach-grh/commit/9d13ce6a60f4d03f2767a95c2c801a5bb330d628) | Exact ten-variable normalization, primitive rows, and corners (`50`), endpoint padding and exact-representative transport (`16`), prime-local exponent bounds and bipartite non-negative-population Cauchy–Schwarz (`16`), directed/reflected 4- and 6-vertex geometry, `46/41 < 9/8` (`+1/328`), and `IsLUB = 9/8` (`45`), sub-block contraction, weight-2 splicing at $h_*=39/880$, and uniform $\sigma=\eta$ saving (`40`), and supporting finite arithmetic (`15`) (+ 42 private helpers; 287 audited public declarations in total). |

[RouteK7Audit.lean](lean/tests/RouteK7Audit.lean) (44 theorems), [RouteK8Audit.lean](lean/tests/RouteK8Audit.lean) (165 theorems), and [RouteK9Audit.lean](lean/tests/RouteK9Audit.lean) (182 theorems / 287 public declarations) verify the transitive axiom dependencies of all **391** Route K public theorems with `-DwarningAsError=true --trust=0`; every reported set is a subset of `propext`, `Classical.choice`, and `Quot.sound` (zero `sorryAx`, zero custom axioms).

```powershell
cd lean
$env:LEAN_NUM_THREADS="3"
lake build FareyGoldbach
lake env lean -DwarningAsError=true --trust=0 tests/RouteK7Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteK8Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteK9Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteJ49Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteJ5Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteGHIAudit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteFAudit.lean
```

See [ROUTE_K_SUMMARY.md](notes/ROUTE_K_SUMMARY.md) for the Route K summary and links to the proof drafts.

---

## Route J Preprints (`v4.0.0`)

1. **The spectral $4/9$ threshold for unconditional sharp-cutoff Goldbach correlations** ([PDF](paper/SpectralFourNinths_UnconditionalTruncatedGoldbach.pdf), [TeX](paper/SpectralFourNinths_UnconditionalTruncatedGoldbach.tex), 33 pages). Advances the unconditional sharp-cutoff truncated Goldbach balanced threshold from $5/11$ ($Y=Z=N^{6/11-\eta}$) to **$4/9$** ($Y=Z=N^{5/9-\eta}$, product $YZ=N^{10/9-2\eta}$) for every fixed $0<\eta<5/9$, with explicit nonzero-frequency saving $O_{f_0,\eta,\varepsilon}(N^{1-9\eta/8+\varepsilon})$ on $0<\eta\le 1/99$ (and the full RH error bound $O_{f_0,\eta,\varepsilon}(N^{1-9\eta/8+\varepsilon})$). A forward Kuznetsov/Petersson trace formula on the inverted spectral square, followed by double $k$-ladder Poisson summation, stationary-phase bounds, and a non-unit gcd average at large primitive level $q_0>2X_1$, closes all ten exponent variables across the open quadrilateral $\mathcal D_{\mathrm{new}}=\{a+b>1,\; 5a+2b<4,\; 4a+5b<5,\; 2a+7b<5\}$ and its reflection, filling the central V-notch around $(6/11,6/11)$.
2. **Sharp Möbius Boxes and Localized Rough-Prime Parity under GRH** ([PDF](paper/MidscaleSharpBox_LocalizedRoughParity_GRH.pdf), [TeX](paper/MidscaleSharpBox_LocalizedRoughParity_GRH.tex), 36 pages). Under Dirichlet GRH, establishes five main results: (i) a sharp-cutoff Möbius divisor box Fourier bound $\|\widehat F_U\|_\infty\ll_\varepsilon X^{b(\gamma)+\varepsilon}$ with $b(\gamma)=\max\{(1+\gamma)/2,\min(1-\gamma,3/4)\}$ ($b(1/3)=2/3$, sharp up to $X^\varepsilon$ on $1/3\le\gamma\le 1$ including an unconditional lower bound at $\gamma=1$, with uniform $X^{1/2+\eta}$ short-window bounds for $1\le U\le X^{5/11}$ and $X^{1/3+\eta}$ at $U=X^{1/3}$); (ii) pointwise ternary rough-prime parity with a short prime $P\ge L^{C(A)}$ past the $\exp(\sqrt L)$ barrier across $y\le\exp(L^\alpha)$ and $y\le N^{c/\log L}$, exact Dickman transition limits ($u\log u/\log L\to\infty$), fixed-power Dickman main terms at $y=N^\delta$ ($0<\delta<1$), and pure power saving $N^{-\theta/32}$ at $y=1, P=N^\theta$; (iii) binary fixed-power rough parity asymptotics $P_f(N,N^\delta)=-\rho_{\mathrm D}(1/\delta-1)\mathfrak S_2(N)N/(\log N)^2+o_\delta(X/(\log X)^2)$ ($0<\delta<1/2$, $f\in\{\mu,\lambda\}$) for all but $o_\delta(H)$ even integers in every short window $[X,X+H]$ with $H/(\log X)^6\to\infty$; (iv) joint arithmetic-progression and short-interval localization of reflected prime and Möbius correlations for $Nr/H\le L^B$; and (v) an unconditional shared-cofactor diagonalization criterion $\min(3Y,H/q_0)<r_0/(r_0,q_0)$ together with two explicit sharpness counterexamples.

### Route J Formal Verification Scope (161 Audited Public Theorems)

Both Route J modules are imported by [FareyGoldbach.lean](lean/FareyGoldbach.lean) alongside the original formalization, Route F, and Route GHI modules.

| Module | Audited public theorems | Frozen `route-j` commit | Kernel-checked content |
| :--- | ---: | :--- | :--- |
| [SpectralFourNinths](lean/FareyGoldbach/SpectralFourNinths.lean) | 54 | [`2dd75ea`](https://github.com/longinuslkr-collab/farey-goldbach-grh/commit/2dd75eae42fb554075d28968a247b7ccf1054b9a) | Double-Poisson congruences and shifted phase identities over $\mathbb Z$, ten-variable bounds and spectral corner evaluations over $\mathbb R$, parent margins, sub-block contraction, balanced $-9\eta/8$ saving, directed and symmetric added regions, and balanced `IsLUB = 5/9` / `IsGLB = 4/9` bounds (+ 19 private helpers). |
| [MidscaleLocalizedParity](lean/FareyGoldbach/MidscaleLocalizedParity.lean) | 107 | [`827caf6`](https://github.com/longinuslkr-collab/farey-goldbach-grh/commit/827caf6a6b130c1376203894da7a84c50a0ab822) | Box exponent bounds, finite Parseval and convolution energy, $\gamma=1$ lower bound, circle orthogonality, Bonferroni/Dickman/unsifted limit budgets, Farey cells, real-window counting and short-window exceptional-set limits, joint AP/interval congruence and BV localization, effective-step divisibility, localized raw square, labeled edge-chain propagation, and two counterexamples (+ 15 private helpers). |

[RouteJ49Audit.lean](lean/tests/RouteJ49Audit.lean) (54 public theorems) and [RouteJ5Audit.lean](lean/tests/RouteJ5Audit.lean) (107 public theorems) verify the transitive axiom dependencies of all **161** Route J public theorems with `-DwarningAsError=true --trust=0`; every reported set is a subset of `propext`, `Classical.choice`, and `Quot.sound` (zero `sorryAx`, zero custom axioms).

```powershell
cd lean
$env:LEAN_NUM_THREADS="3"
lake build FareyGoldbach
lake env lean -DwarningAsError=true --trust=0 tests/RouteJ49Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteJ5Audit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteGHIAudit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteFAudit.lean
```

See [ROUTE_J_SUMMARY.md](notes/ROUTE_J_SUMMARY.md) for the Route J summary and links to the proof drafts.

---

## Route GHI Preprints (`v3.0.0`)

1. **Elementary $6/13$ and spectral $5/11$ bounds for trilinear Möbius–Kloosterman sums and unconditional sharp-cutoff Goldbach correlations** ([PDF](paper/SpectralFiveElevenths_UnconditionalTruncatedGoldbach.pdf), [TeX](paper/SpectralFiveElevenths_UnconditionalTruncatedGoldbach.tex), 38 pages). Improves the balanced composite-modulus trilinear threshold from $8/17$ and $7/15$ to $6/13$ purely elementarily (factored-modulus Cauchy–Schwarz and joint fourth moment, with an exact four-segment unbalanced boundary and all-even-moment obstruction) and to $5/11$ via the full same-cusp Kuznetsov trace formula (with BHM Lemma 1(a) / five-derivative Bessel bounds, unramified Hecke merging, oldform reduction, and continuous spectrum). Generalizing the Type I cutoff to $r(p,a,b)=\min(b/3,(p-2a+b)/3)$ determines the exact oriented spectral triangle $\mathcal D_{\mathrm{spec}}=\{a+b>1,\; 5a+2b<4,\; 2a+9b<6\}$ (subsuming both elementary regions on $[1/2,1]^2$ with peak product $YZ=N^{46/41-\varepsilon}$ at $(24/41,22/41)$) and yields an **unconditional** sharp-cutoff truncated Goldbach asymptotic $\mathcal R_{Y,Z}(N)=N\widehat f_0(0)\mathfrak S(N)+O(N\exp(-c_0(\log N)^{3/5}(\log\log N)^{-1/5}))$ throughout $\mathcal D_{\mathrm{spec}}\cup\mathcal D_{\mathrm{spec}}^{\mathrm{swap}}$ (including symmetric $Y=Z=N^{6/11-\eta}$, peak $Y=N^{24/41-\eta}, Z=N^{22/41-\eta}$, and corner $Y=N^{3/5-\eta}, Z=N^{1/2+\eta}$), together with an RH power-saving refinement.
2. **Quantitative Reflected Binary Chowla, Prime–Möbius Correlations, and Rough Parity** ([PDF](paper/QuantitativeReflectedChowla_RoughPrimeParity.pdf), [TeX](paper/QuantitativeReflectedChowla_RoughPrimeParity.tex), 43 pages). Under Dirichlet GRH, gives a self-contained proof of $|C_N(w)|\ll_\varepsilon \|w\|_{\mathrm{BV}} N(\log N)^{-1+\varepsilon}$ uniformly for all integers $N\ge 3$ (eliminating external Kátai–BSZ and preprint inputs), together with uniform prime–Möbius and prime–Liouville bounds $|\sum_{p<N} f(N-p)|\ll_\varepsilon \pi(N)(\log N)^{-1/2+\varepsilon}$ ($f\in\{\mu,\lambda\}$) and stretched-exponential rough parity cancellation for $y=\exp((\log N)^{\alpha_0})$ ($0<\alpha_0<1/2$), handling primorial density inflation $D_N(y)\asymp (\log\log N)/\log y$. Unconditionally, establishes a strictly negative dyadic sum of order $-\frac32\rho_{\mathrm D}(1/\delta-1)X^2/(\log X)^2$ at every fixed power cutoff $y=N^\delta$ ($0<\delta<1$), ruling out uniform relative cancellation on even integers, and quantifies the zero-hit mass and $\theta\in[1/2,1)$ history-moment barriers.

### Route GHI Formal Verification Scope (171 Audited Public Theorems)

All six Route GHI modules are imported by [FareyGoldbach.lean](lean/FareyGoldbach.lean) alongside the original formalization and Route F modules.

| Module | Audited public theorems | Kernel-checked content |
| :--- | ---: | :--- |
| [ElementarySixThirteenths](lean/FareyGoldbach/ElementarySixThirteenths.lean) | 21 | Inverse reciprocity, double truncation, common moduli, phase reduction, elementary $6/13$ rows, fourth-moment obstruction, and exact four-segment unbalanced coverage. |
| [SpectralFiveElevenths](lean/FareyGoldbach/SpectralFiveElevenths.lean) | 23 | Same-gcd unramifiedness, completion/mask identities, oldform density inequality, spectral exponent monotonicity, $5/11$ bounds, and $-3/104$ / $+1/72$ diagnostics (+ 3 private helpers). |
| [UnconditionalAsymmetricGoldbach](lean/FareyGoldbach/UnconditionalAsymmetricGoldbach.lean) | 44 | Cutoff minimax, exact feasible triangle $\mathcal D_{\mathrm{spec}}$, branch order and $51/100$ counterexample, uniform sub-block contraction, $46/41$ vs $52/47$ comparison, and finite zero-mode convolution split/tail inequalities (+ 1 private helper). |
| [QuantitativeTarget3A](lean/FareyGoldbach/QuantitativeTarget3A.lean) | 17 | Direct determinant equation, exact gcd slice, dual residue exclusions, prime-power exponential moment, log budgets, and conditional slice assembly. |
| [ReflectedPrimeMoebius](lean/FareyGoldbach/ReflectedPrimeMoebius.lean) | 38 | Rough masks and four-term rough Vaughan identity, convolution bounds, prime-power gcd lemma, parameter budgets, discrete Abel summation, BV and prime unweighting, and conditional assembly (+ 10 private helpers). |
| [RoughPrimeParity](lean/FareyGoldbach/RoughPrimeParity.lean) | 28 | Stretched-exponential cutoffs, unit/label roughness, coprime Type I divisors, square-supported Liouville transfer, conditional rough/unrestricted assembly, finite dyadic swap, and negative normalized limit implication. |

[RouteGHIAudit.lean](lean/tests/RouteGHIAudit.lean) checks the transitive axiom dependencies of all **171** public theorems (88 for Paper 3; 83 for Paper 4) with `-DwarningAsError=true --trust=0`; every entry reports a subset of `propext`, `Classical.choice`, and `Quot.sound` (zero `sorryAx`, zero custom axioms). The manuscripts supply the analytic inputs (Weil–Estermann, Kuznetsov, Deshouillers–Iwaniec/Pascadi spectral large sieve, Kıral–Young oldforms, Kim–Sarnak, Vinogradov–Korobov, GRH $L$-function inverses, Kloosterman/history-operator estimates, and Lachand–Tenenbaum/PNT).

```powershell
cd lean
$env:LEAN_NUM_THREADS="3"
lake build FareyGoldbach
lake env lean -DwarningAsError=true --trust=0 tests/RouteGHIAudit.lean
lake env lean -DwarningAsError=true --trust=0 tests/RouteFAudit.lean
```

See [ROUTE_GHI_SUMMARY.md](notes/ROUTE_GHI_SUMMARY.md) for the summary and links to the Chinese derivation notes.

---

## Route F Preprints (`v2.0.0`)

1. **Möbius-weighted trilinear Kloosterman sums at composite moduli and Goldbach remainder rectangles** ([PDF](paper/Target3B_TrilinearKloostermanMoebius.pdf), [TeX](paper/Target3B_TrilinearKloostermanMoebius.tex)). Gives uniform unconditional trilinear estimates at composite moduli, with balanced thresholds $8/17$ by the elementary argument and $7/15$ using Pascadi's spectral estimate. The paper identifies a parameter obstruction at $7/15$, gives an unbalanced feasible region, and uses RH to obtain power savings for smooth and sharp right-end Goldbach remainder rectangles.
2. **Reflected Binary Chowla Correlations for All Integers under Dirichlet GRH** ([PDF](paper/Target3A_ReflectedChowlaAllIntegers.pdf), [TeX](paper/Target3A_ReflectedChowlaAllIntegers.tex)). For each fixed bounded-variation weight, the paper derives an $o(N)$ reflected Möbius correlation along all positive integers under Dirichlet GRH, using analytic estimates from [Lichtman, arXiv:2611.28392v1](https://arxiv.org/abs/2611.28392v1). It gives a counterexample for general bounded Borel weights and states the remaining limits for the intermediate Goldbach scales.

## Formal Verification Scope

Lean `4.36.0` and Mathlib `v4.36.0` are pinned. All six modules are imported by [FareyGoldbach.lean](lean/FareyGoldbach.lean).

| Module | Audited declarations | Kernel-checked content |
| :--- | ---: | :--- |
| [Target3AFoundation](lean/FareyGoldbach/Target3AFoundation.lean) | 10 | Signed cofactor identities, the plus-sign counterexample, prime-index lattice determinant and image, and box primitivity. |
| [Target3AAssembly](lean/FareyGoldbach/Target3AAssembly.lean) | 14 | Congruences, fibre spacing, changes of coordinates, sampling weights, parameter inequalities, and a conditional minor-arc bound. |
| [CompositeTarget3A](lean/FareyGoldbach/CompositeTarget3A.lean) | 17 | Composite-index lattice image, primitivity and collinearity, Kloosterman coprimality, gcd stripping, and the integer-power budget. |
| [Target3BMoebiusSplit](lean/FareyGoldbach/Target3BMoebiusSplit.lean) | 13 | Double Möbius truncation, finite Type I/II split and support, the $9/19$ exponent budget, and a conditional power bound. |
| [Target3BKaratsuba](lean/FareyGoldbach/Target3BKaratsuba.lean) | 4 | Unconditional Karatsuba–Bourgain–Garaev least-common-multiple divisibility, including the four- and six-reciprocal cases. |
| [Target3BThresholds](lean/FareyGoldbach/Target3BThresholds.lean) | 21 | Exact rational exponent inequalities for $8/17$ and $7/15$, spectral normalization, the $d_0$ shift, and the obstruction at $s=3j$. |

[RouteFAudit.lean](lean/tests/RouteFAudit.lean) checks the axiom dependencies of these 79 declarations. Each depends on a subset of `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx` or custom axiom. Conditional declarations take analytic hypotheses such as `AnalyticMinorArcInputs` and `AnalyticEstimates` as arguments. The two preprints supply the full analytic proofs, including the use of the Weil and Pascadi estimates, the cited analytic inputs from Lichtman, and the consequences under RH or Dirichlet GRH.

From the repository root, run the route-f checks in PowerShell.

```powershell
python notes/check_target3b_thresholds.py
cd lean
$env:LEAN_NUM_THREADS="3"
lake build FareyGoldbach
lake env lean -DwarningAsError=true tests/RouteFAudit.lean
```

The Python script checks exponent inequalities in exact rational arithmetic. The `FareyGoldbach` target completes with 9,298 jobs and inherited warnings in earlier modules, with zero warnings in the six route-f modules. The warning-as-error audit exits successfully and prints all 79 axiom reports.

The Chinese derivation notes cover the [prime case](notes/Target3A_ReflectedChowla_GRH.md), the [composite and all-integer case](notes/Target3A_CompositeReflectedChowla_GRH.md), and the [right-end thresholds](notes/Target3B_RightEndThresholds.md).

---

## Main Theorem

Assuming Dirichlet GRH for all primitive Dirichlet $L$-functions $L(s,\chi)$ (including $\zeta(s)$ at modulus $1$), there exists an absolute effective constant $C > 0$ such that for every integer $X \ge 3$, every positive integer $1 \le r \le X$ (prime or composite, odd or even), and every pair of residue classes $b_1, b_2 \bmod r$ with $\gcd(b_1, r) = \gcd(b_2, r) = 1$, the exceptional set
$$E_r(X; b_1, b_2) := \#\bigl\{1 \le n \le X : 2 \mid n,\; n \equiv b_1 + b_2 \pmod r,\; n \neq p_1 + p_2 \text{ for primes } p_i \equiv b_i \pmod r\bigr\}$$
satisfies
$$E_r(X; b_1, b_2) \le C \min\!\left\{\frac{X}{r},\; \left(\frac{\varphi(r)}{r}\right)^3 \sqrt{X r}\,\log^3(2X)\right\}.$$

In particular, this yields a power-saving exceptional-set bound uniformly for every individual modulus $r \le X^{1/3-\varepsilon}$ and recovers the $O(\sqrt{X}\log^3(2X))$ bound of Goldston at $r = 1$.

In Lean 4, the main theorems are formalized as:

```lean
theorem FareyGoldbach.smoothedTwistEstimate_of_dirichletGRH :
    DirichletGRH → SmoothedTwistEstimate

theorem FareyGoldbach.target_of_dirichletGRH :
    DirichletGRH → Target
```

Both theorems depend **only** on Lean's three standard axioms:
```text
[propext, Classical.choice, Quot.sound]
```
with **zero `sorry`**, **zero `admit`**, and **zero custom axioms** (`DirichletGRH` and `SmoothedTwistEstimate` are ordinary `Prop`-valued definitions passed explicitly as hypotheses).

---

## Repository Contents

- `paper/main.pdf` — Compiled 28-page AMS manuscript.
- `paper/main.tex`, `paper/references.bib` — Complete LaTeX source and BibTeX bibliography.
- `lean/` — Lean 4.36.0 / Mathlib project, including earlier formalizations and the route-f modules and audit listed above.
- `notes/` — Derivation notes and exact-rational checks for route-f, plus earlier exploration notes and scripts.

### Lean 4 Modules for the Original Exceptional-Set Theorem

| Stage / Module | File | Lines | Mathematical Content |
| :--- | :--- | ---: | :--- |
| Root | `lean/FareyGoldbach.lean` | — | Package root importing the original formalization and later additions |
| Shared defs | `lean/FareyGoldbach/Defs.lean` | 146 | `Progressions`, `DirichletGRH`, `SmoothedTwistEstimate`, `Target` |
| Stage 2 / A1 | `lean/FareyGoldbach/LocalLogDerivative.lean` | 1,705 | Right-half-plane growth ($\Re s \ge 1/16$), Jensen zero counts, Borel–Carathéodory local $-L'/L$, single-log $\Re s = 1/4$ bound, symmetric good heights |
| Stage 2 / A2 | `lean/FareyGoldbach/QuarticMellin.lean` | 1,525 | Quartic bump $w(x)=16x^2(1-x)^2$ tilted Mellin kernel, second-derivative Van der Corput $O(B^{-1/2})$, full-phase double IBP tail $O((1+|\gamma|)^{-2})$, Mellin inversion |
| Stage 2 / A3 | `lean/FareyGoldbach/SmoothedExplicitFormula.lean` | 1,488 | Elementary $\log/\arctan$ rectangular residue formula, contour shift $\Re s = 2 \to 1/4$, smoothed explicit formula |
| Stage 2 / A4 | `lean/FareyGoldbach/PrimitiveSmoothedTwist.lean` | 770 | Primitive single-log twist bound + unit-interval principal-term discretization (no Euler–Maclaurin) |
| Stage 2 / A5 | `lean/FareyGoldbach/SmoothedTwistOfGRH.lean` | 173 | Reduction from arbitrary $\chi \bmod d$ to primitive $\chi^*$, `smoothedTwistEstimate_of_dirichletGRH`, `target_of_dirichletGRH` |
| Stage 1 / B1 | `lean/FareyGoldbach/CharacterBound.lean` | 791 | Five-line global $H_0$-subgroup character $\ell^1$ bound $\le \sqrt{q/\gcd(r,q)}$ for arbitrary composite $(r,q)$ |
| Stage 1 / B2 | `lean/FareyGoldbach/VoronoiCells.lean` | 451 | Weighted Farey–Voronoi partition of $\mathbb{T}$ with radius sandwich $(2qQ)^{-1} \le \mathrm{rad} \le (qQ)^{-1}$ |
| Stage 1 / C | `lean/FareyGoldbach/SingularSeries.lean` | 1,166 | Unified odd/even finite Euler product ($\ge 1/2$), explicit Rankin tail, discrete quartic convolution lower bound |
| Stage 1 / B3-aux | `lean/FareyGoldbach/PrimeSums.lean` | 2,133 | Elementary $m/\varphi(m) \le 2^{16}m^{1/16}$, prime-sum $L^2$ bound, coprime squarefree inverse-totient estimate |
| Stage 1 / B3 | `lean/FareyGoldbach/ModelAndRemainder.lean` | 2,062 | Uniform $L^\infty$ remainder bound with constant-ratio cutoff $Q_0 = \lfloor Q/2^{24}\rfloor$, model $L^2$ bound, model convolution lower bound |
| Stage 1 / D–E | `lean/FareyGoldbach/DyadicAssembly.lean` | 1,173 | Three-regime dyadic Bessel assembly and global summation (`SmoothedTwistEstimate → Target`) |

*(Note: `lean/FareyGoldbachBlueprint.lean` and `lean/FareyGoldbachCompositeBlueprint.lean` are early historical blueprint drafts and are not imported by `FareyGoldbach`.)*

---

## Reproducing the Lean 4 Verification

Requires [elan](https://github.com/leanprover/elan) (which automatically installs Lean `v4.36.0` from `lean/lean-toolchain`).

```bash
cd lean
lake exe cache get        # optional: download prebuilt Mathlib oleans
lake build FareyGoldbach
```

To independently audit the axiom dependencies of the main theorems:

```bash
cd lean
lake env lean --stdin <<'EOF'
import FareyGoldbach
#print axioms FareyGoldbach.smoothedTwistEstimate_of_dirichletGRH
#print axioms FareyGoldbach.target_of_dirichletGRH
EOF
```

Expected output:
```text
'FareyGoldbach.smoothedTwistEstimate_of_dirichletGRH' depends on axioms: [propext, Classical.choice, Quot.sound]
'FareyGoldbach.target_of_dirichletGRH' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Building the Paper PDF

From `paper/`, compile with standard TeX Live (`pdflatex` + `bibtex`) or [Tectonic](https://tectonic-typesetting.github.io/):

```bash
cd paper
pdflatex main && bibtex main && pdflatex main && pdflatex main
# or simply:
tectonic main.tex
```

The Route F through Route P preprints use inline bibliographies. From `paper/`, compile them with `tectonic` or three passes of `pdflatex`:

```bash
tectonic Target3B_TrilinearKloostermanMoebius.tex
tectonic Target3A_ReflectedChowlaAllIntegers.tex
tectonic SpectralFiveElevenths_UnconditionalTruncatedGoldbach.tex
tectonic QuantitativeReflectedChowla_RoughPrimeParity.tex
tectonic SpectralFourNinths_UnconditionalTruncatedGoldbach.tex
tectonic MidscaleSharpBox_LocalizedRoughParity_GRH.tex
tectonic AsymmetricBinaryGoldbach_SmallPrime.tex
tectonic APAsymmetricBinaryGoldbach_SmallPrime.tex
tectonic SpectralNineEighths_UnconditionalTruncatedGoldbach.tex
tectonic HyperbolicDirichletRatios_GRH.tex
tectonic SinglePieceMoebiusTwistedMoment_Prime.tex
tectonic OneSidedPrimeMarking_BinaryGoldbach.tex
tectonic Spectral3422_UnconditionalTruncatedGoldbach.tex
tectonic ModP2SeesawContraction_Prime.tex
tectonic ModP2SeesawSupercontraction_Prime.tex
tectonic MajorArcStripping_Schatten4_Prime.tex
tectonic HorocycleMoebius_BalancedKernel_Prime.tex
tectonic OneSidedMoebiusMoment_VanishingHeight_Prime.tex
tectonic GoldbachTwicePrime_CoverageResidual.tex
tectonic HardCutoffTwistedMoment_1529_1528_Prime.tex
tectonic TwistedMoment_SixElevenths_Prime.tex
tectonic HorocycleSemiprime_Spectrum_Prime.tex
tectonic PrimePowerWeilCompressions_Prime.tex
tectonic GoldbachComplements_PD1_Prime.tex
tectonic QuantitativeOddChowla_Scales_Prime.tex
tectonic SubexponentialChowlaBV_Prime.tex
tectonic QuantitativeReflectedChowla_Prime.tex
tectonic OddChowlaDynamicalExtremals_Prime.tex
```

---

## Transparency & Acknowledgments

The Lean 4 formalization, modular proof-engineering iterations, and manuscript preparation were developed with the assistance of AI tools. Every mathematical claim proved in the formalization is independently machine-checked by the Lean 4 kernel (`v4.36.0` + Mathlib) with zero `sorry` placeholders and no custom axioms.

## Citation

If you use this work, please cite it using `CITATION.cff` or the following BibTeX entry:

```bibtex
@misc{Lin2026GoldbachGRH,
  author = {Lin, KenRui},
  title  = {On the Exceptional Set in the Binary Goldbach Problem in Arithmetic Progressions of Arbitrary Modulus under GRH, and Its Formalization in Lean 4},
  year   = {2026},
  note   = {Manuscript and Lean 4 formalization}
}
```

## License

- Lean 4 source code and scripts: [Apache License 2.0](LICENSE) (matching Mathlib).
- Manuscript (`paper/`): Creative Commons Attribution 4.0 International (CC BY 4.0).
