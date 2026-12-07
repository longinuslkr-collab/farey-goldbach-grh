# Paper 31 reproduction guide

## Article and toolchain

The manuscript is [`paper/OddChowlaSinglePrimePhaseTransition_Prime.tex`](../paper/OddChowlaSinglePrimePhaseTransition_Prime.tex) ([PDF](../paper/OddChowlaSinglePrimePhaseTransition_Prime.pdf)). It contains all eight numbered theorems, the complete 376-term coefficient table, and its own bibliography. Build with a current TeX Live installation (or Tectonic) providing AMS-LaTeX, Latin Modern, `mathrsfs`, `booktabs`, and `hyperref`. From the `paper/` directory run the following command three times for settled references and bookmarks.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error OddChowlaSinglePrimePhaseTransition_Prime.tex
```

The delivered 33-page PDF was compiled with pdfTeX from TeX Live 2026. The final pass exited with code 0 and contained no overfull boxes, underfull boxes, package warnings, or unresolved references. All pages were rendered for layout review.

## Analytic inputs

- Theorems 1–2 use the ordinary two-point endpoint estimate and the moving-window estimate in Theorem 1 of KenRui Lin's *Quantitative Bad-Scale Bounds and One-Sided Drift Equivalence for Odd-Order Chowla Correlations* (Paper 27). The latter invokes Theorem 1.4 of Tao–Teräväinen, JEMS 2025. The deposited `QuantitativeOddChowla_Scales_Prime.tex` has SHA-256 `0c2fa9b9ca96c4ed4c577916b026276e6f33a772c30ce06ba82a0f39e4d625a8`. [Paper 27 DOI](https://doi.org/10.5281/zenodo.24868579) · [Zenodo record 24868579](https://zenodo.org/records/24868579) · [JEMS paper](https://doi.org/10.4171/JEMS/1404)
- Paper 30 gives background on related dynamical models. Its published title is *Non-Stationary Odd-Order Chowla Dynamical Extremals: Universal Single-Prime Laws, Exact All-Depth Dyadic Theory, Divisible Exact Values, and Multi-Prime Coupling Gaps*. [Paper 30 DOI](https://doi.org/10.5281/zenodo.24868591)
- Theorem 3 uses ordinary affine two-point cancellation from Theorem 1.1 of the 24 September 2026 preprint and classical one-point cancellation in fixed arithmetic progressions. Theorem 4 uses the two-point estimate in fixed residue classes. Complete multiplicativity supplies the signed extraction identities. [Public preprint, Theorem 1.1](https://mathcommunity.github.io/oai-math-revised/papers/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/final.pdf#page=3)
- Theorems 5–8 are sign-model theorems. Their proofs use finite certificates, ordinary probability and counting. The summable-prime argument uses convergence of the reciprocal sum and elementary residue counts.

## Exact certificate replay

Use Python 3.10 or later without `-O` or `PYTHONOPTIMIZE`. NumPy is needed for exact integer enumeration, three-point path pricing, and five- and seven-point residue-cycle pricing. Standard-library checks include the local logic proof stream, positive rational atom laws, and the countermodel audits. All Python modules check that assertions are enabled before loading certificate data.

Extract `Paper31_Supplement.zip` (344.5 MB, attached as a release asset on GitHub release `v11.0.0-route-q` and deposited alongside Paper 31 on Zenodo) into a clean directory, retaining its relative paths. From the extraction root run

```sh
python verify_paper31.py
```

Run a single family with `--only effective`, `--only three`, `--only grids`, `--only dyadic`, or `--only models`. The default grid invocation checks each supplied reverse unit propagation (RUP) proof and the final rational thresholds. The `--prices-only` option rechecks pricing after the identical proof streams have already been verified. Runtime is dominated by the full RUP replay and the larger path recurrences.

| Theorem | Independent entry point or certificate |
|---|---|
| 1–2 | Run `python effective_odd_verify.py`. The optional integer triple `A u Rstar` gives the symbolic rational window bounds for the supplied majorants. |
| 3 | Run `python verify_paper31.py --only three`. The main certificate is `three/telescoping_98.json` with `three/telescoping_verify.py`. The fixed prime-5/7 ladder can also be replayed with `python three/long_verify.py three/gap_ladder.json`. |
| 4 | Run `python verify_paper31.py --only grids`. `grids/local_grid_verify.py` replays input clauses and proof streams. The direct command `python grids/grid_cycle_verify.py` checks the four constant and monotone cycle records. |
| 5 | Run `python grid_cycle_sharp_verify.py` for the finite signed phase and cycle identities. |
| 6 | Run `python ap_barrier_verify.py` and `python ap5_verify.py` for the general arithmetic-progression checks and the stride-five construction and relaxation. |
| 7 | Run `python verify_paper31.py --only dyadic`, which includes the separator in `dyadic_deep_separation.json`, the finite laws, the dyadic lower value, and the odd-prime construction checks. |
| 8 | Run `python verify_paper31.py --only models`. For the new lower value, either `python lower_dilated_verify.py` or `python lower_source/lower_chain_verify.py` runs the same complete verifier. `lower_shell_certificate.py` and `sparse_infinite_primes.py` cover finite arithmetic for the summable prime argument. |

| Release file | SHA-256 |
|---|---|
| `Paper31_Supplement.zip` | `a165c854076db9454ab93b3259171042946dcd4bc49a0f69a607524d85dccde2` |
| `Paper31Kernel.lean` | `78528178455320ed070d42d09d165e68d1267694fdbec9392ae0b60010e9a065` |

The release audit ran all 27 Python modules with `-O` and with `PYTHONOPTIMIZE=1`. All 54 invocations exited with code 1 and the assertion-guard diagnostic. In an isolated copy, changing the stride-five certificate width from 18 to 19 caused exit 1 in ordinary mode, under `-O`, and under `PYTHONOPTIMIZE=1`. The original certificate passed in ordinary mode.

The comparison with the dyadic lower value establishes a strict decrease of the prefix extremal when the extraction constraints at \(3\) and \(5\) are both added to those at \(2\). It therefore also applies when the constraint at \(7\) is included. The fixed-potential ablations separately certify strict numerical improvements of the indicated certificates.

## Lean 4.36.0 kernel replay

In this repository, the Lean kernel is integrated into [`lean/FareyGoldbach/OddChowlaSinglePrimePhaseTransition.lean`](../lean/FareyGoldbach/OddChowlaSinglePrimePhaseTransition.lean) and locked by [`lean/tests/RouteQ31Audit.lean`](../lean/tests/RouteQ31Audit.lean). Run from `lean/`:

```sh
lake --log-level=error build +FareyGoldbach:olean
lake --log-level=error env lean -DwarningAsError=true --trust=0 tests/RouteQ31Audit.lean
lake --log-level=error env leanchecker FareyGoldbach.OddChowlaSinglePrimePhaseTransition
```

The delivered source imports only `Init`. The Lean 4.36.0 run (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) exited with code **0**, with **0 warnings** and **43** declaration-level reports. The original ten statements are preserved. The additional proofs include the universal rational drift and telescoping inequalities, the exact gap from the finite budget, four finite endpoint polynomial products over the binary field, the main fraction comparisons, and finite Bellman path and cycle soundness.

**31** declarations have an empty axiom dependency list. The **12** declarations using native `Rat` report exactly `[propext, Classical.choice, Quot.sound]`, inherited from the `Init` rational operations and ordered arithmetic. The source introduces no new axioms or admitted proofs and uses interpreter-independent kernel reduction for closed arithmetic checks. Public common-denominator, subtraction-free telescoping, and natural-number Bellman companions have empty dependency lists. The Lean file checks the stated finite lemmas. The manuscript supplies the analytic and probabilistic arguments, and Python replays the full certificate payloads. [Lean proof-validation reference](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)

### Complete declaration-level report


```text
'Paper31.adjacentEnds' does not depend on any axioms
'Paper31.evenCalibration' does not depend on any axioms
'Paper31.consecutivePairs' does not depend on any axioms
'Paper31.dyadicCoarse' does not depend on any axioms
'Paper31.dyadicOddEnds' does not depend on any axioms
'Paper31.modelFiveGain' does not depend on any axioms
'Paper31.trueFiveCutoff' does not depend on any axioms
'Paper31.varianceExponent' does not depend on any axioms
'Paper31.driftLayerBudget' does not depend on any axioms
'Paper31.driftGapReduction' does not depend on any axioms
'Paper31.driftWeighted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper31.driftUpper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper31.driftTelescope' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper31.driftTelescopeBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper31.separationDensityReduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper31.driftBudgetPositive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper31.driftBudgetImplication' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper31.dyadicGapPositive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper31.dyadicGapFromBudget' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper31.dyadicUpperFromBudget' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper31.cancelNatAddRight' does not depend on any axioms
'Paper31.natAddMul' does not depend on any axioms
'Paper31.natMulAssoc' does not depend on any axioms
'Paper31.natAddFour' does not depend on any axioms
'Paper31.driftGather' does not depend on any axioms
'Paper31.driftWeightedNumerators' does not depend on any axioms
'Paper31.telescopeWithoutSubtraction' does not depend on any axioms
'Paper31.endpoint013' does not depend on any axioms
'Paper31.endpoint023' does not depend on any axioms
'Paper31.endpoint014' does not depend on any axioms
'Paper31.endpoint01248' does not depend on any axioms
'Paper31.threePointCutoff' does not depend on any axioms
'Paper31.fivePointCutoff' does not depend on any axioms
'Paper31.sevenPointCutoff' does not depend on any axioms
'Paper31.threeBelowDyadicModel' does not depend on any axioms
'Paper31.primeSevenAblation' does not depend on any axioms
'Paper31.sharedEndpointAblation' does not depend on any axioms
'Paper31.twoPrimeCutoff' does not depend on any axioms
'Paper31.strideFiveGainExact' does not depend on any axioms
'Paper31.bellmanPathSound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper31.bellmanCycleSound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper31.bellmanNatPathSound' does not depend on any axioms
'Paper31.bellmanNatCycleSound' does not depend on any axioms
```
