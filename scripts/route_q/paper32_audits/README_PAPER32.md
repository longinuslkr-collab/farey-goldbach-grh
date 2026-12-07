# Paper 32

**Uniform Reflected Prime-Cycle Packings, Polylogarithmic Residue-Class
Poisson–Dirichlet Laws, and Closure of the Bounded Pretentious Branch**

KenRui Lin · Guangzhou, China · longinuslkr@gmail.com  
[Program repository, branch `route-q`](https://github.com/longinuslkr-collab/farey-goldbach-grh/tree/route-q) ·
[Zenodo concept DOI 10.5281/zenodo.24630114](https://doi.org/10.5281/zenodo.24630114)

## Manuscript

The self-contained journal source is
[`paper/ReflectedSquarePackingAndPretentiousClosure_Prime.tex`](../../../paper/ReflectedSquarePackingAndPretentiousClosure_Prime.tex)
([PDF](../../../paper/ReflectedSquarePackingAndPretentiousClosure_Prime.pdf)).
Build from `paper/` with either standard TeX engine. Run the pdfLaTeX command twice to
resolve the bibliography and cross-references.

```sh
pdflatex -interaction=nonstopmode -halt-on-error ReflectedSquarePackingAndPretentiousClosure_Prime.tex
tectonic ReflectedSquarePackingAndPretentiousClosure_Prime.tex
```

The introduction states the analytic dependencies by theorem. The
residue-class Poisson–Dirichlet law, sign result, and rank exponent
retain the hypotheses of [Paper 26](https://doi.org/10.5281/zenodo.24868569).
The fixed-core theorem covers the square-root smoothness threshold
and the untruncated factor graph. The strict five-cycle Type II
estimate remains open. Section 4 records the odd-center Lemoine
interface as a remark.

## Lean kernel

In this repository, the Lean kernel is integrated into [`lean/FareyGoldbach/ReflectedSquarePackingAndPretentiousClosure.lean`](../../../lean/FareyGoldbach/ReflectedSquarePackingAndPretentiousClosure.lean) and locked by [`lean/tests/RouteQ32Audit.lean`](../../../lean/tests/RouteQ32Audit.lean). Run from `lean/`:

```sh
lake --log-level=error build +FareyGoldbach:olean
lake --log-level=error env lean -DwarningAsError=true --trust=0 tests/RouteQ32Audit.lean
lake --log-level=error env leanchecker FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure
```

The exact command exited **0** in Lean **4.36.0**, with **zero warnings**.
The file imports only `Init`. All **36 theorems** (31 public and 5 private)
have a `#print axioms` check. Dependency lists below are the compiler's
lists, with namespace prefixes elided.

| Dependencies | Theorems |
| --- | --- |
| None (3) | `labels_784_square`, `observe_xor`, `phase_cancel` |
| `propext` (7) | `seven_exponents`, `cycle_signatures`, `shift_multiple`, `observable_quotient`, `invisible_row`, `shared_residue_phase`, `valuation_cap` |
| `propext`, `Quot.sound` (4) | `small_local_avoidance`, `primeLabel_spec`, `no_product_triangle`, `evenBit_spec` |
| `propext`, `Classical.choice`, `Quot.sound` (22) | `edge_factorization`, `large_local_avoidance`, `no_same_label_triangle_784`, `no_same_label_triangle_784_any_order`, `physical_edge_factorization`, `partialBinomial_order`, `parity_truncation_error`, `total_nonneg`, `cross_term`, `weighted_cauchy_schwarz`, `mark_square`, `graph_selection_cauchy`, `positive_mark_exists`, `parity_as_mark`, `truncated_mark_two_sided`, `weighted_truncated_mark`, `weighted_positive_proportion`, `signless_identity`, `cut_single_edge`, `cut_energy_formula`, `normalized_cut_bound`, `supported_bipartite_bound` |

These are finite algebraic kernels. The spectral bound takes the
variational inequality as a premise and verifies the rational
Rayleigh quotient calculation. The paper supplies the analytic
arguments and spectral min–max step.

## Python audits

From `paper32_audits/`, run the commands below. The three archived JSON
inputs contain finite witnesses. The `--check` and `--check-lp` modes use
only Python's standard library. Spectral and delay-equation checks
require NumPy and SciPy.

The archive checks run with `-O` to exercise the same validation used
in optimized Python. Both integer tables require the five centers
1024, 2026, 3000, 5000, and 10000, each appearing once, and positive
packing counts that match the certified cycles. The full-graph
check also matches the integer counts printed in the manuscript.
The full-graph LP table requires exactly 1024, 2026, and 3000 and
checks the recorded optima against the manuscript. Invalid, empty,
incomplete, or duplicate records fail with a nonzero exit code.

| Check | Command |
| --- | --- |
| Seven exponents, local admissibility, and square classes | `python -B -O seven_template.py` |
| Integer packings in the full odd graph | `python -B -O full_colored_packing.py --check full_colored_packing.json` |
| Exact full-graph fractional certificates | `python -B -O full_colored_packing.py --check-lp full_packing_lp.json` |
| Capacity certificates with bounded vertices | `python -B -O colored_packing.py --check colored_packing.json` |
| The three-label obstruction at 784 | `python -B square_cycle_witnesses.py --counterexample` |
| Square-center triangles, pentagons, and quadrilaterals | `python -B square_cycle_witnesses.py` |
| Algebraic norm triples paired with colored quadrilaterals | `python -B square_norm_witness.py` |
| Smooth-column counts and exact rank over the two-element field | `python -B rank_audit.py` |
| Finite smoothness thresholds | `python -B smooth_thresholds.py` |
| Normalized core spectra and bottom eigenvector mass | `python -B square_core_spectra.py --output core_spectra.json` |
| Arithmetic cut and spectral projections at 81 roots | `python -B factor_cut_audit.py --output factor_cut.json` |
| Poisson–Dirichlet band parity numerics | `python -B pd_band_parity.py` |

The integer and exact rational packing checks verify the reported
certificates. The spectral scripts report numerical residuals.

