# Paper 33 reproduction

Keep these files together.

| File | Purpose |
| --- | --- |
| [`paper/QuadraticCommonRootP3_Prime.tex`](../../../paper/QuadraticCommonRootP3_Prime.tex) | The theorem and its analytic proof ([PDF](../../../paper/QuadraticCommonRootP3_Prime.pdf)) |
| `paper33_exact_grid.js` | Integer upper sums for the four-factor incidences |
| `paper33_certificate.py` | Downstream rational interval comparisons |
| [`lean/FareyGoldbach/QuadraticCommonRootP3.lean`](../../../lean/FareyGoldbach/QuadraticCommonRootP3.lean) | Finite combinatorial, algebraic, and rational certificate proofs (audit [`lean/tests/RouteQ33Audit.lean`](../../../lean/tests/RouteQ33Audit.lean)) |

## Proof responsibilities

- The external inputs are Merikoski's bound `0.715545` for the positive terms in the sieve decomposition, the Grimmelt--Merikoski Type I and Type II estimates, and Iwaniec's linear sieve with a bilinear remainder. The paper specifies how each is used.
- `paper33_exact_grid.js` enumerates 3,767 pair boxes and 113,906,883 triple boxes at mesh `Q=4000`. It computes their upper sums with integer arithmetic.
- `paper33_certificate.py` runs the grid and verifies the downstream rational enclosures and inequalities, including the final matching coefficient.
- `Paper33Kernel.lean` uses only `Init`. It proves the finite combinatorics, algebraic inequalities, and rational certificate using the grid totals as explicit inputs.
- The paper supplies the analytic bridge from the external estimates and the grid upper sums to the rational certificate and the pairing theorem.

## Reproduce the checks

Python 3 and Node.js with BigInt support suffice for the numerical certificate. It uses the Python standard library and requires no packages, data files, or network access.

```sh
python -B paper33_certificate.py
python -O -B paper33_certificate.py
```

Both commands verify the full mesh and print `Exact comparison: matching lower > 1.75e-6.` on success. The displayed lower bound `0.0000017573531075` is rounded down. The signed decimal checks and the rational comparisons also run in optimized mode.

Use Lean 4.36.0 from `lean/` to check the formal kernel and locked audit:

```sh
lake --log-level=error build +FareyGoldbach:olean
lake --log-level=error env lean -DwarningAsError=true --trust=0 tests/RouteQ33Audit.lean
lake --log-level=error env leanchecker FareyGoldbach.QuadraticCommonRootP3
```

## Build the manuscript

To build the paper from `paper/` with a TeX installation that includes AMS-LaTeX and Latin Modern, run the following command twice (or use `tectonic`).

```sh
pdflatex -halt-on-error QuadraticCommonRootP3_Prime.tex
```
