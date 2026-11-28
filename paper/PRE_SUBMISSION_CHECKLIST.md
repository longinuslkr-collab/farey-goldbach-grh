# Pre-Submission Checklist for Route-F Manuscripts

This checklist covers both `amsart` LaTeX drafts archived under `paper/`:
- `paper/Target3B_TrilinearKloostermanMoebius.tex` (Paper 1: elementary `8/17` and spectral `7/15` bounds for Möbius-weighted trilinear Kloosterman sums)
- `paper/Target3A_ReflectedChowlaAllIntegers.tex` (Paper 2: reflected binary Chowla correlations for all integers under Dirichlet GRH)

## Paper 1 (`Target3B_TrilinearKloostermanMoebius.tex`)
1. Replace `[Author Name]` and add affiliation, email/ORCID, and acknowledgments.
2. **Shparlinski (*Arch. Math.* 117, 2021, pp. 261–266)**: obtain the full text and compare the exact trilinear parameter region, coefficient conditions, and numerator scale against `8/17` and `7/15` (currently kept strictly qualitative per publisher abstract).
3. **Pascadi (*Forum Math. Pi* 14, 2026, e8 / `arXiv:2404.04239v3`)**: double-check final symbol correspondence for Corollary 5.5, Eq. (5.20), cusp normalization, and $X_2(0) = \max(K, D)$.
4. **Recent preprints**: confirm final version numbers for Pascadi (`arXiv:2611.34917v1`) and Dong–Robles–Zeindler (`arXiv:2601.00292v3`), preserving the distinction between $J$ and the actual numerator $Nh \asymp X^2$.
5. **Classical citations**: verify exact references to Bettin–Chandee (*Adv. Math.* 2018, Thm. 1), Bourgain–Garaev (*Izv. Math.* & *Acta Arith.* 2014), and Fouvry–Kowalski–Michel (*Duke Math. J.* 2014).
6. Compile with arXiv's TeX Live submission compiler and inspect final PDF line breaks.

## Paper 2 (`Target3A_ReflectedChowlaAllIntegers.tex`)
1. Replace `[Author Name]` and add affiliation, email/ORCID, and acknowledgments.
2. Keep cited preprint versions pinned (`arXiv:2611.28392v1` for Lichtman, `arXiv:2610.20242v1` for Lü–Wang–Wu, `arXiv:2204.01980v2` for Johnston–Yang) and verify theorem/proposition numbering upon submission.
3. Confirm the classical full-modulus Weil bound citation is Blomer–Man (*Math. Ann.* 390, 2024), Eq. (1.2) (fixed in both `notes/` and `paper/`).
4. Archive the persistent repository link and `route-f` commit hash for `Target3AFoundation.lean`, `Target3AAssembly.lean`, `CompositeTarget3A.lean`, and `tests/RouteFAudit.lean` (Lean 4.36.0 / Mathlib v4.36.0), preserving transparent disclosure of the conditional `AnalyticMinorArcInputs` interface.
5. Proofread the final PDF against source (especially the minus-shift sign, two unit masks, physical roots vs. intermediate lattice points, and lifted-modulus exception count) and verify compilation with arXiv's TeX compiler.
