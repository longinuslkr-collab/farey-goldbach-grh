module

public import Mathlib

@[expose] public section

/-!
# Paper 16 finite certificate

This module formalizes the finite contracts behind the major-arc-stripped
Schatten-four argument. Poisson and spectral data, character bounds and the
two open fixed-twist estimates are inputs to the corresponding theorems.
-/

open scoped BigOperators Matrix ComplexConjugate

noncomputable section

namespace FareyGoldbach.MajorArcSchatten4

section MatrixCertificate

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The fourth Schatten moment, written as the squared Frobenius norm of the Gram matrix. -/
def fourthMoment (M : Matrix A B ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq ((Mᴴ * M) i j)

/-- The adjoint bilinear pairing. For the transpose pairing take the conjugate of the row input. -/
def bilinearValue (M : Matrix A B ℂ) (x : A → ℂ) (y : B → ℂ) : ℂ :=
  star x ⬝ᵥ (M *ᵥ y)

private theorem complex_sum_cauchy_sq {ι : Type*} [Fintype ι] (f g : ι → ℂ) :
    ‖∑ i, f i * g i‖ ^ 2 ≤ (∑ i, ‖f i‖ ^ 2) * ∑ i, ‖g i‖ ^ 2 := by
  calc
    _ ≤ (∑ i, ‖f i * g i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ i, ‖f i‖ * ‖g i‖) ^ 2 := by simp only [norm_mul]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

theorem fourth_moment_nonneg (M : Matrix A B ℂ) : 0 ≤ fourthMoment M := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem gram_fourth_eq [DecidableEq B] (M : Matrix A B ℂ) :
    Matrix.trace ((Mᴴ * M) ^ 2) = (fourthMoment M : ℂ) := by
  rw [pow_two, Matrix.trace, fourthMoment, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h := (Matrix.isHermitian_conjTranspose_mul_self M).apply j i
  rw [← h]
  exact Complex.mul_conj _

private theorem gram_self_pair (M : Matrix A B ℂ) (y : B → ℂ) :
    (star y ⬝ᵥ ((Mᴴ * M) *ᵥ y)) = (↑(∑ i, ‖(M *ᵥ y) i‖ ^ 2) : ℂ) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [dotProduct, Pi.star_apply, ← Complex.normSq_eq_norm_sq, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  exact Complex.mul_conj _

theorem bilinear_fourth_le (M : Matrix A B ℂ) (x : A → ℂ) (y : B → ℂ) :
    ‖bilinearValue M x y‖ ^ 4 ≤
      (∑ a, Complex.normSq (x a)) ^ 2 * (∑ b, Complex.normSq (y b)) ^ 2 * fourthMoment M := by
  classical
  have hfirst : ‖bilinearValue M x y‖ ^ 2 ≤ (∑ i, ‖x i‖ ^ 2) * ∑ i, ‖(M *ᵥ y) i‖ ^ 2 := by
    simpa [bilinearValue, dotProduct, Pi.star_apply] using complex_sum_cauchy_sq (star x) (M *ᵥ y)
  let Q := Mᴴ * M
  have hPair : (star y ⬝ᵥ (Q *ᵥ y)) =
      ∑ ij : B × B, (star (y ij.1) * y ij.2) * Q ij.1 ij.2 := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsecond :
      (∑ i, ‖(M *ᵥ y) i‖ ^ 2) ^ 2 ≤ (∑ j, ‖y j‖ ^ 2) ^ 2 * fourthMoment M := by
    have h := complex_sum_cauchy_sq (fun ij : B × B => star (y ij.1) * y ij.2)
      (fun ij => Q ij.1 ij.2)
    rw [← hPair, gram_self_pair M] at h
    have hn : 0 ≤ ∑ i, ‖(M *ᵥ y) i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Complex.norm_real, Real.norm_of_nonneg hn] at h
    have hp : (∑ ij : B × B, ‖star (y ij.1) * y ij.2‖ ^ 2) = (∑ i, ‖y i‖ ^ 2) ^ 2 := by
      simp only [Fintype.sum_prod_type, norm_mul, norm_star, mul_pow, ← Finset.mul_sum]
      rw [← Finset.sum_mul, pow_two]
    rw [hp, Fintype.sum_prod_type] at h
    simpa [fourthMoment, Q, Complex.normSq_eq_norm_sq] using h
  simp only [Complex.normSq_eq_norm_sq]
  calc
    ‖bilinearValue M x y‖ ^ 4 = (‖bilinearValue M x y‖ ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i, ‖x i‖ ^ 2) * ∑ i, ‖(M *ᵥ y) i‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hfirst 2
    _ = (∑ i, ‖x i‖ ^ 2) ^ 2 * (∑ i, ‖(M *ᵥ y) i‖ ^ 2) ^ 2 := by ring
    _ ≤ (∑ i, ‖x i‖ ^ 2) ^ 2 * ((∑ j, ‖y j‖ ^ 2) ^ 2 * fourthMoment M) :=
      mul_le_mul_of_nonneg_left hsecond (sq_nonneg _)
    _ = _ := by ring

theorem entry_fourth_le (M : Matrix A B ℂ) (a : A) (b : B) :
    ‖M a b‖ ^ 4 ≤ fourthMoment M := by
  classical
  have h := bilinear_fourth_le M (fun i => if i = a then 1 else 0)
    (fun j => if j = b then 1 else 0)
  simpa [bilinearValue, dotProduct, Matrix.mulVec, Pi.star_apply, apply_ite, mul_ite, ite_mul] using h

/-- The right Gram moment of an adjoint equals the original Gram moment by cyclicity. -/
theorem fourth_moment_adjoint (M : Matrix A B ℂ) : fourthMoment Mᴴ = fourthMoment M := by
  classical
  have hc : Matrix.trace ((M * Mᴴ) ^ 2) = Matrix.trace ((Mᴴ * M) ^ 2) := by
    rw [pow_two, pow_two]
    have hh := Matrix.trace_mul_comm M ((Mᴴ * M) * Mᴴ)
    simpa only [Matrix.mul_assoc] using hh
  have hl := gram_fourth_eq Mᴴ
  rw [Matrix.conjTranspose_conjTranspose, hc, gram_fourth_eq M] at hl
  exact Complex.ofReal_injective hl.symm

/-- Multiply columns by scalar factors. -/
def columnMask (M : Matrix A B ℂ) (s : B → ℂ) : Matrix A B ℂ :=
  Matrix.of fun i j => M i j * s j

/-- Multiply rows by scalar factors. -/
def rowMask (r : A → ℂ) (M : Matrix A B ℂ) : Matrix A B ℂ :=
  Matrix.of fun i j => r i * M i j

theorem column_mask_moment_le (M : Matrix A B ℂ) (s : B → ℂ) (hs : ∀ j, ‖s j‖ ≤ 1) :
    fourthMoment (columnMask M s) ≤ fourthMoment M := by
  have hGram (i j : B) : ((columnMask M s)ᴴ * columnMask M s) i j =
      star (s i) * ((Mᴴ * M) i j) * s j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, columnMask, Matrix.of_apply,
      star_mul, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  simp only [hGram, Complex.normSq_eq_norm_sq, norm_mul, norm_star]
  apply pow_le_pow_left₀ (by positivity)
  calc
    (‖s i‖ * ‖(Mᴴ * M) i j‖) * ‖s j‖ ≤ (1 * ‖(Mᴴ * M) i j‖) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hs i) (norm_nonneg _)) (hs j) (norm_nonneg _) (by positivity)
    _ = _ := by simp

theorem row_mask_moment_le (M : Matrix A B ℂ) (r : A → ℂ) (hr : ∀ i, ‖r i‖ ≤ 1) :
    fourthMoment (rowMask r M) ≤ fourthMoment M := by
  rw [← fourth_moment_adjoint (rowMask r M), ← fourth_moment_adjoint M]
  have he : (rowMask r M)ᴴ = columnMask Mᴴ (star r) := by
    ext i j
    simp [rowMask, columnMask, star_mul]
  rw [he]
  exact column_mask_moment_le _ _ (by simpa using hr)

theorem trace_compression_monotone [DecidableEq B] (M : Matrix A B ℂ) (r : A → ℂ) (s : B → ℂ)
    (hr : ∀ i, ‖r i‖ ≤ 1) (hs : ∀ j, ‖s j‖ ≤ 1) :
    (Matrix.trace (((columnMask (rowMask r M) s)ᴴ * columnMask (rowMask r M) s) ^ 2)).re ≤
      (Matrix.trace ((Mᴴ * M) ^ 2)).re := by
  rw [gram_fourth_eq, gram_fourth_eq]
  simpa using (column_mask_moment_le (rowMask r M) s hs).trans (row_mask_moment_le M r hr)

/-- Weight a matrix by square roots of its real row and column weights. -/
def weightedWindow (M : Matrix A B ℂ) (w : A → ℝ) (v : B → ℝ) : Matrix A B ℂ :=
  columnMask (rowMask (fun i => Real.sqrt (w i)) M) (fun j => Real.sqrt (v j))

/-- The actual smooth-window matrix moment equals the weighted energy of the row-sampled Gram. -/
theorem weighted_window_gram_energy (M : Matrix A B ℂ) (w : A → ℝ) (v : B → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hv : ∀ b, 0 ≤ v b) :
    fourthMoment (weightedWindow M w v) =
      ∑ i, ∑ j, (v i * v j) *
        Complex.normSq (∑ a, (w a : ℂ) * M a i * star (M a j)) := by
  let X := weightedWindow M w v
  have hGram (i j : B) : (Xᴴ * X) j i =
      ((Real.sqrt (v i) : ℂ) * (Real.sqrt (v j) : ℂ)) *
        ∑ a, (w a : ℂ) * M a i * star (M a j) := by
    simp only [X, weightedWindow, columnMask, rowMask, Matrix.mul_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, star_mul, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have hs : ((Real.sqrt (w a) : ℂ) * (Real.sqrt (w a) : ℂ)) = (w a : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw a)]
    calc
      _ = ((Real.sqrt (w a) : ℂ) * (Real.sqrt (w a) : ℂ)) *
          ((Real.sqrt (v i) : ℂ) * (Real.sqrt (v j) : ℂ) * M a i * (starRingEnd ℂ) (M a j)) := by
        ring
      _ = _ := by rw [hs]; ring
  change (∑ i, ∑ j, Complex.normSq ((Xᴴ * X) i j)) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hGram, map_mul, map_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
    Real.mul_self_sqrt (hv i), Real.mul_self_sqrt (hv j)]

def hardWindow (M : Matrix A B ℂ) (R : Finset A) (S : Finset B) : Matrix A B ℂ := by
  classical
  exact Matrix.of fun i j => if i ∈ R ∧ j ∈ S then M i j else 0

omit [Fintype A] [Fintype B] in
/-- Restriction is implemented by diagonal contractions on the smooth window. -/
theorem hard_window_contractions (M : Matrix A B ℂ) (w : A → ℝ) (v : B → ℝ)
    (R : Finset A) (S : Finset B) (hw : ∀ i ∈ R, 1 ≤ w i) (hv : ∀ j ∈ S, 1 ≤ v j) :
    ∃ r : A → ℂ, ∃ s : B → ℂ, (∀ i, ‖r i‖ ≤ 1) ∧ (∀ j, ‖s j‖ ≤ 1) ∧
      columnMask (rowMask r (weightedWindow M w v)) s = hardWindow M R S := by
  classical
  let r : A → ℂ := fun i => if i ∈ R then ↑(Real.sqrt (w i))⁻¹ else 0
  let s : B → ℂ := fun j => if j ∈ S then ↑(Real.sqrt (v j))⁻¹ else 0
  refine ⟨r, s, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ R
    · have hsq : 1 ≤ Real.sqrt (w i) := by simpa using Real.sqrt_le_sqrt (hw i hi)
      simp [r, hi, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        inv_le_one_of_one_le₀ hsq]
    · simp [r, hi]
  · intro j
    by_cases hj : j ∈ S
    · have hsq : 1 ≤ Real.sqrt (v j) := by simpa using Real.sqrt_le_sqrt (hv j hj)
      simp [s, hj, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        inv_le_one_of_one_le₀ hsq]
    · simp [s, hj]
  · ext i j
    by_cases hi : i ∈ R <;> by_cases hj : j ∈ S
    · have hwi : (↑(Real.sqrt (w i)) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one (hw i hi))).ne'
      have hvj : (↑(Real.sqrt (v j)) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one (hv j hj))).ne'
      simp [r, s, hi, hj, weightedWindow, rowMask, columnMask, hardWindow]
      field_simp
    · simp [r, s, hi, hj, weightedWindow, rowMask, columnMask, hardWindow]
    · simp [r, s, hi, hj, weightedWindow, rowMask, columnMask, hardWindow]
    · simp [r, s, hi, hj, weightedWindow, rowMask, columnMask, hardWindow]

/-- Row and column window restriction cannot increase the fourth Gram trace. -/
theorem hard_window_fourth_le (M : Matrix A B ℂ) (w : A → ℝ) (v : B → ℝ)
    (R : Finset A) (S : Finset B) (hw : ∀ i ∈ R, 1 ≤ w i) (hv : ∀ j ∈ S, 1 ≤ v j) :
    fourthMoment (hardWindow M R S) ≤ fourthMoment (weightedWindow M w v) := by
  obtain ⟨r, s, hr, hs, h⟩ := hard_window_contractions M w v R S hw hv
  rw [← h]
  exact (column_mask_moment_le (rowMask r (weightedWindow M w v)) s hs).trans
    (row_mask_moment_le (weightedWindow M w v) r hr)

/-- The matrix with the selected row and column types. -/
def subwindow (M : Matrix A B ℂ) (R : Finset A) (S : Finset B) : Matrix R S ℂ :=
  M.submatrix Subtype.val Subtype.val

theorem subwindow_fourth_le (M : Matrix A B ℂ) (w : A → ℝ) (v : B → ℝ)
    (R : Finset A) (S : Finset B) (hw : ∀ i ∈ R, 1 ≤ w i) (hv : ∀ j ∈ S, 1 ≤ v j) :
    fourthMoment (subwindow M R S) ≤ fourthMoment (weightedWindow M w v) := by
  classical
  apply le_trans _ (hard_window_fourth_le M w v R S hw hv)
  have hentry (i j : S) : ((subwindow M R S)ᴴ * subwindow M R S) i j =
      ((hardWindow M R S)ᴴ * hardWindow M R S) i.1 j.1 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, subwindow, Matrix.submatrix_apply]
    rw [Finset.sum_coe_sort (f := fun a => star (M a i.1) * M a j.1)]
    have hR : (Finset.univ.filter fun a => a ∈ R) = R := by ext; simp
    calc
      (∑ a ∈ R, star (M a i.1) * M a j.1) =
          ∑ a, if a ∈ R then star (M a i.1) * M a j.1 else 0 := by
        rw [← Finset.sum_filter, hR]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : a ∈ R <;> simp [hardWindow, i.property, j.property, ha]
  let f : B → B → ℝ := fun i j => Complex.normSq (((hardWindow M R S)ᴴ * hardWindow M R S) i j)
  have hInner (i : S) : (∑ j : S, f i j) = ∑ j ∈ S, f i j :=
    Finset.sum_coe_sort (f := f i) (s := S)
  calc
    fourthMoment (subwindow M R S) = ∑ i : S, ∑ j : S, f i j := by
      simp only [fourthMoment, f, hentry]
    _ = ∑ i ∈ S, ∑ j ∈ S, f i j := by
      simp only [hInner]
      exact Finset.sum_coe_sort (f := fun i => ∑ j ∈ S, f i j) (s := S)
    _ ≤ ∑ i ∈ S, ∑ j, f i j := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        Complex.normSq_nonneg _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private theorem bounded_vector_energy {I : Type*} [Fintype I] (x : I → ℂ)
    (hx : ∀ i, ‖x i‖ ≤ 1) : (∑ i, Complex.normSq (x i)) ≤ (Fintype.card I : ℝ) := by
  calc
    _ ≤ ∑ _ : I, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
      (Complex.normSq_eq_norm_sq _).trans_le (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hx i) 2)
    _ = _ := by simp

private theorem bilinear_add (M N : Matrix A B ℂ) (x : A → ℂ) (y : B → ℂ) :
    bilinearValue (M + N) x y = bilinearValue M x y + bilinearValue N x y := by
  simp only [bilinearValue, Matrix.add_mulVec, dotProduct_add]

private theorem bilinear_major_sum (M : Matrix A B ℂ) (x : A → ℂ) (y : B → ℂ)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ j, ‖y j‖ ≤ 1) :
    ‖bilinearValue M x y‖ ≤ ∑ i, ∑ j, ‖M i j‖ := by
  simp only [bilinearValue, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  simp only [norm_mul, norm_star]
  calc
    _ ≤ (1 * (‖M i j‖ * 1)) :=
      mul_le_mul (hx i) (mul_le_mul_of_nonneg_left (hy j) (norm_nonneg _)) (by positivity) zero_le_one
    _ = _ := by simp

private theorem rpow_natural_power (x : ℝ) (hx : 0 ≤ x) (a : ℝ) (n : ℕ) :
    (x ^ a) ^ n = x ^ (a * n) := by
  rw [← Real.rpow_natCast (x ^ a) n, ← Real.rpow_mul hx]

private theorem bound_residual_bilinear (J : Matrix A B ℂ) (x : A → ℂ) (y : B → ℂ)
    {q H CA CB CT Δ epsT : ℝ}
    (hq : 0 < q) (_hH : 0 ≤ H) (hsq : H ^ 2 = q)
    (hCA : 0 ≤ CA) (hCB : 0 ≤ CB) (hCT : 0 ≤ CT)
    (hrow : (Fintype.card A : ℝ) ≤ CA * H) (hcol : (Fintype.card B : ℝ) ≤ CB * H)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ j, ‖y j‖ ≤ 1)
    (htrace : fourthMoment J ≤ CT * q ^ (4 - Δ + epsT)) :
    ‖bilinearValue J x y‖ ≤
      (CA * CB) ^ (1 / 2 : ℝ) * CT ^ (1 / 4 : ℝ) * q ^ (3 / 2 - Δ / 4 + epsT / 4) := by
  have hnx : 0 ≤ ∑ i, Complex.normSq (x i) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hny : 0 ≤ ∑ j, Complex.normSq (y j) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hX := pow_le_pow_left₀ hnx ((bounded_vector_energy x hx).trans hrow) 2
  have hY := pow_le_pow_left₀ hny ((bounded_vector_energy y hy).trans hcol) 2
  have hProd : ‖bilinearValue J x y‖ ^ 4 ≤
      (CA * H) ^ 2 * (CB * H) ^ 2 * (CT * q ^ (4 - Δ + epsT)) := by
    apply (bilinear_fourth_le J x y).trans
    exact mul_le_mul (mul_le_mul hX hY (by positivity) (by positivity)) htrace
      (fourth_moment_nonneg J) (by positivity)
  have hPower :
      ((CA * CB) ^ (1 / 2 : ℝ) * CT ^ (1 / 4 : ℝ) * q ^ (3 / 2 - Δ / 4 + epsT / 4)) ^ 4 =
      (CA * H) ^ 2 * (CB * H) ^ 2 * (CT * q ^ (4 - Δ + epsT)) := by
    rw [mul_pow, mul_pow, rpow_natural_power _ (mul_nonneg hCA hCB),
      rpow_natural_power _ hCT, rpow_natural_power _ hq.le]
    norm_num
    rw [show (3 / 2 - Δ / 4 + epsT / 4) * 4 = 2 + (4 - Δ + epsT) by ring,
      Real.rpow_add hq]
    norm_num
    rw [← hsq]
    ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (4 : ℕ) ≠ 0)).mp
    (hPower.symm ▸ hProd)

/-- Separated hard-window coefficients, with separate major and trace losses explicitly absorbed. -/
theorem major_minor_bilinear_le (Kmaj J : Matrix A B ℂ) (x : A → ℂ) (y : B → ℂ)
    {q H CA CB CM CT eta Δ epsM epsT eps : ℝ}
    (hq : 1 < q) (hH : 0 ≤ H) (hsq : H ^ 2 = q)
    (hCA : 0 ≤ CA) (hCB : 0 ≤ CB) (hCM : 0 ≤ CM) (hCT : 0 ≤ CT)
    (hrow : (Fintype.card A : ℝ) ≤ CA * H) (hcol : (Fintype.card B : ℝ) ≤ CB * H)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ j, ‖y j‖ ≤ 1)
    (hmajor : (∑ i, ∑ j, ‖Kmaj i j‖) ≤ CM * q ^ (3 / 2 - eta + epsM))
    (htrace : fourthMoment J ≤ CT * q ^ (4 - Δ + epsT))
    (hEpsM : epsM ≤ eps) (hEpsT : epsT / 4 ≤ eps) :
    ‖bilinearValue (Kmaj + J) x y‖ ≤
      (CM + (CA * CB) ^ (1 / 2 : ℝ) * CT ^ (1 / 4 : ℝ)) *
        q ^ (3 / 2 - min eta (Δ / 4) + eps) := by
  have hmajor' := (bilinear_major_sum Kmaj x y hx hy).trans hmajor
  have hres := bound_residual_bilinear J x y (zero_lt_one.trans hq) hH hsq hCA hCB hCT
    hrow hcol hx hy htrace
  have hExpM : 3 / 2 - eta + epsM ≤ 3 / 2 - min eta (Δ / 4) + eps := by
    linarith [min_le_left eta (Δ / 4)]
  have hExpT : 3 / 2 - Δ / 4 + epsT / 4 ≤ 3 / 2 - min eta (Δ / 4) + eps := by
    linarith [min_le_right eta (Δ / 4)]
  rw [bilinear_add]
  calc
    _ ≤ ‖bilinearValue Kmaj x y‖ + ‖bilinearValue J x y‖ := norm_add_le _ _
    _ ≤ _ := add_le_add
      (hmajor'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq.le hExpM) hCM))
      (hres.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq.le hExpT)
        (by positivity)))
    _ = _ := by ring

/-- The hard coefficients can use a fourth-moment budget on the ambient smooth window. -/
theorem major_minor_bilinear_window_le (Kmaj J : Matrix A B ℂ)
    (R : Finset A) (S : Finset B) (w : A → ℝ) (v : B → ℝ) (x : R → ℂ) (y : S → ℂ)
    {q H CA CB CM CT eta Δ epsM epsT eps : ℝ}
    (hq : 1 < q) (hH : 0 ≤ H) (hsq : H ^ 2 = q)
    (hCA : 0 ≤ CA) (hCB : 0 ≤ CB) (hCM : 0 ≤ CM) (hCT : 0 ≤ CT)
    (hrow : (R.card : ℝ) ≤ CA * H) (hcol : (S.card : ℝ) ≤ CB * H)
    (hw : ∀ i ∈ R, 1 ≤ w i) (hv : ∀ j ∈ S, 1 ≤ v j)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ j, ‖y j‖ ≤ 1)
    (hmajor : (∑ i : R, ∑ j : S, ‖Kmaj i j‖) ≤ CM * q ^ (3 / 2 - eta + epsM))
    (htrace : fourthMoment (weightedWindow J w v) ≤ CT * q ^ (4 - Δ + epsT))
    (hEpsM : epsM ≤ eps) (hEpsT : epsT / 4 ≤ eps) :
    ‖bilinearValue (subwindow Kmaj R S + subwindow J R S) x y‖ ≤
      (CM + (CA * CB) ^ (1 / 2 : ℝ) * CT ^ (1 / 4 : ℝ)) *
        q ^ (3 / 2 - min eta (Δ / 4) + eps) := by
  refine major_minor_bilinear_le _ _ x y hq hH hsq hCA hCB hCM hCT ?_ ?_ hx hy
    hmajor ((subwindow_fourth_le J w v R S hw hv).trans htrace) hEpsM hEpsT
  · simpa only [Fintype.card_coe] using hrow
  · simpa only [Fintype.card_coe] using hcol

/-- The squared Frobenius norm, summed by columns. -/
def frobeniusSq (M : Matrix A B ℂ) : ℝ := ∑ j, ∑ i, Complex.normSq (M i j)

omit [Fintype B] in
private theorem column_energy_diag (M : Matrix A B ℂ) (j : B) :
    (Mᴴ * M) j j = (↑(∑ i, Complex.normSq (M i j)) : ℂ) := by
  rw [Complex.ofReal_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.conjTranspose_apply, mul_comm]
  exact Complex.mul_conj _

theorem rank_floor_single (M : Matrix A B ℂ) :
    (frobeniusSq M) ^ 2 ≤ (Fintype.card B : ℝ) * fourthMoment M := by
  classical
  have hd : (∑ j, (∑ i, Complex.normSq (M i j)) ^ 2) ≤ fourthMoment M := by
    apply Finset.sum_le_sum
    intro j _
    have hj : (∑ i, Complex.normSq (M i j)) ^ 2 = Complex.normSq ((Mᴴ * M) j j) := by
      rw [column_energy_diag, Complex.normSq_eq_norm_sq, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)]
    rw [hj]
    exact Finset.single_le_sum (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
  calc
    (frobeniusSq M) ^ 2 ≤ (Fintype.card B : ℝ) * ∑ j, (∑ i, Complex.normSq (M i j)) ^ 2 := by
      simpa [frobeniusSq] using (sq_sum_le_card_mul_sum_sq
        (s := (Finset.univ : Finset B)) (f := fun j => ∑ i, Complex.normSq (M i j)))
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

/-- Jensen over a nonempty twist set, and Cauchy–Schwarz over the nonempty column set. -/
theorem trace_rank_floor {X : Type*} (twists : Finset X) (hX : twists.Nonempty)
    [Nonempty B] (M : X → Matrix A B ℂ) :
    ((∑ h ∈ twists, frobeniusSq (M h)) / (twists.card : ℝ)) ^ 2 / (Fintype.card B : ℝ) ≤
      (∑ h ∈ twists, fourthMoment (M h)) / (twists.card : ℝ) := by
  have hxp : 0 < (twists.card : ℝ) := by exact_mod_cast hX.card_pos
  have hbp : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  have hS : (∑ h ∈ twists, (frobeniusSq (M h)) ^ 2) ≤
      (Fintype.card B : ℝ) * ∑ h ∈ twists, fourthMoment (M h) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun h _ => rank_floor_single (M h)
  have hh : (∑ h ∈ twists, frobeniusSq (M h)) ^ 2 ≤
      (twists.card : ℝ) * ((Fintype.card B : ℝ) * ∑ h ∈ twists, fourthMoment (M h)) :=
    (sq_sum_le_card_mul_sum_sq (s := twists) (f := fun h => frobeniusSq (M h))).trans
      (mul_le_mul_of_nonneg_left hS hxp.le)
  apply (div_le_iff₀ hbp).2
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hxp)).2
  convert hh using 1
  field_simp

end MatrixCertificate

section TransferCertificate

theorem markov_card_le {X : Type*} (twists : Finset X) (hne : twists.Nonempty)
    (f : X → ℝ) (hf : ∀ x ∈ twists, 0 ≤ f x) {L avg : ℝ} (_hL : 0 < L)
    (havg : (∑ x ∈ twists, f x) / (twists.card : ℝ) ≤ avg) :
    L * ((twists.filter fun x => L < f x).card : ℝ) ≤ (twists.card : ℝ) * avg := by
  have hp : 0 < (twists.card : ℝ) := by exact_mod_cast hne.card_pos
  calc
    _ = ∑ _ ∈ twists.filter (fun x => L < f x), L := by simp [mul_comm]
    _ ≤ ∑ x ∈ twists.filter (fun x => L < f x), f x :=
      Finset.sum_le_sum fun _ hx => (Finset.mem_filter.mp hx).2.le
    _ ≤ ∑ x ∈ twists, f x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun x hx _ => hf x hx)
    _ ≤ _ := by simpa [mul_comm] using (div_le_iff₀ hp).1 havg

/-- A single exceptional set controls the matrix moment before any coefficients are chosen. -/
theorem markov_weyl_exception_bound {X : Type*} (twists : Finset X) (hne : twists.Nonempty)
    (f : X → ℝ) (hf : ∀ x ∈ twists, 0 ≤ f x) {q δ eps C : ℝ} (hq : 1 < q) (hC : 0 ≤ C)
    (hcard : (twists.card : ℝ) ≤ q)
    (havg : (∑ x ∈ twists, f x) / (twists.card : ℝ) ≤ C * q ^ (23 / 6 + eps)) :
    ((twists.filter fun x => q ^ (4 - 4 * δ) < f x).card : ℝ) ≤
      C * q ^ (5 / 6 + 4 * δ + eps) := by
  have hq0 := zero_lt_one.trans hq
  have hL : 0 < q ^ (4 - 4 * δ) := Real.rpow_pos_of_pos hq0 _
  apply (mul_le_mul_iff_of_pos_left hL).1
  calc
    _ ≤ (twists.card : ℝ) * (C * q ^ (23 / 6 + eps)) :=
      markov_card_le twists hne f hf hL havg
    _ ≤ q * (C * q ^ (23 / 6 + eps)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = C * q ^ (1 + (23 / 6 + eps)) := by
      rw [Real.rpow_add hq0 1 (23 / 6 + eps), Real.rpow_one]
      ring
    _ = _ := by
      rw [show (1 : ℝ) + (23 / 6 + eps) = (4 - 4 * δ) + (5 / 6 + 4 * δ + eps) by ring,
        Real.rpow_add hq0 (4 - 4 * δ) (5 / 6 + 4 * δ + eps)]
      ring

theorem fiber_poisson_scale_ratio {s g B1 B2 Y1 : ℝ}
    (hg : g ≠ 0) (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) (hY1 : Y1 ≠ 0) :
    ((|s| / g) * ((B2 / g) / Y1)) / ((B1 / g) * (B2 / g)) = |s| / (B1 * Y1) := by
  field_simp

/-- The same nonnegative weight is used on every finite sector. -/
def sectorEnergy {I : Type*} (S : Finset I) (w : I → ℝ) (f : I → ℂ) : ℝ :=
  ∑ i ∈ S, w i * Complex.normSq (f i)

/-- Transfer the signed high-ratio estimate (4), supplied as a hypothesis, to the full Gram trace. -/
theorem fixed_criterion_reduction {I : Type*} [Fintype I]
    (w height : I → ℝ) (G E : I → ℂ)
    {q H eta θ Δ epsL epsU eps CL CU : ℝ}
    (hq : 1 < q) (hsq : H ^ 2 = q) (hCL : 0 ≤ CL) (hCU : 0 ≤ CU)
    (hθ : 0 < θ ∧ θ < 1 / 2 - 2 * eta)
    (hEpsL : epsL ≤ eps) (hEpsU : epsU ≤ eps)
    (hGE : ∀ i, G i = (H : ℂ) * E i)
    (low : sectorEnergy (Finset.univ.filter fun i => height i ≤ q ^ θ) w G ≤
      CL * q ^ (7 / 2 + θ + 2 * eta + epsL))
    (condition4 : sectorEnergy (Finset.univ.filter fun i => q ^ θ < height i) w E ≤
      CU * q ^ (3 - Δ + epsU)) :
    sectorEnergy Finset.univ w G ≤
      (CL + CU) * q ^ (4 - min Δ (1 / 2 - θ - 2 * eta) + eps) ∧
      0 < 1 / 2 - θ - 2 * eta := by
  refine ⟨?_, by linarith [hθ.2]⟩
  have hscale : ∀ S : Finset I, sectorEnergy S w G = q * sectorEnergy S w E := by
    intro S
    simp only [sectorEnergy, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hGE, map_mul, Complex.normSq_ofReal, ← pow_two, hsq]
    ring
  have hHigh : sectorEnergy (Finset.univ.filter fun i => q ^ θ < height i) w G ≤
      CU * q ^ (4 - Δ + epsU) := by
    rw [hscale]
    have hu := mul_le_mul_of_nonneg_left condition4 (zero_lt_one.trans hq).le
    convert hu using 1
    rw [show (4 - Δ + epsU : ℝ) = 1 + (3 - Δ + epsU) by ring, Real.rpow_add (zero_lt_one.trans hq),
      Real.rpow_one]
    ring
  have hsplit : sectorEnergy Finset.univ w G =
      sectorEnergy (Finset.univ.filter fun i => height i ≤ q ^ θ) w G +
      sectorEnergy (Finset.univ.filter fun i => q ^ θ < height i) w G := by
    simp only [sectorEnergy, ← not_le]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => height i ≤ q ^ θ)
      (fun i => w i * Complex.normSq (G i))).symm
  have hlowExp : 7 / 2 + θ + 2 * eta + epsL ≤ 4 - min Δ (1 / 2 - θ - 2 * eta) + eps := by
    linarith [min_le_right Δ (1 / 2 - θ - 2 * eta)]
  have hhighExp : 4 - Δ + epsU ≤ 4 - min Δ (1 / 2 - θ - 2 * eta) + eps := by
    linarith [min_le_left Δ (1 / 2 - θ - 2 * eta)]
  rw [hsplit, add_mul]
  exact add_le_add
    (low.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq.le hlowExp) hCL))
    (hHigh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq.le hhighExp) hCU))

theorem shifted_divisor_target_parameters {eta θ Δ : ℝ}
    (hEta : 1 / 24 ≤ eta) (hΔ : 1 / 6 ≤ Δ) (hLow : θ + 2 * eta ≤ 1 / 3) :
    23 / 6 ≥ 4 - min Δ (1 / 2 - θ - 2 * eta) ∧
    35 / 24 ≥ 3 / 2 - min eta (min Δ (1 / 2 - θ - 2 * eta) / 4) := by
  have hsave : (1 : ℝ) / 6 ≤ min Δ (1 / 2 - θ - 2 * eta) :=
    le_min hΔ (by linarith)
  refine ⟨by linarith, ?_⟩
  have hfinal : (1 : ℝ) / 24 ≤ min eta (min Δ (1 / 2 - θ - 2 * eta) / 4) :=
    le_min hEta (by linarith)
  linarith

/-- A residue-class budget gives a matrix budget after separately bounding product multiplicity. -/
theorem entrywise_from_residue_budget {A B T : Type*} [Fintype A] [Fintype B] [Fintype T]
    [DecidableEq T]
    (productResidue : A × B → T) (K : T → ℂ) (C : ℝ)
    (hmult : ∀ t, ((Finset.univ.filter fun i => productResidue i = t).card : ℝ) ≤ C) :
    (∑ a, ∑ b, ‖K (productResidue (a, b))‖) ≤ C * ∑ t, ‖K t‖ := by
  classical
  rw [← Fintype.sum_prod_type' (fun a b => ‖K (productResidue (a, b))‖)]
  have hpartition (i : A × B) :
      ‖K (productResidue i)‖ = ∑ t, if productResidue i = t then ‖K t‖ else 0 := by
    simp [eq_comm]
  simp_rw [hpartition]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  rw [← Finset.sum_filter]
  simpa [mul_comm] using mul_le_mul_of_nonneg_right (hmult t) (norm_nonneg (K t))

/-- The fixed-twist shifted-divisor hypothesis (4), composed with the fourth-moment cut. -/
theorem fixed_criterion_bilinear {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    (Kmaj J : Matrix A B ℂ) (x : A → ℂ) (y : B → ℂ)
    (w height : I → ℝ) (G E : I → ℂ)
    {q H CA CB CM CL CU eta θ Δ epsM epsL epsU epsT eps : ℝ}
    (hq : 1 < q) (hH : 0 ≤ H) (hsq : H ^ 2 = q)
    (hCA : 0 ≤ CA) (hCB : 0 ≤ CB) (hCM : 0 ≤ CM) (hCL : 0 ≤ CL) (hCU : 0 ≤ CU)
    (hrow : (Fintype.card A : ℝ) ≤ CA * H) (hcol : (Fintype.card B : ℝ) ≤ CB * H)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ j, ‖y j‖ ≤ 1)
    (hmajor : (∑ i, ∑ j, ‖Kmaj i j‖) ≤ CM * q ^ (3 / 2 - eta + epsM))
    (hEpsM : epsM ≤ eps) (hEpsT : epsT / 4 ≤ eps)
    (hθ : 0 < θ ∧ θ < 1 / 2 - 2 * eta)
    (hEpsL : epsL ≤ epsT) (hEpsU : epsU ≤ epsT)
    (hGE : ∀ i, G i = (H : ℂ) * E i)
    (hwindow : fourthMoment J ≤ sectorEnergy Finset.univ w G)
    (low : sectorEnergy (Finset.univ.filter fun i => height i ≤ q ^ θ) w G ≤
      CL * q ^ (7 / 2 + θ + 2 * eta + epsL))
    (condition4 : sectorEnergy (Finset.univ.filter fun i => q ^ θ < height i) w E ≤
      CU * q ^ (3 - Δ + epsU)) :
    ‖bilinearValue (Kmaj + J) x y‖ ≤
      (CM + (CA * CB) ^ (1 / 2 : ℝ) * (CL + CU) ^ (1 / 4 : ℝ)) *
        q ^ (3 / 2 - min eta (min Δ (1 / 2 - θ - 2 * eta) / 4) + eps) := by
  have htrace := (fixed_criterion_reduction w height G E hq hsq hCL hCU hθ hEpsL hEpsU
    hGE low condition4).1
  exact major_minor_bilinear_le Kmaj J x y hq hH hsq hCA hCB hCM (add_nonneg hCL hCU)
    hrow hcol hx hy hmajor (hwindow.trans htrace) hEpsM hEpsT

end TransferCertificate

end FareyGoldbach.MajorArcSchatten4

namespace FareyGoldbach.MajorArcSchatten4

open scoped BigOperators ComplexConjugate

noncomputable section

/-- The determinant excludes two reduced rational centers for the same sample. -/
theorem reduced_center_unique {q t d d' h h' s s' : ℤ}
    (hd : 0 < d) (hd' : 0 < d') (hr : IsCoprime d h) (hr' : IsCoprime d' h')
    (hs : s = d * t - q * h) (hs' : s' = d' * t - q * h')
    (hdet : |d * s' - d' * s| < q) :
    d = d' ∧ h = h' ∧ s = s' := by
  have hq : 0 < q := lt_of_le_of_lt (abs_nonneg _) hdet
  have hdvd : q ∣ d * s' - d' * s := ⟨d' * h - d * h', by rw [hs, hs']; ring⟩
  have hz := Int.eq_zero_of_abs_lt_dvd hdvd hdet
  have heq : d' * h = d * h' := by
    have hp : q * (d' * h - d * h') = 0 := by
      calc
        _ = d * s' - d' * s := by rw [hs, hs']; ring
        _ = 0 := hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hq.ne')
  have hdd' : d ∣ d' := hr.dvd_of_dvd_mul_left (by
    rw [mul_comm h d', heq]
    exact dvd_mul_right _ _)
  have hd'd : d' ∣ d := hr'.dvd_of_dvd_mul_left (by
    rw [mul_comm h' d, ← heq]
    exact dvd_mul_right _ _)
  have hden := le_antisymm (Int.le_of_dvd hd' hdd') (Int.le_of_dvd hd hd'd)
  subst d'
  have hnum := mul_left_cancel₀ hd.ne' heq
  subst h'
  exact ⟨rfl, rfl, hs.trans hs'.symm⟩

/-- The finite factor-range computation at a shifted-prime witness. -/
theorem shifted_prime_factor_window {q d b : ℕ} {X H : ℝ}
    (hH : 0 < H) (hHq : H ^ 2 = q) (hlarge : 10 < X)
    (hlo : 9 * X ^ 2 / 10 < (q : ℝ) + 1) (hhi : (q : ℝ) + 1 ≤ X ^ 2)
    (hdlo : 3 * X / 5 < (d : ℝ)) (hdhi : (d : ℝ) ≤ 13 * X / 20)
    (hfactor : d * b = q + 1) :
    H < ((2 * d : ℕ) : ℝ) ∧ ((2 * d : ℕ) : ℝ) < 2 * H ∧
      H < (b : ℝ) ∧ (b : ℝ) < 2 * H ∧ (((2 * d) * b : ℕ) : ZMod q) = 2 := by
  have hX : 0 < X := by linarith
  have hHX : H < X := by
    by_contra! h
    nlinarith only [hhi, hHq, mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ H + X by positivity)]
  have hHlow : 9 * X / 10 < H := by
    have hp : 100 < X ^ 2 := by
      nlinarith only [mul_pos (sub_pos.mpr hlarge) (show 0 < X + 10 by positivity)]
    by_contra! h
    nlinarith only [hlo, hHq, hp, mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 9 * X / 10 + H by positivity)]
  have hdpos : 0 < (d : ℝ) := by linarith
  have hp : (d : ℝ) * (b : ℝ) = (q : ℝ) + 1 := by exact_mod_cast hfactor
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · push_cast
    linarith
  · push_cast
    linarith
  · by_contra! hb
    nlinarith only [hlo, hp, mul_le_mul_of_nonneg_left hb hdpos.le,
      mul_lt_mul_of_pos_left hHX hdpos, mul_le_mul_of_nonneg_right hdhi hX.le, sq_nonneg X]
  · by_contra! hb
    have h1 := mul_lt_mul_of_pos_left hHlow hdpos
    have h2 := mul_lt_mul_of_pos_right hdlo (show 0 < 9 * X / 10 by positivity)
    nlinarith only [hhi, hp, mul_le_mul_of_nonneg_left hb hdpos.le, h1, h2, sq_nonneg X]
  · rw [mul_assoc, hfactor]
    push_cast
    simp

/-- The shifted-prime analytic supply is restricted to the witness used in §3.1. -/
def ShiftedPrimeSupply (X₀ : ℝ) : Prop :=
  ∀ X : ℝ, X₀ < X → ∃ q d b : ℕ, q.Prime ∧
      9 * X ^ 2 / 10 < (q : ℝ) + 1 ∧ (q : ℝ) + 1 ≤ X ^ 2 ∧
      3 * X / 5 < (d : ℝ) ∧ (d : ℝ) ≤ 13 * X / 20 ∧ d * b = q + 1

/-- Koukoulopoulos' witness and the finite factor check produce the raw spike location. -/
theorem shifted_prime_spike_location {X₀ : ℝ} (hKou : ShiftedPrimeSupply X₀)
    (X : ℝ) (hX : max 10 X₀ < X) :
    ∃ q a b : ℕ, q.Prime ∧ 9 * X ^ 2 / 10 < (q : ℝ) + 1 ∧
      Real.sqrt q < (a : ℝ) ∧ (a : ℝ) < 2 * Real.sqrt q ∧
      Real.sqrt q < (b : ℝ) ∧ (b : ℝ) < 2 * Real.sqrt q ∧
      ((a * b : ℕ) : ZMod q) = 2 := by
  obtain ⟨q, d, b, hq, hlow, hhigh, hdlo, hdhi, hdb⟩ :=
    hKou X ((le_max_right 10 X₀).trans_lt hX)
  refine ⟨q, 2 * d, b, hq, hlow, ?_⟩
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  exact shifted_prime_factor_window (Real.sqrt_pos.2 hqpos) (Real.sq_sqrt hqpos.le)
    ((le_max_left 10 X₀).trans_lt hX) hlow hhigh hdlo hdhi hdb

section Fibers

variable {Z B : Type*} [Fintype Z] [Fintype B] [DecidableEq Z]

/-- The weighted size of one ratio fiber. Repeated columns count with multiplicity. -/
def ratioWeight (z : B → Z) (w : B → ℝ) (t : Z) : ℝ :=
  ∑ b ∈ Finset.univ.filter (fun b => z b = t), w b

theorem weighted_ratio_reindex (z : B → Z) (w : B → ℝ) (F : Z → ℝ) :
    (∑ b, w b * F (z b)) = ∑ t, ratioWeight z w t * F t := by
  calc
    _ = ∑ t, ∑ b ∈ Finset.univ.filter (fun b => z b = t), w b * F (z b) :=
      (Finset.sum_fiberwise Finset.univ z (fun b => w b * F (z b))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [ratioWeight, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b hb
      rw [(Finset.mem_filter.mp hb).2]

omit [Fintype Z] in
theorem ratioWeight_le_count (z : B → Z) (w : B → ℝ) (C : ℝ)
    (hw : ∀ b, w b ≤ C) (t : Z) :
    ratioWeight z w t ≤ C * ((Finset.univ.filter (fun b => z b = t)).card : ℝ) := by
  calc
    _ ≤ ∑ _b ∈ Finset.univ.filter (fun b => z b = t), C :=
      Finset.sum_le_sum fun b _ => hw b
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end Fibers

/-- The principal correlation sup bound follows from a permutation and AM–GM. -/
theorem principal_correlation_uniform (q : ℕ) [Fact q.Prime]
    (J : (ZMod q)ˣ → ℂ) (z : (ZMod q)ˣ) :
    ‖∑ t, J t * star (J (z * t))‖ ≤ ∑ t, ‖J t‖ ^ 2 := by
  classical
  have hperm : (∑ t, ‖J (z * t)‖ ^ 2) = ∑ t, ‖J t‖ ^ 2 :=
    Equiv.sum_comp (Equiv.mulLeft z) (fun t => ‖J t‖ ^ 2)
  calc
    _ ≤ ∑ t, ‖J t * star (J (z * t))‖ := norm_sum_le _ _
    _ ≤ ∑ t, (‖J t‖ ^ 2 + ‖J (z * t)‖ ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro t _
      rw [norm_mul, norm_star]
      nlinarith only [sq_nonneg (‖J t‖ - ‖J (z * t)‖)]
    _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, hperm]; ring

section Averaging

variable {Z X : Type*} [Fintype Z] [Fintype X] [DecidableEq X]

/-- Ratio-weighted contribution of the principal character to the twist average. -/
def principalTwist (N : ℝ) (w : Z → ℝ) (u : ℂ) (p : Z → ℂ) : ℝ :=
  ‖u‖ ^ 2 / N ^ 2 * ∑ z, w z * ‖p z‖ ^ 2

/-- Ratio-weighted contribution from all remaining characters. -/
def nonprincipalTwist (N : ℝ) (w : Z → ℝ) (U : X → ℂ) (χ₀ : X)
    (f : Z → X → ℂ) : ℝ :=
  (∑ z, w z * (∑ χ ∈ Finset.univ.erase χ₀, ‖U χ‖ ^ 2 * ‖f z χ‖ ^ 2)) / N ^ 2

private theorem ratio_split (m p : Z → ℝ) {L A B C : ℝ}
    (hm : ∀ z, 0 ≤ m z) (hp : ∀ z, 0 ≤ p z) (hL : 0 ≤ L) (hBn : 0 ≤ B)
    (hA : (∑ z, p z) ≤ A) (hB : ∀ z, p z ≤ B)
    (hC : (∑ z ∈ Finset.univ.filter (fun z => L < m z), m z) ≤ C) :
    (∑ z, m z * p z) ≤ L * A + C * B := by
  classical
  calc
    _ ≤ ∑ z, (L * p z + (if L < m z then m z * B else 0)) := by
      apply Finset.sum_le_sum
      intro z _
      split
      next h =>
        exact (mul_le_mul_of_nonneg_left (hB z) (hm z)).trans
          (le_add_of_nonneg_left (mul_nonneg hL (hp z)))
      next h =>
        simpa using mul_le_mul_of_nonneg_right (le_of_not_gt h) (hp z)
    _ ≤ L * A + C * B := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
        ← Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hA hL)
        (mul_le_mul_of_nonneg_right hC hBn)

private theorem weighted_sum_le (m w e : Z → ℝ) {C : ℝ}
    (hw : ∀ z, w z ≤ C * m z) (he : ∀ z, 0 ≤ e z) :
    (∑ z, w z * e z) ≤ C * ∑ z, m z * e z := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  calc
    _ ≤ (C * m z) * e z := mul_le_mul_of_nonneg_right (hw z) (he z)
    _ = _ := mul_assoc _ _ _

private theorem power_square {q : ℝ} (hq : 0 < q) (C x : ℝ) :
    (C * q ^ x) ^ 2 = C ^ 2 * q ^ (2 * x) := by
  rw [mul_pow, show (q ^ x) ^ 2 = q ^ (2 * x) by
    rw [pow_two, ← Real.rpow_add hq]
    congr 1
    ring]

private theorem power_div_base {q : ℝ} (hq : 0 < q) (x : ℝ) :
    q ^ x / q = q ^ (x - 1) := by
  simpa only [Real.rpow_one] using (Real.rpow_sub hq x 1).symm

omit [DecidableEq X] in
/-- The finite coefficient fourth moment follows from the square sum and pointwise cap. -/
theorem coefficient_fourth_bound (c : X → ℂ) {A B : ℝ}
    (hA : (∑ χ, ‖c χ‖ ^ 2) ≤ A) (hB : ∀ χ, ‖c χ‖ ≤ B) :
    (∑ χ, ‖c χ‖ ^ 4) ≤ B ^ 2 * A := by
  calc
    _ ≤ ∑ χ, B ^ 2 * ‖c χ‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro χ _
      rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB χ) 2)
        (sq_nonneg _)
    _ = B ^ 2 * ∑ χ, ‖c χ‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hA (sq_nonneg _)

/-- Pointwise (4.5) and its tail are separate facts. The moment proof uses the tail. -/
structure RatioMomentInputs (m height : Z → ℝ) (q cutoff Cpoint Ctail : ℝ) : Prop where
  nonnegative : ∀ z, 0 ≤ m z
  pointwise : ∀ z, m z ≤ Cpoint * (1 + q ^ (1 / 2 : ℝ) / height z)
  tail : ∀ L : ℝ, cutoff ≤ L →
    (∑ z ∈ Finset.univ.filter (fun z => L < m z), m z) ≤ Ctail * q / L

/-- (4.7) and (4.8), with each analytic input and its epsilon loss explicit.
The supplied identities for Parseval use unnormalized transforms. -/
theorem twist_moment_bound
    (m w height : Z → ℝ) (P : Z → Z → ℂ) (f : Z → X → ℂ) (c U : X → ℂ)
    (χ₀ : X) (J : Z → ℂ) (p : Z → ℂ)
    {q H N κ ε L₀ CW CJ CC CI Cjoint C₀ C₁ Cpoint Ctail : ℝ}
    (hq : 2 ≤ q) (_hH : 0 < H) (hHq : H ^ 2 = q) (hN : N = q - 1)
    (_hκ : 0 ≤ κ ∧ κ < 1 / 4) (hε : 0 ≤ ε)
    (hL₀ : L₀ ≤ q ^ (1 / 2 - 2 * κ))
    (hCW : 0 ≤ CW) (_hCJ : 0 ≤ CJ) (hCC : 0 ≤ CC) (_hCI : 0 ≤ CI)
    (hCjoint : 0 ≤ Cjoint) (_hC₀ : 0 ≤ C₀) (_hC₁ : 0 ≤ C₁) (_hCtail : 0 ≤ Ctail)
    (hw₀ : ∀ z, 0 ≤ w z) (hw : ∀ z, w z ≤ CW * m z)
    (hm : RatioMomentInputs m height q L₀ Cpoint Ctail)
    (hJ : (∑ t, ‖J t‖ ^ 2) ≤ CJ * q ^ (2 + ε / 4))
    (hc : (∑ χ, ‖c χ‖ ^ 2) ≤ CC * q ^ (3 + ε / 4))
    (hi : ∀ χ, ‖c χ‖ ≤ CI * q ^ (1 + 2 * κ + ε / 4))
    (hjoint : (∑ z, m z * ∑ t, ‖P z t‖ ^ 2) ≤ Cjoint * q ^ (4 + ε / 4))
    (hu₀ : ‖U χ₀‖ ≤ C₀ * H)
    (hu : ∀ χ, χ ≠ χ₀ → ‖U χ‖ ≤ C₁ * q ^ (1 / 4 + κ + ε / 4))
    (hParseval : ∀ z, (∑ χ, ‖f z χ‖ ^ 2) = N * ∑ t, ‖P z t‖ ^ 2)
    (hpmax : ∀ z, ‖p z‖ ≤ ∑ t, ‖J t‖ ^ 2)
    (hpenergy : (∑ z, ‖p z‖ ^ 2) = (∑ χ, ‖c χ‖ ^ 4) / N) :
    principalTwist N w (U χ₀) p ≤
        4 * C₀ ^ 2 * CW * (2 * CI ^ 2 * CC + Ctail * CJ ^ 2)
          * q ^ (7 / 2 + 2 * κ + ε) ∧
    nonprincipalTwist N w U χ₀ f ≤
        2 * CW * C₁ ^ 2 * Cjoint * q ^ (7 / 2 + 2 * κ + ε) := by
  classical
  have hq₀ : 0 < q := by linarith
  have hq₁ : 1 ≤ q := by linarith
  have hNp : 0 < N := by linarith
  have hNq : q / 2 ≤ N := by linarith
  have invN : 1 / N ≤ 2 / q := by
    apply (div_le_div_iff₀ hNp hq₀).mpr
    linarith
  let x : ℝ := 1 / 2 - 2 * κ
  let L : ℝ := q ^ x
  have hL : 0 < L := Real.rpow_pos_of_pos hq₀ _
  have pmax (z : Z) : ‖p z‖ ^ 2 ≤ CJ ^ 2 * q ^ (4 + ε) := by
    calc
      _ ≤ (CJ * q ^ (2 + ε / 4)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((hpmax z).trans hJ) 2
      _ = CJ ^ 2 * q ^ (2 * (2 + ε / 4)) := power_square hq₀ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hq₁ (by linarith)) (sq_nonneg _)
  have pe : (∑ z, ‖p z‖ ^ 2) ≤
      (2 * CI ^ 2 * CC) * q ^ (4 + 4 * κ + ε) := by
    rw [hpenergy]
    calc
      _ ≤ ((CI * q ^ (1 + 2 * κ + ε / 4)) ^ 2 *
          (CC * q ^ (3 + ε / 4))) / N :=
        div_le_div_of_nonneg_right (coefficient_fourth_bound c hc hi) hNp.le
      _ ≤ ((CI * q ^ (1 + 2 * κ + ε / 4)) ^ 2 *
          (CC * q ^ (3 + ε / 4))) * (2 / q) := by
        rw [div_eq_mul_inv, ← one_div]
        exact mul_le_mul_of_nonneg_left invN (by positivity)
      _ = (2 * CI ^ 2 * CC) * q ^ (4 + 4 * κ + 3 * ε / 4) := by
        rw [power_square hq₀]
        have hpowers : q ^ (2 * (1 + 2 * κ + ε / 4)) * q ^ (3 + ε / 4) / q
            = q ^ (4 + 4 * κ + 3 * ε / 4) := by
          rw [← Real.rpow_add hq₀, power_div_base hq₀]
          congr 1
          ring
        rw [← hpowers]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hq₁ (by linarith)) (by positivity)
  have prinSum : (∑ z, w z * ‖p z‖ ^ 2) ≤
      CW * (2 * CI ^ 2 * CC + Ctail * CJ ^ 2) * q ^ (9 / 2 + 2 * κ + ε) := by
    calc
      _ ≤ CW * ∑ z, m z * ‖p z‖ ^ 2 := weighted_sum_le m w _ hw (fun _ => sq_nonneg _)
      _ ≤ CW * (L * ((2 * CI ^ 2 * CC) * q ^ (4 + 4 * κ + ε)) +
             (Ctail * q / L) * (CJ ^ 2 * q ^ (4 + ε))) :=
        mul_le_mul_of_nonneg_left
          (ratio_split m _ hm.nonnegative (fun _ => sq_nonneg _) hL.le
            (by positivity) pe pmax (hm.tail L hL₀)) hCW
      _ = _ := by
        have hlo : L * q ^ (4 + 4 * κ + ε) = q ^ (9 / 2 + 2 * κ + ε) := by
          dsimp [L, x]
          rw [← Real.rpow_add hq₀]
          congr 1
          ring
        have hhi : q * q ^ (4 + ε) / L = q ^ (9 / 2 + 2 * κ + ε) := by
          dsimp [L, x]
          calc
            _ = q ^ (1 : ℝ) * q ^ (4 + ε) / q ^ (1 / 2 - 2 * κ) := by
              rw [Real.rpow_one]
            _ = _ := by
              rw [← Real.rpow_add hq₀, ← Real.rpow_sub hq₀]
              congr 1
              ring
        rw [← hlo]
        rw [← hlo] at hhi
        have hhi' : (Ctail * q / L) * (CJ ^ 2 * q ^ (4 + ε)) =
            Ctail * CJ ^ 2 * (L * q ^ (4 + 4 * κ + ε)) := by
          rw [← hhi]
          ring
        rw [hhi']
        ring
  constructor
  · have pref : ‖U χ₀‖ ^ 2 / N ^ 2 ≤ 4 * C₀ ^ 2 / q := by
      have hnum : ‖U χ₀‖ ^ 2 ≤ C₀ ^ 2 * q := by
        calc
          _ ≤ (C₀ * H) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu₀ 2
          _ = _ := by rw [mul_pow, hHq]
      have hinv : (1 / N) ^ 2 ≤ (2 / q) ^ 2 :=
        pow_le_pow_left₀ (by positivity) invN 2
      calc
        _ = ‖U χ₀‖ ^ 2 * (1 / N) ^ 2 := by ring
        _ ≤ (C₀ ^ 2 * q) * (2 / q) ^ 2 :=
          mul_le_mul hnum hinv (by positivity) (by positivity)
        _ = _ := by field_simp; ring
    unfold principalTwist
    calc
      _ ≤ (4 * C₀ ^ 2 / q) *
          (CW * (2 * CI ^ 2 * CC + Ctail * CJ ^ 2) * q ^ (9 / 2 + 2 * κ + ε)) :=
        mul_le_mul pref prinSum (Finset.sum_nonneg fun z _ => mul_nonneg (hw₀ z) (sq_nonneg _))
          (by positivity)
      _ = _ := by
        have he : q ^ (9 / 2 + 2 * κ + ε) / q = q ^ (7 / 2 + 2 * κ + ε) := by
          rw [power_div_base hq₀]
          congr 1
          ring
        rw [← he]
        ring
  · let A : ℝ := C₁ ^ 2 * q ^ (1 / 2 + 2 * κ + ε / 2)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hinner (z : Z) :
        (∑ χ ∈ Finset.univ.erase χ₀, ‖U χ‖ ^ 2 * ‖f z χ‖ ^ 2)
          ≤ A * (N * ∑ t, ‖P z t‖ ^ 2) := by
      rw [← hParseval z, Finset.mul_sum]
      calc
        _ ≤ ∑ χ ∈ Finset.univ.erase χ₀, A * ‖f z χ‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro χ hχ
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have hbound := pow_le_pow_left₀ (norm_nonneg _)
            (hu χ (Finset.mem_erase.mp hχ).1) 2
          rw [power_square hq₀] at hbound
          have he : 2 * (1 / 4 + κ + ε / 4) = 1 / 2 + 2 * κ + ε / 2 := by ring
          simpa only [A, he] using hbound
        _ ≤ ∑ χ, A * ‖f z χ‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
            intro χ _ _
            exact mul_nonneg hA (sq_nonneg _))
    have hsum : (∑ z, w z * (∑ χ ∈ Finset.univ.erase χ₀, ‖U χ‖ ^ 2 * ‖f z χ‖ ^ 2))
        ≤ A * N * (CW * (Cjoint * q ^ (4 + ε / 4))) := by
      calc
        _ ≤ ∑ z, w z * (A * (N * ∑ t, ‖P z t‖ ^ 2)) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hinner z) (hw₀ z)
        _ = A * N * ∑ z, w z * ∑ t, ‖P z t‖ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun z _ => by ring)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hNp.le)
          apply (weighted_sum_le m w _ hw (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
          exact mul_le_mul_of_nonneg_left hjoint hCW
    unfold nonprincipalTwist
    calc
      _ ≤ (A * N * (CW * (Cjoint * q ^ (4 + ε / 4)))) / N ^ 2 :=
        div_le_div_of_nonneg_right hsum (sq_nonneg _)
      _ = (A * (CW * (Cjoint * q ^ (4 + ε / 4)))) * (1 / N) := by
        field_simp
      _ ≤ (A * (CW * (Cjoint * q ^ (4 + ε / 4)))) * (2 / q) :=
        mul_le_mul_of_nonneg_left invN (by positivity)
      _ = (2 * CW * C₁ ^ 2 * Cjoint) * q ^ (7 / 2 + 2 * κ + 3 * ε / 4) := by
        dsimp [A]
        have he : q ^ (1 / 2 + 2 * κ + ε / 2) * q ^ (4 + ε / 4) / q =
            q ^ (7 / 2 + 2 * κ + 3 * ε / 4) := by
          rw [← Real.rpow_add hq₀, power_div_base hq₀]
          congr 1
          ring
        rw [← he]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hq₁ (by linarith)) (by positivity)

/-- The weighted exact identity converting the pairwise (4.6) into the moment split. -/
theorem twist_average_split {B : Type*} [Fintype B] [DecidableEq Z]
    (z : B → Z) (w : B → ℝ) (p : Z → ℂ) (U : X → ℂ) (χ₀ : X)
    (f : Z → X → ℂ) (pairAverage : B → ℝ) (N : ℝ)
    (hprincipal : ∀ t, f t χ₀ = p t)
    (hParseval : ∀ b, pairAverage b =
        (∑ χ, ‖U χ‖ ^ 2 * ‖f (z b) χ‖ ^ 2) / N ^ 2) :
    (∑ b, w b * pairAverage b) =
      principalTwist N (ratioWeight z w) (U χ₀) p +
        nonprincipalTwist N (ratioWeight z w) U χ₀ f := by
  classical
  unfold principalTwist nonprincipalTwist
  calc
    _ = ∑ b, w b * (((‖U χ₀‖ ^ 2 * ‖p (z b)‖ ^ 2) +
        ∑ χ ∈ Finset.univ.erase χ₀, ‖U χ‖ ^ 2 * ‖f (z b) χ‖ ^ 2) / N ^ 2) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [hParseval b, ← Finset.add_sum_erase _ _ (Finset.mem_univ χ₀), hprincipal]
    _ = ∑ t, ratioWeight z w t * (((‖U χ₀‖ ^ 2 * ‖p t‖ ^ 2) +
        ∑ χ ∈ Finset.univ.erase χ₀, ‖U χ‖ ^ 2 * ‖f t χ‖ ^ 2) / N ^ 2) :=
      weighted_ratio_reindex z w (fun t =>
        ((‖U χ₀‖ ^ 2 * ‖p t‖ ^ 2) +
          ∑ χ ∈ Finset.univ.erase χ₀, ‖U χ‖ ^ 2 * ‖f t χ‖ ^ 2) / N ^ 2)
    _ = _ := by
      set m := ratioWeight z w
      let F (t : Z) := ∑ χ ∈ Finset.univ.erase χ₀, ‖U χ‖ ^ 2 * ‖f t χ‖ ^ 2
      change (∑ t, m t * ((‖U χ₀‖ ^ 2 * ‖p t‖ ^ 2 + F t) / N ^ 2)) = _
      have ht (t : Z) : m t * ((‖U χ₀‖ ^ 2 * ‖p t‖ ^ 2 + F t) / N ^ 2) =
          (‖U χ₀‖ ^ 2 / N ^ 2) * (m t * ‖p t‖ ^ 2) + (m t * F t) / N ^ 2 := by ring
      simp_rw [ht, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, Finset.sum_div]

/-- Evaluate the finite moment implication at the Weyl and conditional GRH inputs. -/
theorem twist_moment_weyl_grh (characterEstimate : ℝ → Prop) (DirichletGRH : Prop)
    (petrowYoung : characterEstimate (1 / 6)) (fromGRH : DirichletGRH → characterEstimate 0)
    (principal nonprincipal q ε CP CN : ℝ)
    (handoff : ∀ κ, 0 ≤ κ → κ < 1 / 4 → characterEstimate κ →
      principal ≤ CP * q ^ (7 / 2 + 2 * κ + ε) ∧
      nonprincipal ≤ CN * q ^ (7 / 2 + 2 * κ + ε)) :
    principal + nonprincipal ≤ (CP + CN) * q ^ (23 / 6 + ε) ∧
    (DirichletGRH → principal + nonprincipal ≤ (CP + CN) * q ^ (7 / 2 + ε)) := by
  have compose (κ : ℝ) (hn : 0 ≤ κ) (hs : κ < 1 / 4) (hκ : characterEstimate κ) :
      principal + nonprincipal ≤ (CP + CN) * q ^ (7 / 2 + 2 * κ + ε) := by
    rw [add_mul]
    exact add_le_add (handoff κ hn hs hκ).1 (handoff κ hn hs hκ).2
  constructor
  · simpa only [show (7 / 2 + 2 * (1 / 6) : ℝ) = 23 / 6 by norm_num] using
      compose _ (by norm_num) (by norm_num) petrowYoung
  · intro hGRH
    simpa only [mul_zero, add_zero] using compose _ (by norm_num) (by norm_num) (fromGRH hGRH)

end Averaging

section Exceptional

variable {X : Type*} [Fintype X] [Nonempty X]

/-- The exceptional set depends on the trace alone. -/
def badTwists (q δ : ℝ) (T : X → ℝ) : Finset X := by
  classical
  exact Finset.univ.filter (fun h => q ^ (4 - 4 * δ) < T h)

omit [Nonempty X] in
theorem good_twist_trace {q δ : ℝ} {T : X → ℝ} {h : X}
    (hh : h ∉ badTwists q δ T) : T h ≤ q ^ (4 - 4 * δ) := by
  classical
  exact le_of_not_gt (fun ht => hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))

end Exceptional

end

end FareyGoldbach.MajorArcSchatten4

namespace FareyGoldbach.MajorArcSchatten4

open scoped BigOperators ComplexConjugate

noncomputable section

private theorem transform_cross {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (B : I → J → ℂ) (N : ℂ) (x y : J → ℂ)
    (hB : ∀ j k, ∑ i, B i j * star (B i k) = if j = k then N else 0) :
    (∑ i, (∑ j, x j * B i j) * star (∑ k, y k * B i k)) =
      N * ∑ j, x j * star (y j) := by
  calc
    _ = ∑ i, ∑ j, ∑ k, (x j * star (y k)) * (B i j * star (B i k)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [star_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ ↦ by rw [star_mul]; ring)
    _ = ∑ j, ∑ k, (x j * star (y k)) * (∑ i, B i j * star (B i k)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp_rw [hB, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ ↦ by ring)

private theorem transform_energy {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (B : I → J → ℂ) (N : ℝ) (x : J → ℂ)
    (hB : ∀ j k, ∑ i, B i j * star (B i k) = if j = k then (N : ℂ) else 0) :
    (∑ i, Complex.normSq (∑ j, x j * B i j)) = N * ∑ j, Complex.normSq (x j) := by
  have h := transform_cross B (N : ℂ) x x hB
  change (∑ i, (∑ j, x j * B i j) * (starRingEnd ℂ) (∑ j, x j * B i j)) =
    (N : ℂ) * ∑ j, x j * (starRingEnd ℂ) (x j) at h
  simp only [Complex.mul_conj, ← Complex.ofReal_sum, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

/-- Orthogonality in the additive Fourier matrix of a finite residue ring. -/
theorem additive_character_orthogonality (q : ℕ) [NeZero q] (a b : ZMod q) :
    (∑ t : ZMod q, ZMod.stdAddChar (t * a) * star (ZMod.stdAddChar (t * b))) =
      if a = b then (q : ℂ) else 0 := by
  have hn (x : ZMod q) : star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
    change (starRingEnd ℂ) (ZMod.stdAddChar x) = ZMod.stdAddChar (-x)
    exact (AddChar.map_neg_eq_conj (K := ℂ) ZMod.stdAddChar x).symm
  simp_rw [hn, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg,
    ← mul_sub]
  simpa [sub_eq_zero, ZMod.card] using
    (AddChar.sum_mulShift (a - b) (ZMod.isPrimitive_stdAddChar q))

/-- Finite additive Parseval, for unnormalized Fourier coefficients. -/
theorem additive_parseval (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    (∑ t : ZMod q, Complex.normSq (∑ u : ZMod q, f u * ZMod.stdAddChar (t * u))) =
      (q : ℝ) * ∑ u, Complex.normSq (f u) :=
  transform_energy (fun t u ↦ ZMod.stdAddChar (t * u)) q f
    (fun a b ↦ by by_cases h : a = b <;> simpa [h] using
      additive_character_orthogonality q a b)

private theorem unit_character_conj {q : ℕ} [Fact q.Prime] (χ : DirichletCharacter ℂ q)
    (a : (ZMod q)ˣ) :
    star (χ (a : ZMod q)) = χ ((a⁻¹ : (ZMod q)ˣ) : ZMod q) := by
  rw [MulChar.star_apply', MulChar.inv_apply', Units.val_inv_eq_inv_val]

/-- The character-indexed orthogonality identity on the unit group. -/
theorem multiplicative_character_orthogonality (q : ℕ) [Fact q.Prime]
    (a b : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, χ (b : ZMod q) * star (χ (a : ZMod q))) =
      if a = b then ((q - 1 : ℕ) : ℂ) else 0 := by
  rw [← Nat.totient_prime (Fact.out : q.Prime)]
  simp_rw [unit_character_conj]
  have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit (b : ZMod q)
  simpa only [Units.ext_iff, ← Units.val_inv_eq_inv_val, mul_comm] using h

/-- Finite unit-group Parseval with the factor `q - 1`. -/
theorem multiplicative_parseval (q : ℕ) [Fact q.Prime] (f : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q,
      Complex.normSq (∑ t : (ZMod q)ˣ, f t * star (χ (t : ZMod q)))) =
      ((q - 1 : ℕ) : ℝ) * ∑ t, Complex.normSq (f t) := by
  apply transform_energy
  intro a b
  by_cases h : a = b <;> simpa [h, mul_comm] using
    multiplicative_character_orthogonality q a b

private theorem quadratic_star {F : Type*} [CommMonoid F]
    {χ : MulChar F ℂ} (hχ : χ.IsQuadratic) (a : F) : star (χ a) = χ a := by
  rcases hχ a with h | h | h <;> simp [h]

/-- The complexification of the canonical quadratic character. -/
def paperQuadraticChar (q : ℕ) [Fact q.Prime] : DirichletCharacter ℂ q :=
  (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)

theorem paper_quadratic_char_spec (q : ℕ) [Fact q.Prime] (hq : q % 4 = 1) :
    (paperQuadraticChar q).IsQuadratic ∧ paperQuadraticChar q ≠ 1 := by
  refine ⟨(quadraticChar_isQuadratic (ZMod q)).comp _, ?_⟩
  apply (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).2
  apply quadraticChar_ne_one
  rw [ZMod.ringChar_zmod_n]
  omega

/-- The shifted quadratic coefficient and its additive Fourier transform. -/
def quadraticModelCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ZMod q) : ℂ :=
  1 + χ (u - 1)

def quadraticModelKernel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ZMod q) : ℂ :=
  ∑ u : ZMod q, quadraticModelCoeff χ u * ZMod.stdAddChar (t * u)

theorem quadratic_model_transform (q : ℕ) [Fact q.Prime] (hq : q % 4 = 1)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic) (hχ₁ : χ ≠ 1) :
    quadraticModelKernel χ 0 = (q : ℂ) ∧
    (∀ t : ZMod q, t ≠ 0 →
      quadraticModelKernel χ t =
        ZMod.stdAddChar t * star (χ t) * gaussSum χ ZMod.stdAddChar) ∧
    Complex.normSq (gaussSum χ ZMod.stdAddChar) = (q : ℝ) := by
  have hodd : q ≠ 2 := by omega
  have hshift (t : ZMod q) :
      (∑ u : ZMod q, χ (u - 1) * ZMod.stdAddChar (t * u)) =
        ZMod.stdAddChar t * gaussSum χ (ZMod.stdAddChar.mulShift t) := by
    rw [gaussSum, Finset.mul_sum]
    refine (Equiv.sum_comp (Equiv.addRight (1 : ZMod q))
      (fun u ↦ χ (u - 1) * ZMod.stdAddChar (t * u))).symm.trans ?_
    apply Finset.sum_congr rfl
    intro x _
    simp only [Equiv.coe_addRight, add_sub_cancel_right, mul_add, mul_one,
      AddChar.mulShift_apply]
    rw [(ZMod.stdAddChar (N := q)).map_add_eq_mul (t * x) t]
    ring
  have hadd (t : ZMod q) :
      (∑ u : ZMod q, ZMod.stdAddChar (t * u)) = if t = 0 then (q : ℂ) else 0 := by
    simpa [mul_comm, ZMod.card] using AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar q)
  have hK (t : ZMod q) : quadraticModelKernel χ t =
      (if t = 0 then (q : ℂ) else 0) +
        ZMod.stdAddChar t * gaussSum χ (ZMod.stdAddChar.mulShift t) := by
    simp only [quadraticModelKernel, quadraticModelCoeff, add_mul, one_mul,
      Finset.sum_add_distrib, hshift, hadd]
  refine ⟨?_, ?_, ?_⟩
  · rw [hK, AddChar.mulShift_zero, gaussSum_one_right hχ₁]
    simp
  · intro t ht
    rw [hK, show (if t = 0 then (q : ℂ) else 0) = 0 by simp [ht], zero_add,
      show t = ((Units.mk0 t ht : (ZMod q)ˣ) : ZMod q) by rfl,
      gaussSum_mulShift_eq, quadratic_star hχ, hχ.inv]
    ring
  · have h := gaussSum_mul_gaussSum_eq_card hχ₁ (ZMod.isPrimitive_stdAddChar q)
    rw [← star_gaussSum_eq] at h
    change gaussSum χ ZMod.stdAddChar *
      (starRingEnd ℂ) (gaussSum χ ZMod.stdAddChar) = _ at h
    rw [Complex.mul_conj, ZMod.card] at h
    exact_mod_cast h

/-- The ratio map omits precisely `1`, and its domain omits precisely the pole. -/
def quadratic_ratio_equiv {F : Type*} [Field F] (a b : F) (hab : a ≠ b) :
    {x : F // x ≠ b} ≃ {w : F // w ≠ 1} where
  toFun x := ⟨(x.val - a) / (x.val - b), fun hw ↦ hab (by
    have hh := (div_eq_iff (sub_ne_zero.mpr x.property)).1 hw
    linear_combination -hh)⟩
  invFun w := ⟨(w.val * b - a) / (w.val - 1), fun hx ↦ hab (by
    have hh := (div_eq_iff (sub_ne_zero.mpr w.property)).1 hx
    linear_combination -hh)⟩
  left_inv x := by
    apply Subtype.ext
    have hx : x.val - b ≠ 0 := sub_ne_zero.mpr x.property
    have hy : (x.val - a) / (x.val - b) - 1 ≠ 0 := by
      intro h
      have hh := (div_eq_iff hx).1 (sub_eq_zero.mp h)
      apply hab
      linear_combination -hh
    change (((x.val - a) / (x.val - b)) * b - a) /
      ((x.val - a) / (x.val - b) - 1) = x.val
    apply (div_eq_iff hy).2
    field_simp
    ring
  right_inv w := by
    apply Subtype.ext
    have hw : w.val - 1 ≠ 0 := sub_ne_zero.mpr w.property
    have hy : (w.val * b - a) / (w.val - 1) - b ≠ 0 := by
      intro h
      have hh := (div_eq_iff hw).1 (sub_eq_zero.mp h)
      apply hab
      linear_combination -hh
    change ((w.val * b - a) / (w.val - 1) - a) /
      ((w.val * b - a) / (w.val - 1) - b) = w.val
    apply (div_eq_iff hy).2
    field_simp
    ring

private theorem add_translated_quadratic_sum {F : Type*} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ₁ : χ ≠ 1) (r : F) : (∑ x : F, χ (x - r)) = 0 := by
  simp_rw [sub_eq_add_neg]
  change (∑ x, χ ((Equiv.addRight (-r)) x)) = 0
  rw [Equiv.sum_comp (Equiv.addRight (-r)) (fun x ↦ χ x),
    MulChar.sum_eq_zero_of_ne_one hχ₁]

private theorem sum_ne_point {F : Type*} [Fintype F] [DecidableEq F]
    (f : F → ℂ) (a : F) :
    (∑ x : {x : F // x ≠ a}, f x.val) + f a = ∑ x : F, f x := by
  rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ a)]
  congr 1
  exact (Finset.sum_subtype (s := Finset.univ.erase a)
    (fun _ ↦ by simp) f).symm

/-- The character correlation is (q-1) at a repeated root and (-1) otherwise. -/
theorem quadratic_shifted_correlation (q : ℕ) [Fact q.Prime]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic) (hχ₁ : χ ≠ 1)
    (a b : ZMod q) :
    (∑ x : ZMod q, χ (x - a) * χ (x - b)) =
      if a = b then ((q - 1 : ℕ) : ℂ) else -1 := by
  by_cases hab : a = b
  · subst b
    simp only [ite_true]
    have hpoint (x : ZMod q) : χ x * χ x = (1 : DirichletCharacter ℂ q) x := by
      rw [← MulChar.mul_apply, ← pow_two, hχ.sq_eq_one]
    simp_rw [hpoint]
    simp_rw [sub_eq_add_neg]
    change (∑ x, (1 : DirichletCharacter ℂ q) ((Equiv.addRight (-a)) x)) = _
    rw [(Equiv.sum_comp (Equiv.addRight (-a)) (fun x ↦ (1 : DirichletCharacter ℂ q) x)),
      MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient,
      Nat.totient_prime (Fact.out : q.Prime)]
  · simp only [hab, ite_false]
    have hpoint (x : ZMod q) : χ (x - a) * χ (x - b) = χ ((x - a) / (x - b)) := by
      have hb := congrArg (fun ψ : DirichletCharacter ℂ q ↦ ψ (x - b)) hχ.inv
      change χ⁻¹ (x - b) = χ (x - b) at hb
      rw [← hb, MulChar.inv_apply', ← map_mul, ← div_eq_mul_inv]
    simp_rw [hpoint]
    have hs := sum_ne_point (fun x : ZMod q ↦ χ ((x - a) / (x - b))) b
    simp only [sub_self, div_zero, MulChar.map_zero, add_zero] at hs
    rw [← hs, Fintype.sum_equiv (quadratic_ratio_equiv a b hab)
      (fun x ↦ χ ((x.val - a) / (x.val - b))) (fun x ↦ χ x.val) (fun _ ↦ rfl)]
    have h := sum_ne_point (fun x : ZMod q ↦ χ x) 1
    rw [map_one, MulChar.sum_eq_zero_of_ne_one hχ₁] at h
    linear_combination h

/-- For unit columns the affine congruence has an exceptional value exactly at (r=b_1-b_2). -/
theorem quadratic_model_incidence (q : ℕ) [Fact q.Prime] (hq : q % 4 = 1)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic) (hχ₁ : χ ≠ 1)
    (b₁ b₂ : (ZMod q)ˣ) (r : ZMod q) :
    (∑ u : ZMod q, quadraticModelCoeff χ u *
      star (quadraticModelCoeff χ (((b₁ : ZMod q) * u - r) / (b₂ : ZMod q)))) =
      (q : ℂ) + χ ((b₁ : ZMod q) / (b₂ : ZMod q)) *
        (if r = (b₁ : ZMod q) - (b₂ : ZMod q) then ((q - 1 : ℕ) : ℂ) else -1) := by
  have hodd : q ≠ 2 := by omega
  let c : ZMod q := (r + (b₂ : ZMod q)) / (b₁ : ZMod q)
  let d : ZMod q := (b₁ : ZMod q) / (b₂ : ZMod q)
  have hc (u : ZMod q) :
      ((b₁ : ZMod q) * u - r) / (b₂ : ZMod q) - 1 = d * (u - c) := by
    dsimp [c, d]
    field_simp [b₁.ne_zero, b₂.ne_zero]
    ring
  have hroot : 1 = c ↔ r = (b₁ : ZMod q) - (b₂ : ZMod q) := by
    dsimp [c]
    rw [eq_comm, div_eq_iff b₁.ne_zero, one_mul]
    exact eq_sub_iff_add_eq.symm
  simp only [quadraticModelCoeff, star_add, star_one, hc]
  have hstar (u : ZMod q) : star (χ (d * (u - c))) = χ d * χ (u - c) := by
    rw [quadratic_star hχ, map_mul]
  simp_rw [hstar]
  have hexpand (u : ZMod q) :
      (1 + χ (u - 1)) * (1 + χ d * χ (u - c)) =
        (1 + χ (u - 1)) + (χ d * χ (u - c) + χ d * (χ (u - 1) * χ (u - c))) := by
    ring
  simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum,
    add_translated_quadratic_sum hχ₁, mul_zero, add_zero, zero_add,
    quadratic_shifted_correlation q χ hχ hχ₁, hroot, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  rfl

/-- The same resonance written as the original two-variable congruence sum. -/
theorem quadratic_model_incidence_congruence (q : ℕ) [Fact q.Prime] (hq : q % 4 = 1)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic) (hχ₁ : χ ≠ 1)
    (b₁ b₂ : (ZMod q)ˣ) (r : ZMod q) :
    (∑ u : ZMod q, ∑ v : ZMod q,
      if (b₁ : ZMod q)*u - (b₂ : ZMod q)*v = r then
        quadraticModelCoeff χ u * star (quadraticModelCoeff χ v) else 0) =
      (q : ℂ) + χ ((b₁ : ZMod q) / (b₂ : ZMod q)) *
        (if r = (b₁ : ZMod q) - (b₂ : ZMod q) then ((q - 1 : ℕ) : ℂ) else -1) := by
  rw [← quadratic_model_incidence q hq χ hχ hχ₁ b₁ b₂ r]
  apply Finset.sum_congr rfl
  intro u _
  have hh (v : ZMod q) :
      (b₁ : ZMod q)*u - (b₂ : ZMod q)*v = r ↔
        v = ((b₁ : ZMod q)*u-r)/(b₂ : ZMod q) := by
    rw [eq_div_iff b₂.ne_zero]
    constructor <;> intro h <;> linear_combination -h
  simp_rw [hh, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem quadratic_model_kernel_normSq (q : ℕ) [Fact q.Prime] (hq : q % 4 = 1)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic) (hχ₁ : χ ≠ 1)
    (t : ZMod q) (ht : t ≠ 0) :
    Complex.normSq (quadraticModelKernel χ t) = (q : ℝ) := by
  have h := quadratic_model_transform q hq χ hχ hχ₁
  have hunit : Complex.normSq (ZMod.stdAddChar t) = 1 := by
    rw [ZMod.stdAddChar_apply, ← Complex.sq_norm]
    simp
  have hval : Complex.normSq (χ t) = 1 := by
    rcases hχ t with hz | hp | hn
    · exact False.elim ((MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr ht)) hz)
    · simp [hp]
    · simp [hn]
  rw [h.2.1 t ht, quadratic_star hχ,
    Complex.normSq_mul, Complex.normSq_mul, hunit, hval, h.2.2, one_mul, one_mul]

/-- The phase has real part at least (1/2) on the explicit short window. -/
theorem quadratic_model_short_phase (q n : ℕ) [NeZero q]
    (hlo : (q : ℝ) ≤ n) (hhi : (n : ℝ) ≤ (101/100 : ℝ)^2 * q) :
    (1/2 : ℝ) ≤ (ZMod.stdAddChar (n : ZMod q)).re := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let x : ℝ := 2 * Real.pi * ((n : ℝ) / q - 1)
  have h0 : 0 ≤ (n : ℝ) / q - 1 := by
    rw [sub_nonneg, le_div_iff₀ hq, one_mul]
    exact hlo
  have h1 : (n : ℝ) / q - 1 ≤ (201/10000 : ℝ) := by
    have h := (div_le_iff₀ hq).2 hhi
    linarith
  have hx0 : 0 ≤ x := mul_nonneg (by positivity) h0
  have hx1 : x ≤ 1 := by
    dsimp [x]
    have h := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * Real.pi by positivity)
    have hπ := Real.pi_lt_four
    linarith
  have harg :
      (2 : ℂ) * Real.pi * Complex.I * ((n : ℤ) : ℂ) / (q : ℂ) =
        (x : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
    dsimp [x]
    push_cast
    ring
  rw [← Int.cast_natCast n, ZMod.stdAddChar_coe, harg, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, Complex.cos_ofReal_re, Complex.sin_ofReal_im,
    neg_zero, add_zero]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := x)
  nlinarith

/-- The unnormalized multiplicative transform used in the twist average. -/
def multiplicativeTransform {q : ℕ} [Fact q.Prime] (f : (ZMod q)ˣ → ℂ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ t, f t * star (χ (t : ZMod q))

theorem unit_character_card (q : ℕ) [Fact q.Prime] :
    Fintype.card (ZMod q)ˣ = q - 1 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : q.Prime)]

private theorem unit_character_sum {q : ℕ} [Fact q.Prime] (χ : DirichletCharacter ℂ q) :
    (∑ t : (ZMod q)ˣ, χ (t : ZMod q)) = ∑ t : ZMod q, χ t := by
  have h := sum_ne_point (fun x : ZMod q ↦ χ x) 0
  simpa [MulChar.map_zero, add_zero] using
    (Equiv.sum_comp unitsEquivNeZero (fun x : {x : ZMod q // x ≠ 0} ↦ χ x.val)).trans
      (by simpa [MulChar.map_zero] using h)

/-- Orthogonality when the summation variable ranges over units. -/
theorem multiplicative_unit_orthogonality (q : ℕ) [Fact q.Prime]
    (χ ψ : DirichletCharacter ℂ q) :
    (∑ t : (ZMod q)ˣ, χ (t : ZMod q) * star (ψ (t : ZMod q))) =
      if χ = ψ then ((q - 1 : ℕ) : ℂ) else 0 := by
  classical
  simp_rw [MulChar.star_apply', ← MulChar.mul_apply]
  rw [unit_character_sum]
  by_cases h : χ = ψ
  · subst ψ
    rw [mul_inv_cancel, MulChar.sum_one_eq_card_units,
      unit_character_card]
    simp
  · rw [MulChar.sum_eq_zero_of_ne_one (fun hh ↦ h (mul_inv_eq_one.mp hh))]
    simp [h]

private theorem unit_count_ne_zero (q : ℕ) [Fact q.Prime] :
    ((q - 1 : ℕ) : ℂ) ≠ 0 := by
  exact_mod_cast Nat.sub_ne_zero_of_lt (Fact.out : q.Prime).one_lt

theorem multiplicative_inversion (q : ℕ) [Fact q.Prime]
    (f : (ZMod q)ˣ → ℂ) (h : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q,
      multiplicativeTransform f χ * χ (h : ZMod q)) =
      ((q - 1 : ℕ) : ℂ) * f h := by
  classical
  unfold multiplicativeTransform
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ t : (ZMod q)ˣ, f t *
        ∑ χ : DirichletCharacter ℂ q, χ (h : ZMod q) * star (χ (t : ZMod q)) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_congr rfl (fun _ _ ↦ by ring))
    _ = _ := by
      simp_rw [multiplicative_character_orthogonality, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq' _ h]
      simp [mul_comm]

theorem multiplicative_gauss_unit (q : ℕ) [Fact q.Prime]
    (χ : DirichletCharacter ℂ q) (a : (ZMod q)ˣ) :
    Complex.normSq (χ (a : ZMod q)) = 1 := by
  apply Complex.ofReal_injective
  change ((Complex.normSq (χ (a : ZMod q)) : ℝ) : ℂ) = 1
  rw [← Complex.mul_conj]
  change χ (a : ZMod q) * star (χ (a : ZMod q)) = 1
  rw [unit_character_conj, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]

/-- Formula (4.6) for a finite row map into the unit group. -/
theorem twist_parseval (q : ℕ) [Fact q.Prime] {A : Type*} [Fintype A]
    (row : A → (ZMod q)ˣ) (w : A → ℂ) (P : (ZMod q)ˣ → ℂ)
    (b : (ZMod q)ˣ) :
    (∑ h : (ZMod q)ˣ, Complex.normSq (∑ a, w a * P (h * b * row a))) /
        ((q - 1 : ℕ) : ℝ) =
      (∑ χ : DirichletCharacter ℂ q,
        Complex.normSq (∑ a, w a * χ (row a : ZMod q)) *
          Complex.normSq (multiplicativeTransform P χ)) /
        (((q - 1 : ℕ) : ℝ) ^ 2) := by
  classical
  let N : ℝ := (q - 1 : ℕ)
  have hN : (N : ℂ) ≠ 0 := by simpa [N] using unit_count_ne_zero q
  have hN' : N ≠ 0 := fun h ↦ hN (by simp [h])
  let U (χ : DirichletCharacter ℂ q) : ℂ := ∑ a, w a * χ (row a : ZMod q)
  let B (χ : DirichletCharacter ℂ q) : ℂ :=
    χ (b : ZMod q) * U χ * multiplicativeTransform P χ / (N : ℂ)
  have hx (h : (ZMod q)ˣ) :
      (∑ a, w a * P (h * b * row a)) =
        ∑ χ : DirichletCharacter ℂ q, B χ * χ (h : ZMod q) := by
    have hp (t : (ZMod q)ˣ) :
        P t = (∑ χ : DirichletCharacter ℂ q,
          multiplicativeTransform P χ * χ (t : ZMod q)) / (N : ℂ) :=
      (eq_div_iff hN).2 (by
        rw [mul_comm, multiplicative_inversion]
        norm_cast)
    simp_rw [hp, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro χ _
    dsimp [B, U]
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, map_mul]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  have hc (i j : DirichletCharacter ℂ q) :
      (∑ h : (ZMod q)ˣ, i (h : ZMod q) * star (j (h : ZMod q))) =
        if i = j then (N : ℂ) else 0 := by
    by_cases e : i = j <;> simpa [N, e] using multiplicative_unit_orthogonality q i j
  have hy := transform_energy (fun (h : (ZMod q)ˣ) χ ↦ χ (h : ZMod q)) N B hc
  simp_rw [hx]
  change _ / N = _ / N ^ 2
  rw [hy]
  have hB (χ : DirichletCharacter ℂ q) :
      Complex.normSq (B χ) = Complex.normSq (U χ) *
        Complex.normSq (multiplicativeTransform P χ) / N^2 := by
    simp [B, Complex.normSq_mul, multiplicative_gauss_unit,
      Complex.normSq_ofReal, pow_two]
  simp_rw [hB, ← Finset.sum_div]
  field_simp
  rfl

/-- The principal coefficient's Fourier correlation, in unnormalized form. -/
theorem principal_correlation_fourier (q : ℕ) [Fact q.Prime]
    (J : (ZMod q)ˣ → ℂ) (z : (ZMod q)ˣ) :
    ((q - 1 : ℕ) : ℂ) * (∑ t, J t * star (J (z * t))) =
      ∑ χ : DirichletCharacter ℂ q,
        (Complex.normSq (multiplicativeTransform J χ) : ℂ) * star (χ (z : ZMod q)) := by
  classical
  have hh (χ : DirichletCharacter ℂ q) :
      multiplicativeTransform (fun t ↦ J (z * t)) χ =
        χ (z : ZMod q) * multiplicativeTransform J χ := by
    unfold multiplicativeTransform
    rw [Finset.mul_sum]
    refine (Equiv.sum_comp (Equiv.mulLeft z⁻¹)
      (fun t ↦ J (z * t) * star (χ (t : ZMod q)))).symm.trans ?_
    apply Finset.sum_congr rfl
    intro t _
    change J (z * (z⁻¹ * t)) * star (χ ((z⁻¹ * t : (ZMod q)ˣ) : ZMod q)) =
      χ (z : ZMod q) * (J t * star (χ (t : ZMod q)))
    rw [← mul_assoc, mul_inv_cancel, one_mul, Units.val_mul, map_mul, star_mul,
      unit_character_conj χ z⁻¹, inv_inv]
    ring
  have horth (a b : (ZMod q)ˣ) :
      (∑ χ : DirichletCharacter ℂ q, star (χ (a : ZMod q)) *
        star (star (χ (b : ZMod q)))) = if a = b then (((q - 1 : ℕ) : ℂ)) else 0 := by
    simpa [mul_comm] using multiplicative_character_orthogonality q a b
  have hv := transform_cross
    (fun (χ : DirichletCharacter ℂ q) (t : (ZMod q)ˣ) ↦ star (χ (t : ZMod q)))
    (((q - 1 : ℕ) : ℂ))
    J (fun t ↦ J (z * t)) horth
  change (∑ χ, multiplicativeTransform J χ *
    star (multiplicativeTransform (fun t ↦ J (z * t)) χ)) = _ at hv
  rw [← hv]
  apply Finset.sum_congr rfl
  intro χ _
  rw [hh, star_mul, ← mul_assoc]
  change multiplicativeTransform J χ * (starRingEnd ℂ) (multiplicativeTransform J χ) *
    star (χ (z : ZMod q)) = _
  rw [Complex.mul_conj]

/-- The square budget of the correlation reduces exactly to the fourth character moment. -/
theorem principal_correlation_energy (q : ℕ) [Fact q.Prime]
    (J : (ZMod q)ˣ → ℂ) :
    ((q - 1 : ℕ) : ℝ) * (∑ z : (ZMod q)ˣ,
      Complex.normSq (∑ t, J t * star (J (z * t)))) =
      ∑ χ : DirichletCharacter ℂ q, Complex.normSq (multiplicativeTransform J χ)^2 := by
  classical
  let N : ℝ := (q - 1 : ℕ)
  have hn : N ≠ 0 := by
    dsimp [N]
    exact_mod_cast Nat.sub_ne_zero_of_lt (Fact.out : q.Prime).one_lt
  have horth (χ ψ : DirichletCharacter ℂ q) :
      (∑ z : (ZMod q)ˣ, star (χ (z : ZMod q)) * star (star (ψ (z : ZMod q)))) =
        if χ = ψ then (N : ℂ) else 0 := by
    by_cases h : χ = ψ <;>
      simpa [N, h, eq_comm, mul_comm] using multiplicative_unit_orthogonality q ψ χ
  have he := transform_energy (fun (z : (ZMod q)ˣ) χ ↦ star (χ (z : ZMod q))) N
    (fun χ ↦ (Complex.normSq (multiplicativeTransform J χ) : ℂ)) horth
  have hp (z : (ZMod q)ˣ) : (∑ χ : DirichletCharacter ℂ q,
      (Complex.normSq (multiplicativeTransform J χ) : ℂ) * star (χ (z : ZMod q))) =
        (N : ℂ) * ∑ t, J t * star (J (z * t)) := by
    simpa [N] using (principal_correlation_fourier q J z).symm
  simp_rw [hp, Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum, ← pow_two] at he
  change N * _ = _
  exact mul_left_cancel₀ hn (by linear_combination he)

/-- The weighted Ramanujan term, with the finite divisor cutoff displayed. -/
def ramanujanDivisorTerm (n d : ℕ) : ℂ :=
  ∑ x ∈ d.divisorsAntidiagonal,
    if x.1 ∣ n then (x.1 : ℂ) * (ArithmeticFunction.moebius x.2 : ℂ) else 0

private theorem range_to_zmod_sum (d : ℕ) [NeZero d] (f : ZMod d → ℂ) :
    (∑ j ∈ Finset.range d, f (j : ZMod d)) = ∑ x : ZMod d, f x := by
  refine Finset.sum_bij' (fun j _ ↦ (j : ZMod d)) (fun x _ ↦ x.val)
    (fun _ _ ↦ Finset.mem_univ _) (fun x _ ↦ Finset.mem_range.2 (ZMod.val_lt x))
    (fun j hj ↦ ZMod.val_natCast_of_lt (Finset.mem_range.1 hj))
    (fun x _ ↦ ZMod.natCast_zmod_val x) (fun _ _ ↦ rfl)

private theorem multiples_character_sum (m l n : ℕ) [NeZero m] [NeZero l] [NeZero (m*l)] :
    (∑ j ∈ Finset.range (m * l),
      if m ∣ j then ZMod.stdAddChar ((j * n : ℕ) : ZMod (m * l)) else 0) =
      if l ∣ n then (l : ℂ) else 0 := by
  classical
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have hphase (j : ℕ) :
      ZMod.stdAddChar ((m * j * n : ℕ) : ZMod (m * l)) =
        ZMod.stdAddChar ((j * n : ℕ) : ZMod l) := by
    calc
      _ = Complex.exp (2 * Real.pi * Complex.I * ((m * j * n : ℕ) : ℂ) / (m * l : ℕ)) := by
        simpa only [Int.cast_natCast] using ZMod.stdAddChar_coe (N := m*l) (m*j*n : ℕ)
      _ = Complex.exp (2 * Real.pi * Complex.I * ((j * n : ℕ) : ℂ) / l) := by
        congr 1
        push_cast
        field_simp [Nat.cast_ne_zero.mpr (NeZero.ne m), Nat.cast_ne_zero.mpr (NeZero.ne l)]
      _ = _ := by
        symm
        simpa only [Int.cast_natCast] using ZMod.stdAddChar_coe (N := l) (j*n : ℕ)
  rw [← Finset.sum_filter]
  calc
    _ = ∑ j ∈ Finset.range l, ZMod.stdAddChar ((j * n : ℕ) : ZMod l) := by
      symm
      refine Finset.sum_bij' (fun j _ ↦ m * j) (fun j _ ↦ j / m) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2
          (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.1 hj) hm), dvd_mul_right _ _⟩
      · intro j hj
        exact Finset.mem_range.2 ((Nat.div_lt_iff_lt_mul hm).2 (by
          simpa [mul_comm] using Finset.mem_range.1 (Finset.mem_filter.1 hj).1))
      · intro j _
        exact Nat.mul_div_cancel_left _ hm
      · intro j hj
        simpa [mul_comm] using Nat.div_mul_cancel (Finset.mem_filter.1 hj).2
      · intro j _
        exact (hphase j).symm
    _ = _ := by
      simp_rw [Nat.cast_mul]
      rw [range_to_zmod_sum l (fun x ↦ ZMod.stdAddChar (x * (n : ZMod l)))]
      simpa [ZMod.natCast_eq_zero_iff, ZMod.card] using
        AddChar.sum_mulShift (n : ZMod l) (ZMod.isPrimitive_stdAddChar l)

private theorem moebius_divisors_sum (d : ℕ) :
    (∑ m ∈ d.divisors, (ArithmeticFunction.moebius m : ℂ)) =
      if d = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f d)
    ArithmeticFunction.moebius_mul_coe_zeta
  change (_ * _ : ArithmeticFunction ℤ) d = _ at h
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  by_cases he : d = 1 <;> exact_mod_cast h.trans (by simp [he])

/-- Möbius expansion of the reduced-residue character sum into the Ramanujan divisor formula. -/
theorem ramanujan_divisor_expansion (d n : ℕ) [NeZero d] :
    (∑ j ∈ Finset.range d, if Nat.Coprime j d then
      ZMod.stdAddChar ((j * n : ℕ) : ZMod d) else 0) = ramanujanDivisorTerm n d := by
  classical
  have hg (j : ℕ) :
      d.divisors.filter (fun m ↦ m ∣ j) = (j.gcd d).divisors := by
    ext m
    have hd : d ≠ 0 := NeZero.ne d
    have hgd : j.gcd d ≠ 0 := Nat.gcd_ne_zero_right hd
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨fun h ↦ ⟨Nat.dvd_gcd h.2 h.1.1, hgd⟩,
      fun h ↦ ⟨⟨Nat.dvd_trans h.1 (Nat.gcd_dvd_right j d), hd⟩,
        Nat.dvd_trans h.1 (Nat.gcd_dvd_left j d)⟩⟩
  have hp (m : ℕ) (hm : m ∈ d.divisors) :
      (∑ j ∈ Finset.range d, if m ∣ j then
        ZMod.stdAddChar ((j * n : ℕ) : ZMod d) else 0) =
        if d/m ∣ n then ((d/m : ℕ) : ℂ) else 0 := by
    obtain ⟨hmd, hdn⟩ := Nat.mem_divisors.mp hm
    obtain ⟨l, rfl⟩ := hmd
    have : NeZero m := ⟨left_ne_zero_of_mul hdn⟩
    have : NeZero l := ⟨right_ne_zero_of_mul hdn⟩
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne m))]
    exact multiples_character_sum m l n
  calc
    _ = ∑ j ∈ Finset.range d, ZMod.stdAddChar ((j * n : ℕ) : ZMod d) *
        ∑ m ∈ d.divisors, if m ∣ j then (ArithmeticFunction.moebius m : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter, hg, moebius_divisors_sum]
      by_cases h : Nat.Coprime j d <;>
        simp [h, show Nat.Coprime j d ↔ Nat.gcd j d = 1 from Iff.rfl]
    _ = ∑ m ∈ d.divisors, ∑ j ∈ Finset.range d,
        ZMod.stdAddChar ((j * n : ℕ) : ZMod d) *
          (if m ∣ j then (ArithmeticFunction.moebius m : ℂ) else 0) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ m ∈ d.divisors, (ArithmeticFunction.moebius m : ℂ) *
        (if d/m ∣ n then ((d/m : ℕ) : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [← hp m hm, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ ↦ by by_cases h : m ∣ j <;> simp [h, mul_comm])
    _ = _ := by
      rw [ramanujanDivisorTerm, Nat.sum_divisorsAntidiagonal'
        (fun x y ↦ if x ∣ n then (x : ℂ) * (ArithmeticFunction.moebius y : ℂ) else 0)]
      apply Finset.sum_congr rfl
      intro m _
      by_cases h : d / m ∣ n <;> simp [h, mul_comm]

def majorArcDivisorWeight (a : ℕ → ℂ) (R m : ℕ) : ℂ :=
  ∑ l ∈ Finset.range (R + 1),
    if 0 < m * l ∧ m * l ≤ R then (ArithmeticFunction.moebius l : ℂ) / l * a (m * l) else 0

/-- Reindex (d=mell) in the Ramanujan–Möbius sum. The support cutoff is finite. -/
theorem ramanujan_mobius_rearrange (n R : ℕ) (a : ℕ → ℂ) :
    (∑ d ∈ Finset.range (R + 1), a d / d * ramanujanDivisorTerm n d) =
      ∑ m ∈ Finset.range (R + 1), if m ∣ n then majorArcDivisorWeight a R m else 0 := by
  classical
  let box := (Finset.range (R + 1)).product (Finset.range (R + 1))
  let f : ℕ × ℕ → ℂ := fun x ↦
    if x.1 ∣ n then (ArithmeticFunction.moebius x.2 : ℂ) / x.2 * a (x.1 * x.2) else 0
  let g : ℕ × ℕ → ℕ := fun x ↦ x.1 * x.2
  let s := box.filter (fun x ↦ 0 < g x ∧ g x ≤ R)
  have hm : ∀ x ∈ s, g x ∈ Finset.range (R + 1) := by
    intro x hx
    exact Finset.mem_range.2 (Nat.lt_succ_of_le ((Finset.mem_filter.1 hx).2.2))
  have hfiber (d : ℕ) (hd : d ∈ Finset.range (R + 1)) :
      s.filter (fun x ↦ g x = d) = d.divisorsAntidiagonal := by
    apply Finset.ext
    intro x
    simp only [s, g, Finset.mem_filter, Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨⟨_, hp, _⟩, he⟩
      exact ⟨he, he ▸ Nat.ne_of_gt hp⟩
    · rintro ⟨he, hn⟩
      have hprod : x.1 * x.2 ≠ 0 := fun h ↦ hn (he.symm.trans h)
      have hm₁ : x.1 ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ⟨x.2, he.symm⟩
      have hm₂ : x.2 ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
        ⟨x.1, by rw [mul_comm]; exact he.symm⟩
      exact ⟨⟨Finset.mem_product.2 ⟨
          Finset.mem_range.2 (lt_of_le_of_lt hm₁ (Finset.mem_range.1 hd)),
          Finset.mem_range.2 (lt_of_le_of_lt hm₂ (Finset.mem_range.1 hd))⟩, Nat.pos_of_ne_zero hprod,
        he.symm ▸ Nat.le_of_lt_succ (Finset.mem_range.1 hd)⟩, he⟩
  calc
    _ = ∑ d ∈ Finset.range (R + 1), ∑ x ∈ s.filter (fun x ↦ g x = d), f x := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [hfiber d hd, ramanujanDivisorTerm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨he, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hp : x.1 * x.2 ≠ 0 := fun h ↦ hn (he.symm.trans h)
      have h₁ : x.1 ≠ 0 := left_ne_zero_of_mul hp
      have h₂ : x.2 ≠ 0 := right_ne_zero_of_mul hp
      dsimp [f]
      by_cases hh : x.1 ∣ n
      · simp only [hh, ite_true, ← he, Nat.cast_mul]
        field_simp [Nat.cast_ne_zero.mpr h₁, Nat.cast_ne_zero.mpr h₂]
      · simp [hh]
    _ = ∑ x ∈ s, f x := Finset.sum_fiberwise_of_maps_to hm f
    _ = _ := by
      rw [Finset.sum_filter]
      refine (Finset.sum_product (Finset.range (R + 1)) (Finset.range (R + 1))
        (fun x ↦ if 0 < g x ∧ g x ≤ R then f x else 0)).trans ?_
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : m ∣ n <;> simp [f, g, hm, majorArcDivisorWeight]

/-- Coefficient of a finite additive kernel at a specified residue. -/
def additiveCoefficient {q : ℕ} [NeZero q] (K : ZMod q → ℂ) (u : ZMod q) : ℂ :=
  (∑ t : ZMod q, K t * star (ZMod.stdAddChar (t * u))) / q

theorem additive_coefficient_product (q : ℕ) [NeZero q] {I : Type*}
    (s : Finset I) (p : I → ZMod q) (W : I → ℂ) (u : ZMod q) :
    additiveCoefficient (fun t ↦ ∑ i ∈ s, W i * ZMod.stdAddChar (t * p i)) u =
      ∑ i ∈ s, if p i = u then W i else 0 := by
  classical
  unfold additiveCoefficient
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hh (i : I) :
      (∑ t : ZMod q, W i * ZMod.stdAddChar (t * p i) *
        star (ZMod.stdAddChar (t * u))) =
        q * (if p i = u then W i else 0) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, additive_character_orthogonality]
    by_cases he : p i = u <;> simp [he, mul_comm]
  simp_rw [hh, ← Finset.mul_sum]
  have hn : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  exact mul_div_cancel_left₀ _ hn

/-- Transfer the supplied Poisson coefficient (2.8) to the local divisor expression (2.9). -/
theorem local_divisor_coeff (q : ℕ) [NeZero q] (R L : ℕ) (a ρ : ℕ → ℂ)
    (W : ℕ × ℕ → ℂ) (Kmaj : ZMod q → ℂ) (u : ZMod q)
    (h_poisson : additiveCoefficient Kmaj u =
      ∑ n ∈ (Finset.Icc 1 L).filter (fun n : ℕ ↦ (n : ZMod q) = u),
        ρ n * ∑ d ∈ Finset.range (R + 1), a d / d * ramanujanDivisorTerm n d) :
    additiveCoefficient (fun t ↦
      (∑ n ∈ Finset.Icc 1 L, ∑ x ∈ n.divisorsAntidiagonal,
        W x * ZMod.stdAddChar (t * (n : ZMod q))) - Kmaj t) u =
      ∑ n ∈ (Finset.Icc 1 L).filter (fun n : ℕ ↦ (n : ZMod q) = u),
        ((∑ x ∈ n.divisorsAntidiagonal, W x) -
          ρ n * ∑ m ∈ Finset.range (R + 1),
            if m ∣ n then majorArcDivisorWeight a R m else 0) := by
  classical
  have hl (K₁ K₂ : ZMod q → ℂ) :
      additiveCoefficient (fun t ↦ K₁ t - K₂ t) u =
        additiveCoefficient K₁ u - additiveCoefficient K₂ u := by
    simp only [additiveCoefficient, sub_mul, Finset.sum_sub_distrib, sub_div]
  rw [hl, h_poisson, Finset.sum_sub_distrib]
  simp_rw [ramanujan_mobius_rearrange, sub_left_inj]
  have h := additive_coefficient_product q (Finset.Icc 1 L)
    (fun n ↦ (n : ZMod q)) (fun n ↦ ∑ x ∈ n.divisorsAntidiagonal, W x) u
  simpa only [Finset.sum_filter, Finset.sum_mul] using h


/-- The quadratic model on the short rectangle has a fourth moment of scale
`q² · |A|² · |B|²`. The window and unit conditions are stated on the integer samples. -/
theorem quadratic_model_fourth_lower (q : ℕ) [Fact q.Prime] (hq : q % 4 = 1)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic) (hχ₁ : χ ≠ 1)
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (a : A → ℕ) (b : B → ℕ)
    (ha : ∀ i, (a i : ZMod q) ≠ 0) (hb : ∀ j, (b j : ZMod q) ≠ 0)
    (hlo : ∀ i j, (q : ℝ) ≤ (a i * b j : ℕ))
    (hhi : ∀ i j, ((a i * b j : ℕ) : ℝ) ≤ (101/100 : ℝ)^2 * q) :
    (q : ℝ)^2 / 16 * ((Fintype.card A : ℝ) * Fintype.card B)^2 ≤
      fourthMoment (fun i j ↦ quadraticModelKernel χ ((a i * b j : ℕ) : ZMod q) : Matrix A B ℂ) := by
  classical
  let M : Matrix A B ℂ :=
    fun i j ↦ quadraticModelKernel χ ((a i * b j : ℕ) : ZMod q)
  let x (i : A) : ℂ := χ (a i : ZMod q)
  let y (j : B) : ℂ := χ (b j : ZMod q)
  let τ := gaussSum χ ZMod.stdAddChar
  let E := ∑ i : A, ∑ j : B, ZMod.stdAddChar ((a i * b j : ℕ) : ZMod q)
  have hspec := quadratic_model_transform q hq χ hχ hχ₁
  have hnorm (t : ZMod q) (ht : t ≠ 0) : Complex.normSq (χ t) = 1 := by
    rcases hχ t with h | h | h
    · exact False.elim ((MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr ht)) h)
    · simp [h]
    · simp [h]
  have hsq (t : ZMod q) (ht : t ≠ 0) : χ t * χ t = 1 := by
    rw [← MulChar.mul_apply, ← pow_two, hχ.sq_eq_one,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr ht)]
  have hbil : bilinearValue M x y = τ * E := by
    unfold E
    simp only [bilinearValue, dotProduct, Matrix.mulVec, Pi.star_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [M, x, y, τ]
    have hxstar : (starRingEnd ℂ) (χ (a i : ZMod q)) = χ (a i : ZMod q) :=
      quadratic_star hχ _
    rw [Nat.cast_mul, hspec.2.1 _ (mul_ne_zero (ha i) (hb j)),
      quadratic_star hχ, hxstar, map_mul χ (a i : ZMod q) (b j : ZMod q)]
    calc
      _ = (χ (a i : ZMod q) * χ (a i : ZMod q)) *
          (χ (b j : ZMod q) * χ (b j : ZMod q)) *
          (gaussSum χ ZMod.stdAddChar *
            ZMod.stdAddChar ((a i : ZMod q) * (b j : ZMod q))) := by ring
      _ = _ := by rw [hsq _ (ha i), hsq _ (hb j), one_mul, one_mul]
  have hre : (Fintype.card A : ℝ) * Fintype.card B / 2 ≤ E.re := by
    have hpoint (i : A) (j : B) := quadratic_model_short_phase q (a i * b j)
      (hlo i j) (hhi i j)
    have hs : (∑ i : A, ∑ j : B, (1/2 : ℝ)) ≤
        ∑ i : A, ∑ j : B, (ZMod.stdAddChar ((a i * b j : ℕ) : ZMod q)).re :=
      Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ hpoint i j))
    simpa [E, Complex.re_sum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_assoc] using hs
  have hE := hre.trans (Complex.re_le_norm E)
  have hfourth := bilinear_fourth_le M x y
  have hnormτ : ‖τ‖ ^ 4 = (q : ℝ)^2 := by
    have h := hspec.2.2
    change Complex.normSq τ = (q : ℝ) at h
    rw [Complex.normSq_eq_norm_sq] at h
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, h]
  rw [hbil, norm_mul, mul_pow, hnormτ] at hfourth
  simp only [x, y, hnorm _ (ha _), hnorm _ (hb _),
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one] at hfourth
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤
    (Fintype.card A : ℝ) * Fintype.card B / 2) hE 4
  have hc : 0 < (Fintype.card A : ℝ)^2 * (Fintype.card B : ℝ)^2 := by positivity
  apply (le_of_mul_le_mul_left _ hc)
  calc
    _ = (q : ℝ)^2 * (((Fintype.card A : ℝ) * Fintype.card B / 2)^4) := by ring
    _ ≤ (q : ℝ)^2 * ‖E‖^4 := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    _ ≤ _ := hfourth

/-- A rectangular window with at least (cH) samples in each direction gives a (q^4) spike. -/
theorem quadratic_model_fourth_lower_scale (q : ℕ) [Fact q.Prime] (hq : q % 4 = 1)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic) (hχ₁ : χ ≠ 1)
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (H c : ℝ) (hH : 0 ≤ H) (hHq : H^2 = (q : ℝ)) (hc : 0 ≤ c)
    (hA : c * H ≤ Fintype.card A) (hB : c * H ≤ Fintype.card B)
    (a : A → ℕ) (b : B → ℕ)
    (ha : ∀ i, (a i : ZMod q) ≠ 0) (hb : ∀ j, (b j : ZMod q) ≠ 0)
    (hlo : ∀ i j, (q : ℝ) ≤ (a i * b j : ℕ))
    (hhi : ∀ i j, ((a i * b j : ℕ) : ℝ) ≤ (101/100 : ℝ)^2 * q) :
    c^4 / 16 * (q : ℝ)^4 ≤
      fourthMoment (fun i j ↦ quadraticModelKernel χ ((a i * b j : ℕ) : ZMod q) : Matrix A B ℂ) := by
  have h := quadratic_model_fourth_lower q hq χ hχ hχ₁ a b ha hb hlo hhi
  have h1 : (c*H)*(c*H) ≤ (Fintype.card A : ℝ) * Fintype.card B :=
    mul_le_mul hA hB (mul_nonneg hc hH) (Nat.cast_nonneg _)
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  calc
    _ = (q : ℝ)^2 / 16 * (((c*H)*(c*H))^2) := by rw [← hHq]; ring
    _ ≤ (q : ℝ)^2 / 16 * ((Fintype.card A : ℝ) * Fintype.card B)^2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ _ := h

/-- The integer samples of the initial short window. -/
def quadraticModelWindow (H : ℝ) : Finset ℕ :=
  Finset.Icc ⌈H⌉₊ ⌊(101/100 : ℝ) * H⌋₊

theorem quadratic_model_window_card (H : ℝ) (hH : 200 ≤ H) :
    H / 200 ≤ ((quadraticModelWindow H).card : ℝ) := by
  have hceil := Nat.ceil_lt_add_one (a := H) (by linarith)
  have hfloor := Nat.lt_floor_add_one ((101/100 : ℝ) * H)
  have hsub : ⌈H⌉₊ ≤ ⌊(101/100 : ℝ) * H⌋₊ + 1 := by
    apply Nat.ceil_le.2
    push_cast
    linarith
  rw [quadraticModelWindow, Nat.card_Icc, Nat.cast_sub hsub]
  push_cast
  linarith

set_option maxHeartbeats 400000 in
/-- The canonical short subwindow gives an explicit fixed-twist spike for all sufficiently
large primes in the stated class. -/
theorem quadratic_model_canonical_window_fourth (q : ℕ) [Fact q.Prime] (hq : q % 4 = 1)
    (H : ℝ) (hH : 200 ≤ H) (hHq : H^2 = (q : ℝ)) :
    (1/200 : ℝ)^4 / 16 * (q : ℝ)^4 ≤
      fourthMoment (fun i j ↦ quadraticModelKernel (paperQuadraticChar q)
        ((i.val * j.val : ℕ) : ZMod q) :
        Matrix (quadraticModelWindow H) (quadraticModelWindow H) ℂ) := by
  have hHp : 0 ≤ H := by linarith
  have hcard := quadratic_model_window_card H hH
  have hnc : (quadraticModelWindow H).Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast (show 0 < ((quadraticModelWindow H).card : ℝ) by linarith)
  have : Nonempty ↥(quadraticModelWindow H) := hnc.to_subtype
  have hlo (i : quadraticModelWindow H) : H ≤ (i.val : ℝ) := by
    have hi := (Finset.mem_Icc.1 i.property).1
    exact (Nat.le_ceil H).trans (by exact_mod_cast hi)
  have hhi (i : quadraticModelWindow H) : (i.val : ℝ) ≤ (101/100 : ℝ)*H := by
    have hi := (Finset.mem_Icc.1 i.property).2
    exact (show (i.val : ℝ) ≤ (⌊(101/100 : ℝ) * H⌋₊ : ℕ) by exact_mod_cast hi).trans
      (Nat.floor_le (by positivity))
  have hunit (i : quadraticModelWindow H) : (i.val : ZMod q) ≠ 0 := by
    have hpos : 0 < i.val := by
      exact_mod_cast (show 0 < (i.val : ℝ) by linarith [hlo i])
    have hqsmall : (101/100 : ℝ)*H < (q : ℝ) := by
      rw [← hHq, pow_two]
      exact mul_lt_mul_of_pos_right (by linarith) (by linarith)
    have hlt : i.val < q := by exact_mod_cast (hhi i).trans_lt hqsmall
    exact fun h ↦ Nat.not_dvd_of_pos_of_lt hpos hlt
      ((ZMod.natCast_eq_zero_iff i.val q).mp h)
  have hp := paper_quadratic_char_spec q hq
  have hc : (1/200 : ℝ) * H ≤ (Fintype.card ↥(quadraticModelWindow H) : ℝ) := by
    rw [Fintype.card_coe]
    simpa [div_eq_mul_inv, mul_comm] using hcard
  have hprodlo (i j : quadraticModelWindow H) : (q : ℝ) ≤ (i.val * j.val : ℕ) := by
    push_cast
    rw [← hHq, pow_two]
    exact mul_le_mul (hlo i) (hlo j) hHp (Nat.cast_nonneg _)
  have hprodhi (i j : quadraticModelWindow H) :
      ((i.val * j.val : ℕ) : ℝ) ≤ (101/100 : ℝ)^2 * q := by
    push_cast
    rw [← hHq, show (101/100 : ℝ)^2 * H^2 = (((101/100 : ℝ)*H)*((101/100 : ℝ)*H)) by ring]
    exact mul_le_mul (hhi i) (hhi j) (Nat.cast_nonneg _) (by positivity)
  exact quadratic_model_fourth_lower_scale q hq (paperQuadraticChar q) hp.1 hp.2
    H (1/200) hHp hHq (by norm_num) hc hc Subtype.val Subtype.val hunit hunit hprodlo hprodhi

end

end FareyGoldbach.MajorArcSchatten4

namespace FareyGoldbach.MajorArcSchatten4

open scoped BigOperators Matrix

/-- The integer arguments of the positive-half-lattice form oriented rays. -/
def d3OrientedPairs := {p : ℤ × ℤ // 0 < p.1}

/-- Primitive arguments of the positive-half-lattice. -/
def d3PrimitivePairs := {p : ℤ × ℤ // 0 < p.1 ∧ Int.gcd p.1 p.2 = 1}

/-- One candidate ray, indexed by its positive content and primitive argument. -/
def d3RayArguments := {c : ℕ // 0 < c} × d3PrimitivePairs

private theorem d3_scale_gcd (k : ℕ) (d e : ℤ) :
    Int.gcd (d * (k : ℤ)) (e * (k : ℤ)) = Int.gcd d e * k := by
  simp [Int.gcd_def, Int.natAbs_mul, Nat.gcd_mul_right]

/-- Coordinates of \(g_{t,q}(d,k)^{\mathsf T}\), with \(q=H^2\). -/
theorem d3_lattice_coordinates (H q t d k : ℝ) (hH : 0 < H) (hq : H ^ 2 = q) :
    (!![H⁻¹, 0; t / H, H] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![d, k] =
      ![d / H, (t * d + q * k) / H] := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv, mul_comm]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv]
    field_simp
    linear_combination k * hq

/-- Positive gcd extraction gives each positive lattice ray once at each content. -/
noncomputable def d3_oriented_primitive_equiv : d3RayArguments ≃ d3OrientedPairs :=
  Equiv.ofBijective
    (fun p ↦ ⟨(p.2.val.1 * (p.1.val : ℤ), p.2.val.2 * (p.1.val : ℤ)),
      mul_pos p.2.property.1 (by exact_mod_cast p.1.property)⟩)
    (by
      constructor
      · rintro ⟨⟨i, hi⟩, ⟨⟨x, y⟩, hx, hxy⟩⟩ ⟨⟨j, hj⟩, ⟨⟨z, w⟩, hz, hzw⟩⟩ hp
        have hc := congrArg (fun p : d3OrientedPairs ↦ Int.gcd p.val.1 p.val.2) hp
        change Int.gcd (x * (i : ℤ)) (y * (i : ℤ)) =
          Int.gcd (z * (j : ℤ)) (w * (j : ℤ)) at hc
        rw [d3_scale_gcd, d3_scale_gcd, hxy, hzw, one_mul, one_mul] at hc
        subst j
        have hxz := congrArg (fun p : d3OrientedPairs ↦ p.val.1) hp
        have hyw := congrArg (fun p : d3OrientedPairs ↦ p.val.2) hp
        have hi' : (i : ℤ) ≠ 0 := by exact_mod_cast hi.ne'
        have ex : x = z := (mul_left_inj' hi').mp hxz
        have ey : y = w := (mul_left_inj' hi').mp hyw
        subst z
        subst w
        rfl
      · rintro ⟨⟨x, y⟩, hx⟩
        have hg : 0 < Int.gcd x y := Int.gcd_pos_of_ne_zero_left _ hx.ne'
        obtain ⟨d, e, hp, hd, he⟩ := Int.exists_gcd_one hg
        have hpos : 0 < (Int.gcd x y : ℤ) := by exact_mod_cast hg
        have hd' : 0 < d := by
          by_contra! hn
          have := mul_nonpos_of_nonpos_of_nonneg hn hpos.le
          omega
        exact ⟨⟨⟨_, hg⟩, ⟨(d, e), hd', hp⟩⟩, Subtype.ext (Prod.ext hd.symm he.symm)⟩)

/-- If \(d\) and \(q\) are coprime, the congruence-coordinate substitution
preserves primitivity. -/
theorem d3_gcd_center (d q t k : ℤ) (hdq : Int.gcd d q = 1) :
    Int.gcd d (t * d + q * k) = Int.gcd d k := by
  have happ : ∀ c : ℕ, ((c : ℤ) ∣ d) →
      ((c : ℤ) ∣ t * d + q * k ↔ (c : ℤ) ∣ k) := by
    intro c hcd
    have ht : (c : ℤ) ∣ t * d := dvd_mul_of_dvd_right hcd t
    have hcop : (c : ℤ).gcd q = 1 := by
      have hdvd : Int.gcd (c : ℤ) q ∣ Int.gcd d q := by
        exact_mod_cast Int.dvd_gcd ((Int.gcd_dvd_left (c : ℤ) q).trans hcd)
          (Int.gcd_dvd_right (c : ℤ) q)
      simpa [hdq] using hdvd
    constructor
    · intro hs
      have hqk : (c : ℤ) ∣ q * k := by
        simpa only [add_sub_cancel_left] using dvd_sub hs ht
      have hb := Int.gcd_eq_gcd_ab (c : ℤ) q
      rw [hcop, Nat.cast_one] at hb
      have hk : k = (c : ℤ) * ((Int.gcdA (c : ℤ) q) * k) +
          (q * k) * Int.gcdB (c : ℤ) q := by linear_combination k * hb
      rw [hk]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hqk _)
    · intro hs
      exact dvd_add ht (dvd_mul_of_dvd_right hs q)
  apply Nat.dvd_antisymm
  · have h₁ := Int.gcd_dvd_left d (t * d + q * k)
    have h₂ := (happ _ h₁).mp (Int.gcd_dvd_right d (t * d + q * k))
    exact_mod_cast Int.dvd_gcd h₁ h₂
  · have h₁ := Int.gcd_dvd_left d k
    have h₂ := (happ _ h₁).mpr (Int.gcd_dvd_right d k)
    exact_mod_cast Int.dvd_gcd h₁ h₂

/-- Conjugation by the two diagonal scales sends the first integer sample to the second.
The common scalar multiplying each diagonal entry cancels. -/
theorem d3_cover_conjugacy (H g u v a c : ℝ)
    (hH : H ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hc : c ≠ 0) :
    (!![(c * v)⁻¹, 0; 0, (c * u)⁻¹] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![H⁻¹, 0; g * u * a / H, H] * !![c * v, 0; 0, c * u] =
      !![H⁻¹, 0; g * v * a / H, H] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp

/-- Integrality of the two off-diagonal entries of the conjugate is equivalent
to the two divisibility tests in the common cover. -/
theorem d3_cover_divisibility (u v x y : ℕ) (hc : u.Coprime v) :
    (v ∣ u * x ∧ u ∣ v * y) ↔ (v ∣ x ∧ u ∣ y) := by
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨hc.symm.dvd_of_dvd_mul_left hx, hc.dvd_of_dvd_mul_left hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨dvd_mul_of_dvd_right hx _, dvd_mul_of_dvd_right hy _⟩

/-- Signed entries obey the same two integrality conditions. -/
theorem d3_cover_divisibility_int (u v x y : ℤ) (hc : Int.gcd u v = 1) :
    (v ∣ u * x ∧ u ∣ v * y) ↔ (v ∣ x ∧ u ∣ y) := by
  have h := Int.isCoprime_iff_gcd_eq_one.mpr hc
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨h.symm.dvd_of_dvd_mul_left hx, h.dvd_of_dvd_mul_left hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨dvd_mul_of_dvd_right hx _, dvd_mul_of_dvd_right hy _⟩

/-- The coprime diagonal defining the common cover has cyclic Smith form. -/
theorem d3_cover_smith_normal_form (u v : ℤ) (hc : Int.gcd u v = 1) :
    ∃ P Q : Matrix (Fin 2) (Fin 2) ℤ, P.det = 1 ∧ Q.det = 1 ∧
      P * !![v, 0; 0, u] * Q = !![1, 0; 0, u * v] := by
  let a := Int.gcdA v u
  let b := Int.gcdB v u
  have h : a * v + b * u = 1 := by
    have h' := Int.gcd_eq_gcd_ab v u
    rw [Int.gcd_comm v u, hc, Nat.cast_one] at h'
    dsimp [a, b]
    linear_combination -h'
  refine ⟨!![a, b; -u, v], !![1, -b * u; 1, a * v], ?_, ?_, ?_⟩
  · simp [Matrix.det_fin_two]
    linear_combination h
  · simp [Matrix.det_fin_two]
    linear_combination h
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination h
    · ring
    · ring
    · linear_combination (u*v) * h

/-- The two projections on right cosets of the common cover are well defined.
Membership witnesses are expressed as the two right-quotient equivalences. -/
theorem d3_cover_projection_wellDefined {G : Type*} [Group G] (Γ : Subgroup G)
    (A x γ : G) (h : γ ∈ Γ ∧ A⁻¹ * γ * A ∈ Γ) :
    x⁻¹ * (x * γ) ∈ Γ ∧
      (A⁻¹ * x * A)⁻¹ * (A⁻¹ * (x * γ) * A) ∈ Γ := by
  constructor
  · simpa using h.1
  · have he : (A⁻¹ * x * A)⁻¹ * (A⁻¹ * (x * γ) * A) = A⁻¹ * γ * A := by group
    rw [he]
    exact h.2

/-- Moving \(a\) by \(q\) right-multiplies by the stated integral translation. -/
theorem d3_cover_period (H q b a : ℝ) (hH : H ≠ 0) (hq : H ^ 2 = q) :
    (!![H⁻¹, 0; b * a / H, H] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; b, 1] =
      !![H⁻¹, 0; b * (a + q) / H, H] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  linear_combination b * hq

/-- Weighted squared norm on one common collection of column pairs. -/
noncomputable def d3Energy {B : Type*} [Fintype B]
    (w : B → ℝ) (Z : B → B → ℂ) : ℝ :=
  ∑ b₁, ∑ b₂, (w b₁ * w b₂) * Complex.normSq (Z b₁ b₂)

private theorem d3_normSq_add_le (z v : ℂ) :
    Complex.normSq (z + v) ≤ 2 * (Complex.normSq z + Complex.normSq v) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  nlinarith [sq_nonneg (z.re - v.re), sq_nonneg (z.im - v.im)]

private theorem d3_energy_add_le {B : Type*} [Fintype B] (w : B → ℝ)
    (hw : ∀ b, 0 ≤ w b) (Z Y : B → B → ℂ) :
    d3Energy w (fun i j ↦ Z i j + Y i j) ≤ 2 * (d3Energy w Z + d3Energy w Y) := by
  unfold d3Energy
  simp_rw [← Finset.sum_add_distrib, Finset.mul_sum, ← mul_add]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (d3_normSq_add_le _ _) (mul_nonneg (hw i) (hw j))

/-- Pull a constant multiplier out of the weighted square sum. -/
theorem d3_energy_scale {B : Type*} [Fintype B] (w : B → ℝ)
    (c : ℂ) (Z : B → B → ℂ) :
    d3Energy w (fun i j ↦ c * Z i j) = Complex.normSq c * d3Energy w Z := by
  unfold d3Energy
  simp_rw [Complex.normSq_mul, Finset.mul_sum, mul_left_comm]

private theorem d3_energy_neg {B : Type*} [Fintype B]
    (w : B → ℝ) (Z : B → B → ℂ) :
    d3Energy w (fun i j ↦ -Z i j) = d3Energy w Z := by
  simp [d3Energy]

/-- Both directions of the weighted norm bound, using the same column weights. -/
theorem d3_weighted_triangle {B : Type*} [Fintype B] (w : B → ℝ)
    (hw : ∀ b, 0 ≤ w b) (Z R Y : B → B → ℂ)
    (h : ∀ i j, Z i j = R i j + Y i j) :
    d3Energy w Z ≤ 2 * (d3Energy w R + d3Energy w Y) ∧
    d3Energy w R ≤ 2 * (d3Energy w Z + d3Energy w Y) := by
  constructor
  · have hz : Z = fun i j ↦ R i j + Y i j := funext fun i ↦ funext fun j ↦ h i j
    rw [hz]
    exact d3_energy_add_le w hw R Y
  · have hr : R = fun i j ↦ Z i j + -Y i j := by
      funext i j
      rw [h]
      abel
    conv_lhs => rw [hr]
    simpa only [d3_energy_neg] using d3_energy_add_le w hw Z (fun i j ↦ -Y i j)

/-- Integer sampling of (6.3) gives the pointwise complex Gram identity (6.8). -/
theorem d3_sample_gram (R : Finset ℤ) (aWeight : ℤ → ℝ) (J F : ℤ → ℂ)
    (H q : ℝ) (hH : H ≠ 0) (hq : H ^ 2 = q) (b₁ b₂ : ℤ)
    (h₁ : ∀ a ∈ R, J (a * b₁) = (H : ℂ) * F (a * b₁))
    (h₂ : ∀ a ∈ R, J (a * b₂) = (H : ℂ) * F (a * b₂))
    (c ρ D : ℂ) (hD : D = (H : ℂ)⁻¹ *
      (∑ a ∈ R, (aWeight a : ℂ) * (F (a * b₁) * star (F (a * b₂)))) - c * ρ) :
    (∑ a ∈ R, (aWeight a : ℂ) * (J (a * b₁) * star (J (a * b₂)))) =
      (q * H : ℝ) * (D + c * ρ) := by
  have hc : (H : ℂ) ≠ 0 := by exact_mod_cast hH
  have hq' : (H : ℂ) ^ 2 = (q : ℂ) := by exact_mod_cast hq
  calc
    _ = (q : ℂ) * ∑ a ∈ R, (aWeight a : ℂ) * (F (a * b₁) * star (F (a * b₂))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [h₁ a ha, h₂ a ha, star_mul, Complex.star_def, Complex.conj_ofReal, ← hq']
      ring
    _ = _ := by
      rw [hD, sub_add_cancel, Complex.ofReal_mul]
      field_simp

/-- Finite square normalization of a Gram identity with an independent Haar term. -/
theorem d3_discrepancy_to_trace {B : Type*} [Fintype B] (w : B → ℝ)
    (hw : ∀ b, 0 ≤ w b) (G D ρ : B → B → ℂ) (c : ℂ) (q H : ℝ)
    (hq : 0 < q) (hH : H ^ 2 = q)
    (hGram : ∀ i j, G i j = ((q * H : ℝ) : ℂ) * (D i j + c * ρ i j)) :
    d3Energy w G ≤ 2 * q ^ 3 * (d3Energy w D + Complex.normSq c * d3Energy w ρ) ∧
    d3Energy w D ≤ 2 * (q ^ 3)⁻¹ * d3Energy w G +
      2 * Complex.normSq c * d3Energy w ρ := by
  let Y : B → B → ℂ := fun i j ↦ c * ρ i j
  let Z : B → B → ℂ := fun i j ↦ D i j + Y i j
  have hg : G = fun i j ↦ ((q * H : ℝ) : ℂ) * Z i j :=
    funext (fun i ↦ funext (hGram i))
  have hq3 : (q * H) ^ 2 = q ^ 3 := by calc
    _ = q^2 * H^2 := by ring
    _ = _ := by rw [hH]; ring
  have hge : d3Energy w G = q ^ 3 * d3Energy w Z := by
    rw [hg, d3_energy_scale, Complex.normSq_ofReal, ← pow_two, hq3]
  have hye : d3Energy w Y = Complex.normSq c * d3Energy w ρ := d3_energy_scale w c ρ
  obtain ⟨hz, hd⟩ := d3_weighted_triangle w hw Z D Y (fun _ _ ↦ rfl)
  rw [hye] at hz hd
  constructor
  · rw [hge]
    convert mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ q^3) using 1
    ring
  · rw [hge, ← mul_assoc, mul_assoc 2, inv_mul_cancel₀ (by positivity : q ^ 3 ≠ 0),
      mul_one]
    linarith only [hd]

private theorem d3_pow_three (q : ℝ) : q ^ (3 : ℝ) = q ^ (3 : ℕ) := by
  exact Real.rpow_natCast q 3

/-- Transport the (6.9) budget to the trace, and transport a trace budget back
to the discrepancy, in each case with the independent Haar budget. -/
theorem d3_discrepancy_trace_budget_iff {B : Type*} [Fintype B] (w : B → ℝ)
    (hw : ∀ b, 0 ≤ w b) (G D ρ : B → B → ℂ) (c : ℂ) (q H ε Cρ : ℝ)
    (hq : 1 ≤ q) (hH : H ^ 2 = q) (hCρ : 0 ≤ Cρ)
    (hGram : ∀ i j, G i j = ((q * H : ℝ) : ℂ) * (D i j + c * ρ i j))
    (hρ : d3Energy w ρ ≤ Cρ * q ^ ((1 : ℝ) / 2 + ε)) :
    (∀ CD : ℝ, d3Energy w D ≤ CD * q ^ ((5 : ℝ) / 6 + ε) →
      d3Energy w G ≤ 2 * (CD + Complex.normSq c * Cρ) * q ^ ((23 : ℝ) / 6 + ε)) ∧
    (∀ CG : ℝ, d3Energy w G ≤ CG * q ^ ((23 : ℝ) / 6 + ε) →
      d3Energy w D ≤ 2 * (CG + Complex.normSq c * Cρ) * q ^ ((5 : ℝ) / 6 + ε)) := by
  have hq' : 0 < q := by linarith
  have hsmall : q ^ ((1 : ℝ) / 2 + ε) ≤ q ^ ((5 : ℝ) / 6 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hq (by linarith)
  have hρ' := hρ.trans (mul_le_mul_of_nonneg_left hsmall hCρ)
  have hscale : q ^ (3 : ℕ) * q ^ ((5 : ℝ) / 6 + ε) = q ^ ((23 : ℝ) / 6 + ε) := by
    rw [← d3_pow_three, ← Real.rpow_add hq']
    congr 1
    ring
  obtain ⟨hG, hD⟩ := d3_discrepancy_to_trace w hw G D ρ c q H hq' hH hGram
  constructor
  · intro CD hCD
    calc
      _ ≤ 2 * q ^ (3 : ℕ) * (CD * q ^ ((5 : ℝ) / 6 + ε) +
          Complex.normSq c * (Cρ * q ^ ((5 : ℝ) / 6 + ε))) := by
        exact hG.trans (mul_le_mul_of_nonneg_left
          (add_le_add hCD (mul_le_mul_of_nonneg_left hρ' (Complex.normSq_nonneg c))) (by positivity))
      _ = 2 * (CD + Complex.normSq c * Cρ) *
          (q ^ (3 : ℕ) * q ^ ((5 : ℝ) / 6 + ε)) := by ring
      _ = _ := by rw [hscale]
  · intro CG hCG
    calc
      _ ≤ 2 * (q ^ (3 : ℕ))⁻¹ * (CG * q ^ ((23 : ℝ) / 6 + ε)) +
          2 * Complex.normSq c * (Cρ * q ^ ((5 : ℝ) / 6 + ε)) := by
        have hsecond : 2 * Complex.normSq c * d3Energy w ρ ≤
            2 * Complex.normSq c * (Cρ * q ^ ((5 : ℝ) / 6 + ε)) :=
          mul_le_mul_of_nonneg_left hρ' (mul_nonneg (by norm_num) (Complex.normSq_nonneg c))
        exact hD.trans (add_le_add (mul_le_mul_of_nonneg_left hCG (by positivity)) hsecond)
      _ = _ := by
        rw [← hscale]
        field_simp

/-- The multiplicative correlation of \(J\), restricted to the unit residues. -/
noncomputable def d3Correlation {q : ℕ} [Fact q.Prime] (J : ZMod q → ℂ) (z : ZMod q) : ℂ :=
  ∑ t ∈ Finset.univ.erase 0, J t * star (J (z * t))

/-- The zero additive mode is a unit-residue correlation plus its exact
zero-residue term. The proof uses the genuine permutation \(a\mapsto b_1a\). -/
theorem d3_zero_frequency {q : ℕ} [Fact q.Prime] (J F : ZMod q → ℂ) (H : ℝ)
    (hH : H ^ 2 = q) (hSample : ∀ a, J a = (H : ℂ) * F a)
    (b₁ b₂ : ZMod q) (hb₁ : b₁ ≠ 0) :
    ((q : ℂ)⁻¹ * ∑ a, F (b₁ * a) * star (F (b₂ * a))) =
      ((q : ℂ) ^ 2)⁻¹ * (d3Correlation J (b₂ / b₁) + (Complex.normSq (J 0) : ℂ)) := by
  classical
  have hqℕ : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  have hqℂ : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hqℕ
  have hqH : (H : ℂ)^2 = (q : ℂ) := by exact_mod_cast hH
  have hz : ∀ a : ZMod q, b₂ / b₁ * (b₁ * a) = b₂ * a := by
    intro a
    rw [← mul_assoc, div_mul_cancel₀ _ hb₁]
  have hperm :
      (∑ a : ZMod q, J (b₁ * a) * star (J (b₂ * a))) =
        ∑ t : ZMod q, J t * star (J (b₂ / b₁ * t)) := by
    simp_rw [← hz]
    exact Equiv.sum_comp (Equiv.mulLeft₀ b₁ hb₁)
      (fun t : ZMod q ↦ J t * star (J (b₂ / b₁ * t)))
  have hsplit : (∑ t : ZMod q, J t * star (J (b₂ / b₁ * t))) =
      d3Correlation J (b₂ / b₁) + (Complex.normSq (J 0) : ℂ) := by
    unfold d3Correlation
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (0 : ZMod q))]
    simp [Complex.mul_conj]
  have hterm : ∀ a : ZMod q,
      J (b₁ * a) * star (J (b₂ * a)) =
        (q : ℂ) * (F (b₁ * a) * star (F (b₂ * a))) := by
    intro a
    rw [hSample, hSample, star_mul, Complex.star_def, Complex.conj_ofReal, ← hqH]
    ring
  have hsum := hperm.trans hsplit
  simp_rw [hterm, ← Finset.mul_sum] at hsum
  rw [← hsum]
  let T : ℂ := ∑ a : ZMod q, F (b₁ * a) * star (F (b₂ * a))
  change (q : ℂ)⁻¹ * T = ((q : ℂ)^2)⁻¹ * ((q : ℂ) * T)
  field_simp

/-- The principal contribution and a lower bound on the principal row mass
give the exact exponent for the complete zero-mode square sum. -/
theorem d3_principal_zero_budget {B : Type*} [Fintype B] (w : B → ℝ)
    (hw : ∀ b, 0 ≤ w b) (Z p : B → B → ℂ) (J0 : ℂ)
    (q H N U CU CP C0 ε : ℝ) (hq : 1 ≤ q) (hH : H ^ 2 = q)
    (hHpos : 0 < H) (hN : 0 < N) (hNq : N ≤ q)
    (hCU : 0 < CU) (hU : CU * H ≤ U)
    (hzero : ∀ i j, Z i j = ((q : ℂ)^2)⁻¹ * (p i j + (Complex.normSq J0 : ℂ)))
    (hprincipal : (U / N)^2 * d3Energy w p ≤ CP * q ^ ((23 : ℝ) / 6 + ε))
    (hJ0 : d3Energy w (fun _ _ ↦ (Complex.normSq J0 : ℂ)) ≤ C0 * q ^ ((29 : ℝ) / 6 + ε)) :
    d3Energy w Z ≤ 2 * (CP / CU^2 + C0) * q ^ ((5 : ℝ) / 6 + ε) := by
  have hq' : 0 < q := by linarith
  have hUpos : 0 < U := (mul_pos hCU hHpos).trans_le hU
  have hp_nonneg : 0 ≤ d3Energy w p := by
    unfold d3Energy
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hw i) (hw j)) (Complex.normSq_nonneg _)
  have hr : CU * H / q ≤ U / N :=
    (div_le_div_of_nonneg_right hU hq'.le).trans
      (div_le_div_of_nonneg_left hUpos.le hN hNq)
  have hs := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : 0 ≤ CU * H / q) hr 2) hp_nonneg
  have hf : (CU * H / q)^2 = CU^2 / q := by
    rw [div_pow, mul_pow, hH]
    field_simp
  rw [hf] at hs
  have hfactor : 0 < CU^2 / q := by positivity
  have hp : d3Energy w p ≤ CP * q ^ ((23 : ℝ) / 6 + ε) / (CU^2 / q) :=
    (le_div_iff₀ hfactor).mpr (by rw [mul_comm]; exact hs.trans hprincipal)
  have hshift : q * q ^ ((23 : ℝ) / 6 + ε) = q ^ ((29 : ℝ) / 6 + ε) := by
    have hone : q = q ^ (1 : ℝ) := (Real.rpow_one q).symm
    conv_lhs => lhs; rw [hone]
    rw [← Real.rpow_add hq']
    congr 1
    ring
  have hp' : d3Energy w p ≤ (CP / CU^2) * q ^ ((29 : ℝ) / 6 + ε) := by
    convert hp using 1
    rw [← hshift]
    field_simp
  let C : B → B → ℂ := fun _ _ ↦ (Complex.normSq J0 : ℂ)
  have hz : Z = fun i j ↦ ((q : ℂ)^2)⁻¹ * (p i j + C i j) :=
    funext fun i ↦ funext (hzero i)
  have hscalar : Complex.normSq (((q : ℂ)^2)⁻¹) = (q ^ (4 : ℕ))⁻¹ := by
    simp [map_pow, Complex.normSq_ofReal]
    ring
  have hbudget := (d3_energy_add_le w hw p C).trans
    (mul_le_mul_of_nonneg_left (add_le_add hp' hJ0) (by norm_num : (0 : ℝ) ≤ 2))
  have hscale : (q ^ (4 : ℕ))⁻¹ * q ^ ((29 : ℝ) / 6 + ε) =
      q ^ ((5 : ℝ) / 6 + ε) := by
    rw [← Real.rpow_natCast q 4, ← Real.rpow_neg hq'.le, ← Real.rpow_add hq']
    congr 1
    ring
  rw [hz, d3_energy_scale, hscalar]
  calc
    _ ≤ (q ^ (4 : ℕ))⁻¹ *
        (2 * (CP / CU^2 * q ^ ((29 : ℝ) / 6 + ε) + C0 * q ^ ((29 : ℝ) / 6 + ε))) :=
      mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ = 2 * (CP / CU^2 + C0) *
        ((q ^ (4 : ℕ))⁻¹ * q ^ ((29 : ℝ) / 6 + ε)) := by ring
    _ = _ := by rw [hscale]

/-- Quantitative equivalence between the short discrepancy and the nonzero-frequency sum
after inserting the independently controlled zero and Haar terms. -/
theorem d3_nonzero_frequency_equiv {B : Type*} [Fintype B] (w : B → ℝ)
    (hw : ∀ b, 0 ≤ w b) (D R Z ρ : B → B → ℂ) (c : ℂ)
    (q ε CZ Cρ : ℝ) (hq : 1 ≤ q) (hCρ : 0 ≤ Cρ)
    (hZ : d3Energy w Z ≤ CZ * q ^ ((5 : ℝ) / 6 + ε))
    (hρ : d3Energy w ρ ≤ Cρ * q ^ ((1 : ℝ) / 2 + ε))
    (hPoisson : ∀ i j, D i j = R i j + c * (Z i j - ρ i j)) :
    (∀ CR : ℝ, d3Energy w R ≤ CR * q ^ ((5 : ℝ) / 6 + ε) →
      d3Energy w D ≤
        2 * (CR + 2 * Complex.normSq c * (CZ + Cρ)) * q ^ ((5 : ℝ) / 6 + ε)) ∧
    (∀ CD : ℝ, d3Energy w D ≤ CD * q ^ ((5 : ℝ) / 6 + ε) →
      d3Energy w R ≤
        2 * (CD + 2 * Complex.normSq c * (CZ + Cρ)) * q ^ ((5 : ℝ) / 6 + ε)) := by
  let Y : B → B → ℂ := fun i j ↦ c * (Z i j - ρ i j)
  have hsmall : q ^ ((1 : ℝ) / 2 + ε) ≤ q ^ ((5 : ℝ) / 6 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hq (by linarith)
  have hρ' := hρ.trans (mul_le_mul_of_nonneg_left hsmall hCρ)
  have hy : d3Energy w Y ≤
      (2 * Complex.normSq c * (CZ + Cρ)) * q ^ ((5 : ℝ) / 6 + ε) := by
    unfold Y
    rw [d3_energy_scale]
    have hsum := d3_energy_add_le w hw Z (fun i j ↦ -ρ i j)
    rw [d3_energy_neg] at hsum
    simp_rw [← sub_eq_add_neg] at hsum
    calc
      _ ≤ Complex.normSq c * (2 * (CZ * q ^ ((5 : ℝ) / 6 + ε) +
          Cρ * q ^ ((5 : ℝ) / 6 + ε))) := by
        exact mul_le_mul_of_nonneg_left
          (hsum.trans (mul_le_mul_of_nonneg_left (add_le_add hZ hρ') (by norm_num)))
          (Complex.normSq_nonneg c)
      _ = _ := by ring
  obtain ⟨hd, hr⟩ := d3_weighted_triangle w hw D R Y hPoisson
  constructor <;> intro C hC
  · calc
      _ ≤ 2 * (C * q ^ ((5 : ℝ) / 6 + ε) +
          (2 * Complex.normSq c * (CZ + Cρ)) * q ^ ((5 : ℝ) / 6 + ε)) :=
        hd.trans (mul_le_mul_of_nonneg_left (add_le_add hC hy) (by norm_num))
      _ = _ := by ring
  · calc
      _ ≤ 2 * (C * q ^ ((5 : ℝ) / 6 + ε) +
          (2 * Complex.normSq c * (CZ + Cρ)) * q ^ ((5 : ℝ) / 6 + ε)) :=
        hr.trans (mul_le_mul_of_nonneg_left (add_le_add hC hy) (by norm_num))
      _ = _ := by ring

/-- The product of the Hecke square factor and its gcd multiplicity is
constant on each nonempty gcd layer. -/
theorem d3_gcd_budget (H q ε Cmult Cspec Crange : ℝ) (R : ℕ)
    (hH : 0 < H) (hq : H ^ 2 = q) (hCmult : 0 ≤ Cmult)
    (hRange : (R : ℝ) ≤ Crange * H)
    (m E : ℕ → ℝ) (hM : ∀ g ∈ Finset.range R,
      m g ≤ Cmult * (H / ((g : ℝ) + 1))^2)
    (hE : ∀ g ∈ Finset.range R, E g ≤
      m g * (Cspec * q^ε * (((g : ℝ) + 1) / H))^2) :
    (∑ g ∈ Finset.range R, E g) ≤
      Cmult * Cspec^2 * Crange * q ^ ((1 : ℝ) / 2 + 2 * ε) := by
  have hq' : 0 < q := hq ▸ pow_pos hH 2
  have hscale : H = q ^ ((1 : ℝ) / 2) := by
    rw [← hq, ← Real.rpow_natCast H 2, ← Real.rpow_mul hH.le]
    norm_num
  have hconst : 0 ≤ Cmult * Cspec^2 * q ^ (2 * ε) := by positivity
  calc
    _ ≤ ∑ _g ∈ Finset.range R, (Cmult * Cspec^2 * q ^ (2 * ε)) := by
      apply Finset.sum_le_sum
      intro g hg
      have hg' : 0 < (g : ℝ) + 1 := by positivity
      calc
        _ ≤ Cmult * (H / ((g : ℝ) + 1))^2 *
            (Cspec * q^ε * (((g : ℝ) + 1) / H))^2 :=
          (hE g hg).trans (mul_le_mul_of_nonneg_right (hM g hg) (sq_nonneg _))
        _ = _ := by
          rw [mul_comm (2 : ℝ) ε, Real.rpow_mul hq'.le]
          field_simp
          simp only [Real.rpow_ofNat]
    _ = (Cmult * Cspec^2 * q ^ (2 * ε)) * R := by simp [nsmul_eq_mul, mul_comm]
    _ ≤ (Cmult * Cspec^2 * q ^ (2 * ε)) * (Crange * H) :=
      mul_le_mul_of_nonneg_left hRange hconst
    _ = _ := by
      rw [hscale, Real.rpow_add hq']
      ring

/-- Dividing each positive coordinate by its gcd injects a column layer
into a pair of windows of length \(\lfloor L/g\rfloor\). -/
theorem d3_gcd_fiber_card (L g : ℕ) (hg : 0 < g) :
    Fintype.card {p : Fin (L+1) × Fin (L+1) //
      0 < (p.1 : ℕ) ∧ 0 < (p.2 : ℕ) ∧ Nat.gcd p.1 p.2 = g} ≤ (L/g)^2 := by
  let X := {p : Fin (L+1) × Fin (L+1) //
      0 < (p.1 : ℕ) ∧ 0 < (p.2 : ℕ) ∧ Nat.gcd p.1 p.2 = g}
  let chop (x : Fin (L+1)) (hx : 0 < (x : ℕ)) (hd : g ∣ (x : ℕ)) : Fin (L/g) :=
    ⟨x / g - 1, by
      have hp := Nat.div_pos (Nat.le_of_dvd hx hd) hg
      have hle := Nat.div_le_div_right (Nat.lt_succ_iff.mp x.isLt) (c := g)
      omega⟩
  have hleft (p : X) : g ∣ (p.val.1 : ℕ) :=
    Eq.mp (congrArg (fun d : ℕ ↦ d ∣ (p.val.1 : ℕ)) p.property.2.2)
      (Nat.gcd_dvd_left _ _)
  have hright (p : X) : g ∣ (p.val.2 : ℕ) :=
    Eq.mp (congrArg (fun d : ℕ ↦ d ∣ (p.val.2 : ℕ)) p.property.2.2)
      (Nat.gcd_dvd_right _ _)
  let f (p : X) := (chop p.val.1 p.property.1 (hleft p), chop p.val.2 p.property.2.1 (hright p))
  have hf : Function.Injective f := by
    intro p r he
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      have he' := congrArg (fun s : Fin (L/g) × Fin (L/g) ↦ s.1.val) he
      change (p.val.1 : ℕ) / g - 1 = (r.val.1 : ℕ) / g - 1 at he'
      have hp := Nat.div_pos (Nat.le_of_dvd p.property.1 (hleft p)) hg
      have hr := Nat.div_pos (Nat.le_of_dvd r.property.1 (hleft r)) hg
      have hdiv : (p.val.1 : ℕ) / g = (r.val.1 : ℕ) / g := by omega
      calc
        _ = (p.val.1 : ℕ) / g * g := (Nat.div_mul_cancel (hleft p)).symm
        _ = (r.val.1 : ℕ) / g * g := by rw [hdiv]
        _ = _ := Nat.div_mul_cancel (hleft r)
    · apply Fin.ext
      have he' := congrArg (fun s : Fin (L/g) × Fin (L/g) ↦ s.2.val) he
      change (p.val.2 : ℕ) / g - 1 = (r.val.2 : ℕ) / g - 1 at he'
      have hp := Nat.div_pos (Nat.le_of_dvd p.property.2.1 (hright p)) hg
      have hr := Nat.div_pos (Nat.le_of_dvd r.property.2.1 (hright r)) hg
      have hdiv : (p.val.2 : ℕ) / g = (r.val.2 : ℕ) / g := by omega
      calc
        _ = (p.val.2 : ℕ) / g * g := (Nat.div_mul_cancel (hright p)).symm
        _ = (r.val.2 : ℕ) / g * g := by rw [hdiv]
        _ = _ := Nat.div_mul_cancel (hright r)
  change Fintype.card X ≤ _
  simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using Fintype.card_le_of_injective f hf

/-- Hermite normal form \((d,0),(j,M/d)\) in an oriented integral basis.
Each dependent fiber at \(d\) consists of the integers \(0\le j<d\). -/
def d3HNFIndices (M : ℕ) : Finset (Σ _d : ℕ, ℕ) :=
  M.divisors.sigma (fun d ↦ Finset.range d)

/-- The content is the gcd of the nonzero-position entries of the HNF,
including the possibly zero upper-right entry. -/
def d3HNFContent (M : ℕ) (p : Σ _d : ℕ, ℕ) : ℕ :=
  Nat.gcd (Nat.gcd p.1 p.2) (M / p.1)

/-- The horizontal-ray intersection of the HNF lattice is exactly \(d\mathbb Z\). -/
theorem d3_hnf_first_ray (d j e r : ℤ) (he : e ≠ 0) :
    (∃ x y : ℤ, r = d * x + j * y ∧ (0 : ℤ) = e * y) ↔ d ∣ r := by
  constructor
  · rintro ⟨x, y, h₁, h₂⟩
    have hy : y = 0 := (mul_eq_zero.mp h₂.symm).resolve_left he
    exact ⟨x, by simpa [hy] using h₁⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, 0, by simpa using hx, by simp⟩

/-- The integer determinant of an HNF candidate equals its index. -/
theorem d3_hnf_determinant (M d j : ℕ) (hd : d ∣ M) :
    (!![(d : ℤ), (j : ℤ); 0, ((M / d : ℕ) : ℤ)] :
      Matrix (Fin 2) (Fin 2) ℤ).det = M := by
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, sub_zero]
  exact_mod_cast Nat.mul_div_cancel' hd

/-- Exactly \(d\) Hermite choices occur for a fixed divisor \(d\) of \(M\). -/
theorem d3_hnf_fiber_count (M d : ℕ) (hd : d ∈ M.divisors) :
    ((d3HNFIndices M).filter (fun p ↦ p.1 = d)).card = d := by
  classical
  have h : (d3HNFIndices M).filter (fun p ↦ p.1 = d) =
      (Finset.range d).map ⟨Sigma.mk d, fun _ _ h ↦ by cases h; rfl⟩ := by
    ext p
    rcases p with ⟨e, j⟩
    simp only [d3HNFIndices, Finset.mem_filter, Finset.mem_sigma, Finset.mem_map]
    constructor
    · rintro ⟨⟨_, hj⟩, rfl⟩
      exact ⟨j, hj, rfl⟩
    · rintro ⟨a, ha, h⟩
      cases h
      exact ⟨⟨hd, ha⟩, rfl⟩
  rw [h, Finset.card_map, Finset.card_range]

/-- The candidate degree of the common cover, indexed by primitive HNFs. -/
def d3CyclicDegree (M : ℕ) : ℕ :=
  ((d3HNFIndices M).filter (fun p ↦ d3HNFContent M p = 1)).card

private theorem d3_hnf_content_pos {M : ℕ} {p : Σ _d : ℕ, ℕ}
    (hp : p ∈ d3HNFIndices M) : 0 < d3HNFContent M p := by
  have hd : 0 < p.1 := Nat.pos_of_mem_divisors
    (Finset.mem_sigma.mp hp).1
  unfold d3HNFContent
  exact Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hd)

private theorem d3_hnf_content_dvd {M : ℕ} {p : Σ _d : ℕ, ℕ}
    (hp : p ∈ d3HNFIndices M) : d3HNFContent M p ∣ M := by
  have hd : p.1 ∣ M := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp).1).1
  unfold d3HNFContent
  exact ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans hd

private theorem d3_moebius_indicator (n : ℕ) :
    (∑ k ∈ n.divisors, ArithmeticFunction.moebius k) = if n = 1 then (1 : ℤ) else 0 := by
  have hm := congrArg (fun f : ArithmeticFunction ℤ ↦ f n)
    ArithmeticFunction.moebius_mul_coe_zeta
  change (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n =
    (1 : ArithmeticFunction ℤ) n at hm
  rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hm

/-- Möbius inversion at the content of each HNF. The filter for the \(k\)-th
term is the set of forms whose three entries are multiples of \(k\). -/
theorem d3_cyclic_count (M : ℕ) :
    (d3CyclicDegree M : ℤ) = ∑ k ∈ M.divisors, ArithmeticFunction.moebius k *
      (((d3HNFIndices M).filter (fun p ↦ k ∣ d3HNFContent M p)).card : ℤ) := by
  classical
  unfold d3CyclicDegree
  calc
    _ = ∑ p ∈ d3HNFIndices M, (if d3HNFContent M p = 1 then (1 : ℤ) else 0) := by
      rw [← Finset.sum_filter]
      simp
    _ = ∑ p ∈ d3HNFIndices M, ∑ k ∈ M.divisors,
        (if k ∣ d3HNFContent M p then ArithmeticFunction.moebius k else 0) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hcontent := d3_hnf_content_pos hp
      have hdv := d3_hnf_content_dvd hp
      have hset : (M.divisors).filter (fun k ↦ k ∣ d3HNFContent M p) =
          (d3HNFContent M p).divisors := by
        ext k
        have hM : M ≠ 0 := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp).1).2
        constructor
        · intro h
          exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp h).2, hcontent.ne'⟩
        · intro h
          have hd := (Nat.mem_divisors.mp h).1
          exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd.trans hdv,hM⟩,hd⟩
      rw [← Finset.sum_filter, hset, d3_moebius_indicator]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_filter]
      simp [mul_comm]

/-- Scaling a Hermite form by \(k\) is a bijection onto the forms of
index \(k^2 L\) whose content is divisible by \(k\). -/
theorem d3_hnf_content_fiber (L k : ℕ) (hL : 0 < L) (hk : 0 < k) :
    ((d3HNFIndices (k^2 * L)).filter
      (fun p ↦ k ∣ d3HNFContent (k^2 * L) p)).card = (d3HNFIndices L).card := by
  classical
  symm
  apply Finset.card_bij (fun (p : Σ _ : ℕ, ℕ) _ ↦ ⟨p.1 * k, p.2 * k⟩)
  · rintro ⟨d,j⟩ hp
    change (⟨d * k, j * k⟩ : Σ _ : ℕ, ℕ) ∈ _
    rw [Finset.mem_filter]
    obtain ⟨hd, hj⟩ := Finset.mem_sigma.mp hp
    obtain ⟨e, he⟩ := (Nat.mem_divisors.mp hd).1
    have hdpos := Nat.pos_of_mem_divisors hd
    have hd' : k^2 * L = (d * k) * (e * k) := by rw [he]; ring
    have hf : (k^2 * L) / (d * k) = e * k := by
      rw [hd', Nat.mul_div_cancel_left _ (Nat.mul_pos hdpos hk)]
    constructor
    · exact Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr
        ⟨⟨e*k, hd'⟩, (Nat.mul_pos (pow_pos hk 2) hL).ne'⟩,
        Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hj) hk)⟩
    · change k ∣ Nat.gcd (Nat.gcd (d * k) (j * k)) ((k^2 * L) / (d * k))
      rw [hf]
      exact Nat.dvd_gcd (Nat.dvd_gcd (dvd_mul_left _ _) (dvd_mul_left _ _)) (dvd_mul_left _ _)
  · rintro ⟨d,j⟩ _ ⟨d',j'⟩ _ h
    have hd : d * k = d' * k := congrArg Sigma.fst h
    have hj : j * k = j' * k := congrArg Sigma.snd h
    congr
    · exact (mul_left_inj' hk.ne').mp hd
    · exact (mul_left_inj' hk.ne').mp hj
  · rintro ⟨d,j⟩ hp
    obtain ⟨hp, hc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hd, hj⟩ := Finset.mem_sigma.mp hp
    change k ∣ Nat.gcd (Nat.gcd d j) ((k^2 * L) / d) at hc
    have hdv : k ∣ d := (hc.trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _)
    have hjv : k ∣ j := (hc.trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_right _ _)
    have hev := hc.trans (Nat.gcd_dvd_right _ _)
    obtain ⟨x,hx⟩ := hdv
    obtain ⟨y,hy⟩ := hjv
    obtain ⟨z,hz⟩ := hev
    have hM := Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
    change (k^2 * L) / d * d = k^2 * L at hM
    have hprod : L = x * z := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hk 2)
      rw [← hM, hz, hx]
      ring
    have hlt : y < x := by
      have hh := Finset.mem_range.mp hj
      rw [hy, hx] at hh
      exact lt_of_mul_lt_mul_left hh (by omega)
    refine ⟨⟨x,y⟩, Finset.mem_sigma.mpr
      ⟨Nat.mem_divisors.mpr ⟨⟨z,hprod⟩,hL.ne'⟩, Finset.mem_range.mpr hlt⟩, ?_⟩
    rw [hx, hy, mul_comm k x, mul_comm k y]

/-- For a positive index the full HNF set has the classical divisor sum cardinality. -/
theorem d3_hnf_total_count (M : ℕ) :
    (d3HNFIndices M).card = ∑ d ∈ M.divisors, d := by
  simp [d3HNFIndices, Finset.card_sigma]

/-- Each ray weight is repeated \(d\) times in the all-sublattice operator. -/
theorem d3_hnf_multiplier_sum (M : ℕ) (f : ℕ → ℂ) :
    (∑ p ∈ d3HNFIndices M, f p.1) = ∑ d ∈ M.divisors, (d : ℂ) * f d := by
  rw [d3HNFIndices, Finset.sum_sigma]
  simp [nsmul_eq_mul]

/-- Finite normalization of the all-sublattice multiplier from the
unit-modulus factors of the analytic identity (6.6). -/
theorem d3_hecke_multiplier_bound (M : ℕ) (z : ℕ → ℂ)
    (hz : ∀ d ∈ M.divisors, ‖z d‖ = 1) :
    ‖(Real.sqrt M : ℂ) * ∑ d ∈ M.divisors, z d‖ ≤
      Real.sqrt M * (M.divisors.card : ℝ) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ d ∈ M.divisors, ‖z d‖ := norm_sum_le _ _
    _ = _ := by
      rw [Finset.sum_congr rfl hz]
      simp

/-- The cyclic degree is exactly the square-divisor Möbius combination
of the all-sublattice Hermite counts. -/
theorem d3_cyclic_degree_square_divisors (M : ℕ) (hM : 0 < M) :
    (d3CyclicDegree M : ℤ) =
      ∑ k ∈ M.divisors.filter (fun k ↦ k^2 ∣ M), ArithmeticFunction.moebius k *
        ((∑ d ∈ (M / k^2).divisors, d : ℕ) : ℤ) := by
  rw [d3_cyclic_count, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  have hkpos : 0 < k := Nat.pos_of_mem_divisors hk
  split_ifs with h
  · have hkM : k^2 * (M / k^2) = M := Nat.mul_div_cancel' h
    have hL : 0 < M / k^2 := Nat.div_pos (Nat.le_of_dvd hM h) (pow_pos hkpos 2)
    have hf := d3_hnf_content_fiber (M / k^2) k hL hkpos
    rw [hkM, d3_hnf_total_count] at hf
    rw [hf]
  · have hf : (d3HNFIndices M).filter (fun p ↦ k ∣ d3HNFContent M p) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp, hc⟩ := Finset.mem_filter.mp hp
      have hd : p.1 ∣ M := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp).1).1
      have h₁ : k ∣ p.1 := (hc.trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _)
      have h₂ : k ∣ M / p.1 := hc.trans (Nat.gcd_dvd_right _ _)
      have hprod : k * k ∣ p.1 * (M / p.1) := mul_dvd_mul h₁ h₂
      rw [Nat.mul_div_cancel' hd, ← pow_two] at hprod
      exact h hprod
    simp [hf]

/-- The primitive-residue normalization of the degree simplifies to the
Dedekind product, in exact rational arithmetic. -/
theorem d3_hecke_degree_product (n : ℕ) (hn : 0 < n) :
    ((n : ℚ)^2 * ∏ p ∈ n.primeFactors, (1 - ((p : ℚ)⁻¹)^2)) / (n.totient : ℚ) =
      (n : ℚ) * ∏ p ∈ n.primeFactors, (1 + (p : ℚ)⁻¹) := by
  have hnφ : (0 : ℚ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  apply (div_eq_iff hnφ.ne').mpr
  rw [Nat.totient_eq_mul_prod_factors]
  calc
    _ = (n : ℚ)^2 * ∏ p ∈ n.primeFactors, ((1 + (p : ℚ)⁻¹) * (1 - (p : ℚ)⁻¹)) := by
      congr 1
      apply Finset.prod_congr rfl
      intro p _
      ring
    _ = _ := by rw [Finset.prod_mul_distrib]; ring

private def d3SquareMoebius : ArithmeticFunction ℤ :=
  ⟨fun n ↦ if n.sqrt ^ 2 = n then ArithmeticFunction.moebius n.sqrt else 0, by simp⟩

private theorem d3_squareMu_of_square (k : ℕ) :
    d3SquareMoebius (k^2) = ArithmeticFunction.moebius k := by
  simp [d3SquareMoebius, Nat.sqrt_eq']

private theorem d3_squareMu_not_square {n : ℕ} (h : ¬IsSquare n) :
    d3SquareMoebius n = 0 := by
  have h' : n.sqrt ^ 2 ≠ n := by
    intro he
    exact h ⟨n.sqrt, by rw [← pow_two, he]⟩
  simp [d3SquareMoebius, h']

private theorem d3_coprime_sq_multiplicative {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : a.Coprime b) : IsSquare (a*b) ↔ IsSquare a ∧ IsSquare b := by
  constructor
  · intro hs
    have hh := Nat.isSquare_iff_even_factorization.mp hs
    constructor
    · apply Nat.isSquare_iff_even_factorization.mpr
      intro p hp
      by_cases hpa : p ∣ a
      · have hpnb : ¬p ∣ b := fun hpb ↦ hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
        specialize hh p hp
        simpa [Nat.factorization_mul ha hb, Nat.factorization_eq_zero_of_not_dvd hpnb] using hh
      · simp [Nat.factorization_eq_zero_of_not_dvd hpa]
    · apply Nat.isSquare_iff_even_factorization.mpr
      intro p hp
      by_cases hpb : p ∣ b
      · have hpna : ¬p ∣ a := fun hpa ↦ hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
        specialize hh p hp
        simpa [Nat.factorization_mul ha hb, Nat.factorization_eq_zero_of_not_dvd hpna] using hh
      · simp [Nat.factorization_eq_zero_of_not_dvd hpb]
  · rintro ⟨⟨a',rfl⟩,⟨b',rfl⟩⟩
    exact ⟨a'*b', by ring⟩

private theorem d3_squareMoebius_multiplicative :
    d3SquareMoebius.IsMultiplicative := by
  constructor
  · simp [d3SquareMoebius]
  · intro a b hc
    have hm := ArithmeticFunction.isMultiplicative_moebius
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    have hs := d3_coprime_sq_multiplicative ha hb hc
    by_cases hsq : IsSquare (a*b)
    · obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := hs.mp hsq
      rw [← pow_two] at hx hy
      subst a
      subst b
      rw [← mul_pow, d3_squareMu_of_square, d3_squareMu_of_square, d3_squareMu_of_square]
      exact hm.map_mul_of_coprime (hc.of_dvd (dvd_pow_self _ (by decide)) (dvd_pow_self _ (by decide)))
    · rw [d3_squareMu_not_square hsq]
      by_cases ha' : IsSquare a
      · have hb' : ¬IsSquare b := fun h ↦ hsq (hs.mpr ⟨ha',h⟩)
        rw [d3_squareMu_not_square hb', mul_zero]
      · rw [d3_squareMu_not_square ha', zero_mul]

private def d3DegreeAF : ArithmeticFunction ℤ :=
  d3SquareMoebius * (ArithmeticFunction.sigma 1 : ArithmeticFunction ℤ)

private theorem d3_degree_af_multiplicative : d3DegreeAF.IsMultiplicative :=
  d3_squareMoebius_multiplicative.mul ArithmeticFunction.isMultiplicative_sigma.natCast

private theorem d3_degree_af_apply (n : ℕ) :
    d3DegreeAF n = ∑ k ∈ n.divisors,
      d3SquareMoebius k * (ArithmeticFunction.sigma 1 (n/k) : ℤ) := by
  rw [d3DegreeAF, ArithmeticFunction.mul_apply]
  simp only [ArithmeticFunction.natCoe_apply]
  exact Nat.sum_divisorsAntidiagonal (f := fun a b ↦
    d3SquareMoebius a * (ArithmeticFunction.sigma 1 b : ℤ))

private theorem d3_deg_af_square_reindex (n : ℕ) :
    d3DegreeAF n = ∑ k ∈ n.divisors.filter (fun k ↦ k^2 ∣ n),
      ArithmeticFunction.moebius k * (ArithmeticFunction.sigma 1 (n/k^2) : ℤ) := by
  rw [d3_degree_af_apply]
  calc
    _ = ∑ k ∈ n.divisors.filter (fun k ↦ k.sqrt ^ 2 = k),
        d3SquareMoebius k * (ArithmeticFunction.sigma 1 (n/k) : ℤ) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k hk hkn
      have hnsq : ¬ IsSquare k := by
        rintro ⟨x,rfl⟩
        exact hkn (Finset.mem_filter.mpr ⟨hk, by simp [Nat.sqrt_eq, pow_two]⟩)
      rw [d3_squareMu_not_square hnsq, zero_mul]
    _ = _ := by
      symm
      apply Finset.sum_bij (fun (a : ℕ) _ ↦ a^2)
      · intro a ha
        obtain ⟨ha, hv⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hv, (Nat.mem_divisors.mp ha).2⟩,
          by simp [Nat.sqrt_eq']⟩
      · intro a _ b _ h
        exact Nat.pow_left_injective (by decide : 2 ≠ 0) h
      · intro a ha
        obtain ⟨ha,hs⟩ := Finset.mem_filter.mp ha
        refine ⟨a.sqrt, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, (Nat.mem_divisors.mp ha).2⟩, ?_⟩, hs⟩
        · have hsd : a.sqrt^2 ∣ n := by
            rw [hs]
            exact (Nat.mem_divisors.mp ha).1
          exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hsd
        · rw [hs]
          exact (Nat.mem_divisors.mp ha).1
      · intro a _
        rw [d3_squareMu_of_square]

private theorem d3_squareMu_prime_pow (p i : ℕ) (hp : p.Prime) :
    d3SquareMoebius (p^i) = if i = 0 then 1 else if i = 2 then -1 else 0 := by
  by_cases hi : i = 0
  · simp [hi, d3SquareMoebius]
  by_cases hj : i = 2
  · simp [hj, d3_squareMu_of_square, ArithmeticFunction.moebius_apply_prime hp]
  rw [ite_eq_right hi, ite_eq_right hj]
  by_cases hs : IsSquare (p^i)
  · obtain ⟨x, hx⟩ := hs
    rw [← pow_two] at hx
    have hd : x ∣ p^i := by rw [hx]; exact dvd_pow_self _ (by decide)
    obtain ⟨j, _, hxj⟩ := (Nat.dvd_prime_pow hp).mp hd
    rw [hx, d3_squareMu_of_square, hxj]
    rw [hxj, ← pow_mul] at hx
    have hji := Nat.pow_right_injective hp.two_le hx
    have hj0 : j ≠ 0 := by omega
    have hj1 : j ≠ 1 := by omega
    rw [ArithmeticFunction.moebius_apply_prime_pow hp hj0, ite_eq_right hj1]
  · exact d3_squareMu_not_square hs

private theorem d3_degree_af_prime_pow (p i : ℕ) (hp : p.Prime) (hi : 0 < i) :
    d3DegreeAF (p^i) = (p : ℤ)^i + (p : ℤ)^(i-1) := by
  rw [d3_degree_af_apply, Nat.sum_divisors_prime_pow hp]
  have ht (j : ℕ) :
      d3SquareMoebius (p^j) * (ArithmeticFunction.sigma 1 (p^i / p^j) : ℤ) =
        (if j = 0 then (ArithmeticFunction.sigma 1 (p^i) : ℤ) else 0) -
        (if j = 2 then (ArithmeticFunction.sigma 1 (p^i / p^2) : ℤ) else 0) := by
    rw [d3_squareMu_prime_pow p j hp]
    by_cases h₀ : j = 0
    · subst j
      simp
    by_cases h₂ : j = 2
    · subst j
      simp
    simp [h₀, h₂]
  simp_rw [ht, Finset.sum_sub_distrib]
  by_cases hi₂ : i = 1
  · subst i
    simp
    have hσ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
    have hσ' : ArithmeticFunction.sigma 1 p = p + 1 := by
      simpa [Finset.sum_range_succ, add_comm] using hσ
    exact_mod_cast hσ'
  · have hi' : 2 ≤ i := by omega
    have hfirst : 0 ∈ Finset.range (i+1) := Finset.mem_range.mpr (by omega)
    have hsecond : 2 ∈ Finset.range (i+1) := Finset.mem_range.mpr (by omega)
    have hs₁ : (∑ j ∈ Finset.range (i+1),
        (if j = 0 then (ArithmeticFunction.sigma 1 (p^i) : ℤ) else 0)) =
          (ArithmeticFunction.sigma 1 (p^i) : ℤ) := by simp [hfirst]
    have hs₂ : (∑ j ∈ Finset.range (i+1),
        (if j = 2 then (ArithmeticFunction.sigma 1 (p^i / p^2) : ℤ) else 0)) =
          (ArithmeticFunction.sigma 1 (p^i / p^2) : ℤ) := by simp [hsecond]
    rw [hs₁, hs₂]
    have hpdiv : p^i / p^2 = p^(i-2) := by
      conv_lhs => lhs; rw [← Nat.sub_add_cancel hi', pow_add, mul_comm]
      rw [Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)]
    rw [hpdiv, ArithmeticFunction.sigma_one_apply_prime_pow hp,
      ArithmeticFunction.sigma_one_apply_prime_pow hp]
    push_cast
    have hr : (∑ j ∈ Finset.range i, (p : ℤ)^j) =
        (∑ j ∈ Finset.range ((i-2)+1), (p : ℤ)^j) + (p : ℤ)^(i-1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ i), Finset.sum_range_succ]
      rw [show i - 1 = i - 2 + 1 by omega]
    rw [Finset.sum_range_succ, hr]
    ring

private theorem d3_degree_af_product (n : ℕ) (hn : 0 < n) :
    (d3DegreeAF n : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 + (p : ℚ)⁻¹) := by
  rw [d3_degree_af_multiplicative.multiplicative_factorization _ hn.ne']
  push_cast
  calc
    _ = ∏ p ∈ n.primeFactors,
        (p : ℚ)^(n.factorization p) * (1 + (p : ℚ)⁻¹) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hpprime := Nat.prime_of_mem_primeFactors hp
      have hfac : 0 < n.factorization p := by
        exact Nat.pos_of_ne_zero (by
          have hs : p ∈ n.factorization.support := by simpa using hp
          exact Finsupp.mem_support_iff.mp hs)
      change (d3DegreeAF (p ^ n.factorization p) : ℚ) =
        (p : ℚ) ^ n.factorization p * (1 + (p : ℚ)⁻¹)
      rw [d3_degree_af_prime_pow _ _ hpprime hfac]
      push_cast
      generalize n.factorization p = k at hfac ⊢
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hfac.ne'
      simp only [pow_succ, Nat.succ_sub_one]
      have hpQ : ((p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hpprime.ne_zero
      field_simp
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      have hs : (∏ x ∈ n.primeFactors, (x : ℚ)^n.factorization x) = (n : ℚ) := by
        exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
      rw [hs]

/-- Exact common-cover degree on the cyclic Hermite fiber. -/
theorem d3_hecke_degree_hnf (n : ℕ) (hn : 0 < n) :
    (d3CyclicDegree n : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 + (p : ℚ)⁻¹) := by
  have h : (d3CyclicDegree n : ℤ) = d3DegreeAF n := by
    rw [d3_cyclic_degree_square_divisors n hn, d3_deg_af_square_reindex]
    simp only [ArithmeticFunction.sigma_one_apply]
  have hcast : (d3CyclicDegree n : ℚ) = (d3DegreeAF n : ℚ) := by exact_mod_cast h
  exact hcast.trans (d3_degree_af_product n hn)

/-- The product degree bounds the index from below, as needed when normalizing
the continuous-spectrum coefficients. -/
theorem d3_hecke_degree_ge (n : ℕ) (hn : 0 < n) : n ≤ d3CyclicDegree n := by
  have h : (n : ℚ) ≤ (d3CyclicDegree n : ℚ) := by
    rw [d3_hecke_degree_hnf n hn]
    calc
      _ = (n : ℚ) * 1 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.one_le_prod₀ fun p _ ↦ le_add_of_nonneg_right (by positivity)
  exact_mod_cast h

end FareyGoldbach.MajorArcSchatten4

namespace FareyGoldbach.MajorArcSchatten4

open scoped BigOperators

theorem principal_balance (kappa : ℚ) :
    3 + 4 * kappa + (1/2 - 2 * kappa) = 7/2 + 2 * kappa ∧
    4 - (1/2 - 2 * kappa) = 7/2 + 2 * kappa := by
  constructor <;> ring

theorem weyl_trace_exponent : (7/2 : ℚ) + 2 * (1/6) = 23/6 := by
  norm_num

theorem coefficient_threshold : (4 - 23/6 : ℚ) / 4 = 1/24 := by
  norm_num

theorem exception_exponent (δ : ℚ) :
    1 + 23/6 - (4 - 4 * δ) = 5/6 + 4 * δ := by
  ring

theorem exception_sublinear (δ : ℚ) (h : δ < 1/24) :
    5/6 + 4 * δ < 1 := by
  linarith

theorem grh_trace_exponent : (7/2 : ℚ) + 2 * 0 = 7/2 := by
  norm_num

theorem rank_lower_exponent : (2 : ℚ) * 2 - 1/2 = 7/2 := by
  norm_num

theorem fiber_ratio_exponent (l₁ l₂ g : ℚ) :
    (3/2 - g) + (l₁ + l₂ - 1/2 - g)
      - ((1/2 + l₁ - g) + (1/2 + l₂ - g)) = 0 := by
  ring

theorem fiber_ratio_identity (s B₁ B₂ g Y₁ : ℚ)
    (hB₁ : B₁ ≠ 0) (hB₂ : B₂ ≠ 0) (hg : g ≠ 0) (hY₁ : Y₁ ≠ 0) :
    (|s| / g) * ((B₂ / g) / Y₁) / ((B₁ / g) * (B₂ / g))
      = |s| / (B₁ * Y₁) := by
  field_simp

theorem high_sector_exponent (Δ : ℚ) :
    1 + (3 - Δ) = 4 - Δ := by
  ring

theorem low_sector_gap (η θ : ℚ) :
    4 - (7/2 + θ + 2 * η) = 1/2 - θ - 2 * η := by
  ring

theorem schatten_cut_exponent (Δ : ℚ) :
    1/2 + (4 - Δ)/4 = 3/2 - Δ/4 := by
  ring

theorem d3_lattice_second_coordinate (H t d k : ℚ) (hH : H ≠ 0) :
    (t / H) * d + H * k = (t * d + H ^ 2 * k) / H := by
  field_simp

theorem d3_hecke_lower_left (H g u v a : ℚ) (hH : H ≠ 0) (hu : u ≠ 0) :
    ((g * u * a) / H) * (v / u) = (g * v * a) / H := by
  field_simp

theorem d3_gcd_count_cancellation (H g : ℚ) (hH : H ≠ 0) (hg : g ≠ 0) :
    (H / g)^2 * (g / H)^2 = 1 := by
  field_simp

theorem d3_gcd_sum (H : ℚ) (R : ℕ) (hH : H ≠ 0) :
    (∑ i ∈ Finset.range R,
      (H / ((i : ℚ) + 1))^2 * (((i : ℚ) + 1) / H)^2) = (R : ℚ) := by
  calc
    _ = ∑ i ∈ Finset.range R, (1 : ℚ) := by
      apply Finset.sum_congr rfl
      intro i _
      exact d3_gcd_count_cancellation H ((i : ℚ) + 1) hH (by positivity)
    _ = (R : ℚ) := by simp

theorem d3_gram_square (q H : ℚ) (h : H ^ 2 = q) :
    (q * H)^2 = q^3 := by
  calc
    (q * H)^2 = q^2 * H^2 := by ring
    _ = q^3 := by
      rw [h]
      ring

theorem d3_discrepancy_exponent : (3 : ℚ) + 5/6 = 23/6 := by
  norm_num

theorem d3_haar_trace_exponent : (3 : ℚ) + 1/2 = 7/2 := by
  norm_num

theorem d3_fixed_cut_exponent : (1/2 : ℚ) + (23/6)/4 = 35/24 := by
  norm_num

theorem d3_major_handoff (η : ℚ) (h : 1/24 ≤ η) :
    3/2 - η ≤ 35/24 := by
  linarith

/-- The two sector budgets of (4) reach the target exponent simultaneously. -/
theorem shifted_sector_target (Δ η θ : ℝ)
    (hΔ : 1 / 6 ≤ Δ) (hθ : θ + 2 * η ≤ 1 / 3) :
    (4 - Δ ≤ 23 / 6) ∧ (7 / 2 + θ + 2 * η ≤ 23 / 6) := by
  constructor <;> linarith

theorem shifted_positive_theta_requires_eta (η θ : ℝ)
    (hθ : 0 < θ) (hscale : θ + 2 * η ≤ 1 / 3) : η < 1 / 6 := by
  linarith

theorem shifted_concrete_parameters :
    (1 / 24 : ℚ) ≤ 1 / 16 ∧ (1 / 16 : ℚ) < 1 / 4 ∧
      0 < (1 / 8 : ℚ) ∧ (1 / 8 : ℚ) + 2 * (1 / 16) ≤ 1 / 3 := by
  norm_num

theorem d3_raw_exponent (η : ℝ) (hη : 1 / 24 ≤ η) :
    max (35 / 24) (3 / 2 - η) = 35 / 24 := by
  apply max_eq_left
  linarith

theorem nonprincipal_exponent (κ : ℚ) :
    4 - 1 + (1 / 2 + 2 * κ) = 7 / 2 + 2 * κ := by ring

theorem zero_mode_exponent :
    (23 / 6 : ℚ) + 1 - 4 = 5 / 6 := by norm_num

theorem exception_with_epsilon_sublinear (δ ε : ℝ)
    (hε : ε < 1 / 6 - 4 * δ) : 5 / 6 + 4 * δ + ε < 1 := by linarith

end FareyGoldbach.MajorArcSchatten4

namespace FareyGoldbach.MajorArcSchatten4

open scoped BigOperators ComplexConjugate Matrix

noncomputable section

/-- A single Poisson zero-mode spike forces the fourth moment at the raw scale. -/
theorem raw_zero_mode_spike {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A B ℂ) (a : A) (b : B) (F : ℂ) (q : ℝ)
    (hq : 0 ≤ q) (hPoisson : ‖M a b - (q : ℂ) * F‖ ≤ q * ‖F‖ / 2) :
    q ^ 4 * (‖F‖ / 2) ^ 4 ≤ fourthMoment M := by
  have hl : q * ‖F‖ ≤ ‖M a b‖ + ‖M a b - (q : ℂ) * F‖ := by
    calc
      _ = ‖(q : ℂ) * F‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq]
      _ = ‖M a b - (M a b - (q : ℂ) * F)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  have hbound : q * (‖F‖ / 2) ≤ ‖M a b‖ := by linarith
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hbound 4).trans (entry_fourth_le M a b)

/-- The signed Gram convention used in §6. -/
def rowGram {A B : Type*} [Fintype A] (M : Matrix A B ℂ)
    (w : A → ℝ) (i j : B) : ℂ :=
  ∑ a, (w a : ℂ) * M a i * conj (M a j)

/-- Row weights enter the Gram matrix once and the column weights enter its square once. -/
theorem d3_weighted_moment {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A B ℂ) (w : A → ℝ) (v : B → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hv : ∀ b, 0 ≤ v b) :
    fourthMoment (weightedWindow M w v) = d3Energy v (rowGram M w) := by
  simpa only [d3Energy, rowGram, Complex.star_def] using
    weighted_window_gram_energy M w v hw hv

/-- Reindex the complete column-pair sum by the positive gcd. -/
theorem d3_column_gcd_reindex {B : Type*} [Fintype B] (R : ℕ) (column : B → ℕ)
    (hpos : ∀ b, 0 < column b) (hmax : ∀ b, column b ≤ R) (E : B × B → ℝ) :
    (∑ p, E p) = ∑ g ∈ Finset.range R,
      ∑ p ∈ Finset.univ.filter (fun p : B × B => Nat.gcd (column p.1) (column p.2) - 1 = g), E p := by
  classical
  symm
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  have hd : 0 < Nat.gcd (column p.1) (column p.2) :=
    Nat.gcd_pos_of_pos_left _ (hpos p.1)
  have hle : Nat.gcd (column p.1) (column p.2) ≤ R :=
    (Nat.le_of_dvd (hpos p.1) (Nat.gcd_dvd_left _ _)).trans (hmax p.1)
  have hm : Nat.gcd (column p.1) (column p.2) - 1 ∈ Finset.range R :=
    Finset.mem_range.mpr (by omega)
  simp [eq_comm, hm]

/-- The open discrepancy assumption in (6.9) implies the stated original-kernel bound. -/
theorem d3_fixed_bilinear {A B : Type*} [Fintype A] [Fintype B]
    (Kmaj J : Matrix A B ℂ) (x : A → ℂ) (y : B → ℂ)
    (w : B → ℝ) (hw : ∀ b, 0 ≤ w b) (G D ρ : B → B → ℂ) (c : ℂ)
    {q H CA CB CM CD Cρ η epsM epsD eps : ℝ}
    (hq : 1 < q) (hH : 0 ≤ H) (hHq : H ^ 2 = q)
    (hCA : 0 ≤ CA) (hCB : 0 ≤ CB) (hCM : 0 ≤ CM) (hCD : 0 ≤ CD) (hCρ : 0 ≤ Cρ)
    (hη : 1 / 24 ≤ η ∧ η < 1 / 4) (heM : epsM ≤ eps) (heD : epsD / 4 ≤ eps)
    (hrow : (Fintype.card A : ℝ) ≤ CA * H) (hcol : (Fintype.card B : ℝ) ≤ CB * H)
    (hx : ∀ a, ‖x a‖ ≤ 1) (hy : ∀ b, ‖y b‖ ≤ 1)
    (major : (∑ i, ∑ j, ‖Kmaj i j‖) ≤ CM * q ^ (3 / 2 - η + epsM))
    (hWindow : fourthMoment J ≤ d3Energy w G)
    (hGram : ∀ i j, G i j = ((q * H : ℝ) : ℂ) * (D i j + c * ρ i j))
    (haar : d3Energy w ρ ≤ Cρ * q ^ (1 / 2 + epsD))
    (condition69 : d3Energy w D ≤ CD * q ^ (5 / 6 + epsD)) :
    ‖bilinearValue (Kmaj + J) x y‖ ≤
      (CM + (CA * CB) ^ (1 / 2 : ℝ) *
        (2 * (CD + Complex.normSq c * Cρ)) ^ (1 / 4 : ℝ)) * q ^ (35 / 24 + eps) := by
  have htrace := (d3_discrepancy_trace_budget_iff w hw G D ρ c q H epsD Cρ
    hq.le hHq hCρ hGram haar).1 CD condition69
  have hassume : fourthMoment J ≤ 2 * (CD + Complex.normSq c * Cρ) *
      q ^ (4 - (1 / 6 : ℝ) + epsD) := by
    rw [show (4 - (1 / 6 : ℝ)) = 23 / 6 by norm_num]
    exact hWindow.trans htrace
  have hCT : 0 ≤ 2 * (CD + Complex.normSq c * Cρ) :=
    mul_nonneg (by norm_num) (add_nonneg hCD (mul_nonneg (Complex.normSq_nonneg _) hCρ))
  have hFinal := major_minor_bilinear_le Kmaj J x y hq hH hHq hCA hCB hCM
    hCT hrow hcol hx hy major hassume heM heD
  have hCut : (1 / 6 : ℝ) / 4 = 1 / 24 := by norm_num
  rw [hCut, min_eq_right hη.1] at hFinal
  simpa only [show (3 / 2 - 1 / 24 : ℝ) = 35 / 24 by norm_num] using hFinal

/-- Each row-column product permutes a complete twist set. -/
theorem twist_mean_frobenius_eq {A B U : Type*} [Fintype A] [Fintype B] [Group U] [Fintype U]
    (row : A → U) (col : B → U) (J : U → ℂ) (w : A → ℝ) (v : B → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hv : ∀ b, 0 ≤ v b) :
    (∑ h, frobeniusSq (weightedWindow (Matrix.of fun a b => J (h * row a * col b)) w v)) /
        (Fintype.card U : ℝ) =
      ((∑ a, w a) * (∑ b, v b)) / (Fintype.card U : ℝ) * ∑ t, Complex.normSq (J t) := by
  let E : ℝ := ∑ t, Complex.normSq (J t)
  have entry (h : U) (a : A) (b : B) :
      Complex.normSq (weightedWindow (Matrix.of fun i j => J (h * row i * col j)) w v a b) =
        (w a * v b) * Complex.normSq (J (h * row a * col b)) := by
    simp only [weightedWindow, rowMask, columnMask, Matrix.of_apply, map_mul, Complex.normSq_ofReal]
    rw [← pow_two, Real.sq_sqrt (hw a), ← pow_two, Real.sq_sqrt (hv b)]
    ring
  have perm (a : A) (b : B) : (∑ h, Complex.normSq (J (h * row a * col b))) = E := by
    simpa only [Equiv.coe_mulRight, mul_assoc] using Equiv.sum_comp (Equiv.mulRight (row a * col b))
      (fun h => Complex.normSq (J h))
  have total : (∑ h : U, ∑ b, ∑ a, (w a * v b) * Complex.normSq (J (h * row a * col b))) =
      ((∑ a, w a) * ∑ b, v b) * E := by
    calc
      _ = ∑ b, ∑ a, ∑ h, (w a * v b) * Complex.normSq (J (h * row a * col b)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ b, ∑ a, (w a * v b) * E := by
        simp_rw [← Finset.mul_sum, perm]
      _ = ∑ b, (∑ a, w a) * (v b * E) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun a _ => by ring)
      _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  simp_rw [frobeniusSq, entry, total]
  change ((∑ a, w a) * (∑ b, v b)) * E / (Fintype.card U : ℝ) = _
  ring

/-- A supplied squared Frobenius lower bound has the same power exponent as the GRH upper bound. -/
theorem rank_lower_scaled {A B X : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (twists : Finset X) (ht : twists.Nonempty) (M : X → Matrix A B ℂ)
    {q H C Ccol : ℝ} (hq : 1 < q) (hH : 0 < H) (hHq : H ^ 2 = q)
    (hC : 0 ≤ C) (hcol : (Fintype.card B : ℝ) ≤ Ccol * H)
    (hF : C * q ^ 2 * Real.log q ≤
      (∑ h ∈ twists, frobeniusSq (M h)) / (twists.card : ℝ)) :
    C ^ 2 / Ccol * q ^ (7 / 2 : ℝ) * Real.log q ^ 2 ≤
      (∑ h ∈ twists, fourthMoment (M h)) / (twists.card : ℝ) := by
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hcp : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpow : H = q ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow, ← hHq, Real.sqrt_sq hH.le]
  have hscale : (q ^ (4 : ℕ)) / H = q ^ (7 / 2 : ℝ) := by
    rw [hpow, ← Real.rpow_natCast q 4, ← Real.rpow_sub hq₀]
    norm_num
  calc
    _ = (C * q ^ 2 * Real.log q) ^ 2 / (Ccol * H) := by
      rw [← hscale]
      ring
    _ ≤ (C * q ^ 2 * Real.log q) ^ 2 / (Fintype.card B : ℝ) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hcp hcol
    _ ≤ ((∑ h ∈ twists, frobeniusSq (M h)) / (twists.card : ℝ)) ^ 2 /
        (Fintype.card B : ℝ) :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hC (sq_nonneg _))
          (Real.log_nonneg hq.le)) hF 2) hcp.le
    _ ≤ _ := trace_rank_floor twists ht M

/-- Markov's bound for the common exceptional set on the complete twist space. -/
theorem exceptional_twist_bound {X : Type*} [Fintype X] [Nonempty X]
    (T : X → ℝ) {q δ ε C : ℝ}
    (hq : 1 < q) (hC : 0 ≤ C) (hT : ∀ h, 0 ≤ T h) (hsize : (Fintype.card X : ℝ) ≤ q)
    (havg : (∑ h, T h) / (Fintype.card X : ℝ) ≤ C * q ^ (23 / 6 + ε)) :
    ((badTwists q δ T).card : ℝ) ≤ C * q ^ (5 / 6 + 4 * δ + ε) := by
  classical
  exact markov_weyl_exception_bound Finset.univ Finset.univ_nonempty T (fun h _ => hT h)
    hq hC (by simpa using hsize) (by simpa using havg)

/-- Every pair of coefficient vectors uses the same good-twist set. -/
theorem good_twist_simultaneous {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    (Kmaj J : X → Matrix A B ℂ) {q H CA CB CM η δ ε : ℝ}
    (hq : 1 < q) (hH : 0 ≤ H) (hHq : H ^ 2 = q) (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (hCM : 0 ≤ CM) (hδ : 0 ≤ δ ∧ δ < 1 / 24) (hη : 1 / 24 ≤ η) (hε : 0 ≤ ε)
    (hrow : (Fintype.card A : ℝ) ≤ CA * H) (hcol : (Fintype.card B : ℝ) ≤ CB * H)
    (major : ∀ h, (∑ i, ∑ j, ‖Kmaj h i j‖) ≤ CM * q ^ (3 / 2 - η + ε)) :
    ∀ h ∉ badTwists q δ (fun t => fourthMoment (J t)),
      ∀ (x : A → ℂ) (y : B → ℂ), (∀ a, ‖x a‖ ≤ 1) → (∀ b, ‖y b‖ ≤ 1) →
        ‖bilinearValue (Kmaj h + J h) x y‖ ≤
          (CM + (CA * CB) ^ (1 / 2 : ℝ)) * q ^ (3 / 2 - δ + ε) := by
  intro h hh x y hx hy
  have htrace : fourthMoment (J h) ≤ (1 : ℝ) * q ^ (4 - 4 * δ + 0) := by
    simpa only [one_mul, add_zero] using (good_twist_trace hh)
  have cut := major_minor_bilinear_le (Kmaj h) (J h) x y hq hH hHq hCA hCB hCM
    (by norm_num) hrow hcol hx hy (major h) htrace (le_refl ε) (by simpa using hε)
  have hδdiv : 4 * δ / 4 = δ := by ring
  rw [hδdiv, min_eq_right (by linarith [hδ.2] : δ ≤ η), Real.one_rpow, mul_one] at cut
  exact cut

end

end FareyGoldbach.MajorArcSchatten4
