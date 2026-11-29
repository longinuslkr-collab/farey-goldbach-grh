import Mathlib
import FareyGoldbach.QuantitativeTarget3A
import FareyGoldbach.RoughPrimeParity
import FareyGoldbach.SharpRankin

/-!
# Midscale and localized parity

Deterministic certificates for Paper 5, Sections 2–7 and Appendix A. The module proves
the exponent and limit comparisons, finite Fourier and counting identities, short-window
assembly, localization boundaries, and shared-cofactor diagonalization. Inequalities that
consume an analytic estimate state that estimate explicitly on the finite data they use.
-/

open scoped BigOperators Classical Topology

namespace MidscaleLocalizedParity

noncomputable section

set_option autoImplicit false

section SharpBox

open MeasureTheory

/-! ## Theorem 1: sharp box exponents, Fourier energy, and the endpoint -/

def b₀ (γ : ℝ) : ℝ := max (1 - γ) ((1 + γ) / 2)

def b (γ : ℝ) : ℝ := max ((1 + γ) / 2) (min (1 - γ) (3 / 4))

def ell (γ : ℝ) : ℝ := 2 * b γ - 1

abbrev win := ell

theorem b_is_min (γ : ℝ) :
    b γ = min (b₀ γ) (max ((1 + γ) / 2) (3 / 4)) := by
  unfold b b₀
  rw [max_min_distrib_left, max_comm ((1 + γ) / 2) (1 - γ)]

theorem b_small {γ : ℝ} (h : γ ≤ 1 / 4) : b γ = 3 / 4 := by
  unfold b
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

theorem b_middle {γ : ℝ} (h₁ : 1 / 4 ≤ γ) (h₂ : γ ≤ 1 / 3) : b γ = 1 - γ := by
  unfold b
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

theorem b_large {γ : ℝ} (h : 1 / 3 ≤ γ) : b γ = (1 + γ) / 2 := by
  apply max_eq_left
  exact (min_le_left _ _).trans (by linarith)

theorem ell_formula (γ : ℝ) :
    ell γ = max γ (min (1 - 2 * γ) (1 / 2)) := by
  unfold ell b
  rw [mul_max_of_nonneg _ _ (by norm_num), sub_eq_add_neg, ← max_add_add_right,
    mul_min_of_nonneg _ _ (by norm_num), ← min_add_add_right]
  congr 1
  · ring
  · congr 1 <;> ring

theorem ell_small {γ : ℝ} (h : γ ≤ 1 / 4) : ell γ = 1 / 2 := by
  norm_num [ell, b_small h]

theorem ell_middle {γ : ℝ} (h₁ : 1 / 4 ≤ γ) (h₂ : γ ≤ 1 / 3) :
    ell γ = 1 - 2 * γ := by
  rw [ell, b_middle h₁ h₂]
  ring

theorem ell_large {γ : ℝ} (h : 1 / 3 ≤ γ) : ell γ = γ := by
  rw [ell, b_large h]
  ring

theorem b_at_third : b (1 / 3) = 2 / 3 := by
  rw [b_large le_rfl]
  norm_num

theorem ell_at_third : ell (1 / 3) = 1 / 3 :=
  ell_large le_rfl

theorem b_global_minimum (γ : ℝ) : 2 / 3 ≤ b γ := by
  by_cases h₁ : γ ≤ 1 / 4
  · rw [b_small h₁]
    norm_num
  by_cases h₂ : γ ≤ 1 / 3
  · rw [b_middle (le_of_lt (lt_of_not_ge h₁)) h₂]
    linarith
  · rw [b_large (le_of_lt (lt_of_not_ge h₂))]
    linarith

theorem ell_global_minimum (γ : ℝ) : 1 / 3 ≤ ell γ := by
  unfold ell
  linarith [b_global_minimum γ]

theorem ell_midscale_upper {γ : ℝ} (hγ : γ ≤ 1 / 2) : ell γ ≤ 1 / 2 := by
  rw [ell_formula]
  exact max_le hγ (min_le_right _ _)

theorem midscale_window_gap {γ η : ℝ} (hγ : γ ≤ 5 / 11) :
    η ≤ (1 / 2 + η) - ell γ := by
  linarith [ell_midscale_upper (γ := γ) (by linarith)]

theorem markov_exponent (γ lambdaWin : ℝ) :
    let d := lambdaWin - ell γ
    (2 + ell γ + d / 4) - 2 * (1 - d / 8) = lambdaWin - d / 2 := by
  dsimp
  ring

theorem lower_exponent {γ δ : ℝ} (hγ : γ ≠ 1) :
    (((1 + γ) / 2) - δ - γ) / (1 - γ) = 1 / 2 - δ / (1 - γ) := by
  field_simp [sub_ne_zero.mpr (Ne.symm hγ)]
  ring

theorem lower_exponent_gap {γ δ : ℝ} (hγ : γ < 1) (hδ : 0 < δ)
    (hsmall : δ < (1 - γ) / 4) :
    0 < 1 / 2 - δ / (1 - γ) ∧ 1 / 2 - δ / (1 - γ) < (1 / 2 : ℝ) := by
  have hp : 0 < 1 - γ := sub_pos.mpr hγ
  have hratio : δ / (1 - γ) < 1 / 4 := (div_lt_iff₀ hp).2 (by linarith)
  have hpos : 0 < δ / (1 - γ) := div_pos hδ hp
  constructor <;> linarith

/-- The exponential character `e(t) = exp(2π i t)`. -/
def e (t : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

theorem continuous_e : Continuous e := by unfold e; fun_prop

theorem e_add (a b : ℝ) : e (a + b) = e a * e b := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem conj_e (a : ℝ) : (starRingEnd ℂ) (e a) = e (-a) := by
  rw [e, e, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg]
  ring_nf

theorem circle_orthogonality (n : ℤ) :
    (∫ α in (0 : ℝ)..1, e (α * (n : ℝ))) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [hn, e]
  have hc : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ≠ 0 := by
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero) (by exact_mod_cast hn)
  have hexp : ∀ α : ℝ, e (α * (n : ℝ)) =
      Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * (α : ℂ)) := by
    intro α
    unfold e
    push_cast
    congr 1
    ring
  simp_rw [hexp]
  rw [integral_exp_mul_complex hc, ite_eq_right hn]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
  rw [mul_comm (2 * (Real.pi : ℂ) * Complex.I), Complex.exp_int_mul_two_pi_mul_I, sub_self,
    zero_div]

def trigonometricPoly (S : Finset ℤ) (f : ℤ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ S, f n * e (α * (n : ℝ))

theorem continuous_trigonometricPoly (S : Finset ℤ) (f : ℤ → ℂ) :
    Continuous (trigonometricPoly S f) := by
  unfold trigonometricPoly
  exact continuous_finsetSum _ fun n _ => continuous_const.mul
    (continuous_e.comp (continuous_id.mul continuous_const))

def boxCoeff (U A : Finset ℕ) (c : ℕ → ℂ) (n : ℤ) : ℂ :=
  ∑ u ∈ U, ∑ a ∈ A, if (u : ℤ) * (a : ℤ) = n then c a else 0

def addConvOn (S T : Finset ℤ) (f g : ℤ → ℂ) (k : ℤ) : ℂ :=
  ∑ n ∈ S, if k - n ∈ T then f n * g (k - n) else 0

theorem box_fourier_factor (U A : Finset ℕ) (S : Finset ℤ) (c : ℕ → ℂ) (α : ℝ)
    (hs : ∀ u ∈ U, ∀ a ∈ A, (u : ℤ) * (a : ℤ) ∈ S) :
    trigonometricPoly S (boxCoeff U A c) α =
      ∑ a ∈ A, c a * (∑ u ∈ U, e (α * (u : ℝ) * (a : ℝ))) := by
  simp only [trigonometricPoly, boxCoeff, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := S), Finset.sum_comm (s := A)]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_comm (s := S)]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq_of_mem S _ _ (hs u hu a ha)]
  simp only [Int.cast_mul, Int.cast_natCast, mul_assoc]

theorem additive_fourier_factor (S T V : Finset ℤ) (f g : ℤ → ℂ) (α : ℝ)
    (hV : ∀ x ∈ S, ∀ y ∈ T, x + y ∈ V) :
    trigonometricPoly V (addConvOn S T f g) α =
      trigonometricPoly S f α * trigonometricPoly T g α := by
  simp only [trigonometricPoly, addConvOn, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := V), Finset.sum_comm (s := T)]
  apply Finset.sum_congr rfl
  intro x hx
  have hsum (k : ℤ) :
      (if k - x ∈ T then f x * g (k - x) else 0) * e (α * (k : ℝ)) =
        ∑ y ∈ T, if x + y = k then f x * g y * e (α * (k : ℝ)) else 0 := by
    simp_rw [show ∀ y : ℤ, x + y = k ↔ y = k - x by intro y; omega]
    rw [Finset.sum_ite_eq']
    split_ifs <;> simp
  simp_rw [hsum]
  rw [Finset.sum_comm (s := V)]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Finset.sum_ite_eq_of_mem V _ _ (hV x hx y hy), Int.cast_add, mul_add, e_add]
  ring

private theorem intervalIntegral_mode (c : ℂ) (n : ℤ) :
    (∫ α in (0 : ℝ)..1, c * e (α * (n : ℝ))) = if n = 0 then c else 0 := by
  rw [intervalIntegral.integral_const_mul, circle_orthogonality]
  split_ifs <;> simp

theorem finite_parseval (S : Finset ℤ) (f : ℤ → ℂ) :
    (∫ α in (0 : ℝ)..1, ‖trigonometricPoly S f α‖ ^ 2) =
      ∑ n ∈ S, ‖f n‖ ^ 2 := by
  have hterm (m n : ℤ) :
      Continuous (fun α : ℝ => (f n * (starRingEnd ℂ) (f m)) * e (α * ((n - m : ℤ) : ℝ))) :=
    continuous_const.mul (continuous_e.comp (continuous_id.mul continuous_const))
  have hpoint (α : ℝ) :
      ((‖trigonometricPoly S f α‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ S, ∑ n ∈ S, (f n * (starRingEnd ℂ) (f m)) * e (α * ((n - m : ℤ) : ℝ)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [trigonometricPoly, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, conj_e]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro n _
    rw [Int.cast_sub, mul_sub, sub_eq_add_neg, e_add]
    ring_nf
  have hcontinuous : Continuous fun α : ℝ => ‖trigonometricPoly S f α‖ ^ 2 :=
    (continuous_trigonometricPoly S f).norm.pow _
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  change Complex.ofRealCLM (∫ α in (0 : ℝ)..1, ‖trigonometricPoly S f α‖ ^ 2) = _
  rw [← Complex.ofRealCLM.intervalIntegral_comp_comm
    (hcontinuous.intervalIntegrable (0 : ℝ) 1)]
  change (∫ α in (0 : ℝ)..1, ((‖trigonometricPoly S f α‖ ^ 2 : ℝ) : ℂ)) = _
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral_mode, sub_eq_zero]
      rw [Finset.sum_ite_eq', ite_eq_left hm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · exact fun n _ => (hterm m n).intervalIntegrable _ _
  · exact fun m _ => (continuous_finsetSum _ fun n _ => hterm m n).intervalIntegrable _ _

theorem convolution_energy (S T V : Finset ℤ) (f g : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hV : ∀ x ∈ S, ∀ y ∈ T, x + y ∈ V)
    (hF : ∀ α ∈ Set.Icc (0 : ℝ) 1, ‖trigonometricPoly S f α‖ ≤ C) :
    (∑ k ∈ V, ‖addConvOn S T f g k‖ ^ 2) ≤ C ^ 2 * (∑ k ∈ T, ‖g k‖ ^ 2) := by
  rw [← finite_parseval V, ← finite_parseval T, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num)
  · exact ((continuous_trigonometricPoly V _).norm.pow _).intervalIntegrable _ _
  · exact (continuous_const.mul ((continuous_trigonometricPoly T g).norm.pow _)).intervalIntegrable _ _
  intro α hα
  rw [additive_fourier_factor S T V f g α hV, norm_mul, mul_pow]
  have hAbs : |‖trigonometricPoly S f α‖| ≤ |C| := by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hC]
    exact hF α hα
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr hAbs) (sq_nonneg _)

theorem finite_bad_count (S : Finset ℤ) (f : ℤ → ℂ) {t : ℝ} (ht : 0 < t) :
    ((S.filter (fun k => t < ‖f k‖)).card : ℝ) * t ^ 2 ≤
      ∑ k ∈ S, ‖f k‖ ^ 2 := by
  calc
    ((S.filter (fun k => t < ‖f k‖)).card : ℝ) * t ^ 2 =
        ∑ _ ∈ S.filter (fun k => t < ‖f k‖), t ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    (∑ _ ∈ S.filter (fun k => t < ‖f k‖), t ^ 2)
        ≤ ∑ k ∈ S.filter (fun k => t < ‖f k‖), ‖f k‖ ^ 2 :=
      Finset.sum_le_sum fun k hk => pow_le_pow_left₀ ht.le (Finset.mem_filter.mp hk).2.le _
    _ ≤ ∑ k ∈ S, ‖f k‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
        sq_nonneg ‖f k‖

theorem window_bad_count (S : Finset ℤ) (f : ℤ → ℂ) {X γ lambdaWin C : ℝ}
    (hX : 0 < X)
    (henergy : (∑ k ∈ S, ‖f k‖ ^ 2) ≤ C * X ^ (2 + ell γ + (lambdaWin - ell γ) / 4)) :
    let d := lambdaWin - ell γ
    ((S.filter fun k => X ^ (1 - d / 8) < ‖f k‖).card : ℝ) ≤
      C * X ^ (lambdaWin - d / 2) := by
  dsimp
  have h := (finite_bad_count S f (Real.rpow_pos_of_pos hX (1 - (lambdaWin - ell γ) / 8))).trans
    henergy
  have hp := Real.rpow_pos_of_pos hX (1 - (lambdaWin - ell γ) / 8)
  apply (le_div_iff₀ (sq_pos_of_pos hp)).2 at h
  rw [pow_two, ← Real.rpow_add hX, mul_div_assoc, ← Real.rpow_sub hX] at h
  have he := markov_exponent γ lambdaWin
  dsimp at he
  rw [two_mul] at he
  rwa [he] at h

/-- A Fourier bound and the second factor's square mass control the bad points in any finite window. -/
theorem sharp_finite_window_bad_count (S T V W : Finset ℤ) (f g : ℤ → ℂ)
    {X γ lambdaWin C K : ℝ} (hX : 0 < X) (hC : 0 ≤ C)
    (hV : ∀ x ∈ S, ∀ y ∈ T, x + y ∈ V)
    (hF : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ‖trigonometricPoly S f α‖ ≤ C * X ^ (b γ + (lambdaWin - ell γ) / 16))
    (hG : (∑ k ∈ T, ‖g k‖ ^ 2) ≤ K * X ^ (1 + (lambdaWin - ell γ) / 8)) :
    let d := lambdaWin - ell γ
    ((W.filter fun k => X ^ (1 - d / 8) < ‖addConvOn S T f g k‖).card : ℝ) ≤
      C ^ 2 * K * X ^ (lambdaWin - d / 2) := by
  apply window_bad_count W _ hX
  let B := C * X ^ (b γ + (lambdaWin - ell γ) / 16)
  have hB : 0 ≤ B := mul_nonneg hC (Real.rpow_nonneg hX.le _)
  have hWV : ∀ x ∈ S, ∀ y ∈ T, x + y ∈ W ∪ V := fun x hx y hy =>
    Finset.mem_union_right _ (hV x hx y hy)
  calc
    (∑ k ∈ W, ‖addConvOn S T f g k‖ ^ 2)
        ≤ ∑ k ∈ W ∪ V, ‖addConvOn S T f g k‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun k _ _ =>
        sq_nonneg ‖addConvOn S T f g k‖
    _ ≤ B ^ 2 * (∑ k ∈ T, ‖g k‖ ^ 2) := convolution_energy S T _ f g B hB hWV hF
    _ ≤ B ^ 2 * (K * X ^ (1 + (lambdaWin - ell γ) / 8)) :=
      mul_le_mul_of_nonneg_left hG (sq_nonneg B)
    _ = C ^ 2 * K * X ^ (2 + ell γ + (lambdaWin - ell γ) / 4) := by
      dsimp [B]
      rw [mul_pow, ← Real.rpow_mul_natCast hX.le]
      push_cast
      calc
        _ = C ^ 2 * K * (X ^ ((b γ + (lambdaWin - ell γ) / 16) * 2) *
            X ^ (1 + (lambdaWin - ell γ) / 8)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hX]
          congr 2
          unfold ell
          ring

/-- The integer points of the closed real interval `[X, 2X]`. -/
def fullBoxIntegers (X : ℝ) : Finset ℤ := Finset.Icc ⌈X⌉ ⌊2 * X⌋

/-- The natural-number points in the two box intervals at `γ = 1`. -/
def endpointOuter (X : ℝ) : Finset ℕ := Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊

def endpointInner : Finset ℕ := Finset.Ioc 1 2

theorem endpoint_inner_eq : endpointInner = {2} := by decide

theorem mem_fullBoxIntegers (X : ℝ) (n : ℤ) :
    n ∈ fullBoxIntegers X ↔ X ≤ n ∧ (n : ℝ) ≤ 2 * X := by
  rw [fullBoxIntegers, Finset.mem_Icc, Int.ceil_le, Int.le_floor]

theorem endpoint_outer_card {X : ℝ} (hX : 0 ≤ X) :
    (endpointOuter X).card = (fullBoxIntegers X).card := by
  have hmaps : (endpointOuter X).map ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩ =
      fullBoxIntegers X := by
    ext z
    simp only [Finset.mem_map, endpointOuter, Finset.mem_Icc,
      Nat.ceil_le, Nat.le_floor_iff (by positivity : 0 ≤ 2 * X), mem_fullBoxIntegers]
    constructor
    · rintro ⟨n, h, rfl⟩
      exact_mod_cast h
    · intro h
      have hn : 0 ≤ z := by exact_mod_cast hX.trans h.1
      refine ⟨z.toNat, ?_, Int.toNat_of_nonneg hn⟩
      have hz : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hn
      simpa only [hz] using h
  rw [← hmaps, Finset.card_map]

/-- The Fourier polynomial of the Möbius-log box with `U = X` and `A = 1`. -/
def endpointBoxFourier (X α : ℝ) : ℂ :=
  let U := endpointOuter X
  let A := endpointInner
  let S := (U.product A).image fun ua => (ua.1 : ℤ) * (ua.2 : ℤ)
  trigonometricPoly S (boxCoeff U A
    (fun a => (ArithmeticFunction.moebius a : ℂ) * (Real.log (a : ℝ) : ℂ))) α

theorem endpoint_box_fourier_zero {X : ℝ} (hX : 0 ≤ X) :
    ‖endpointBoxFourier X 0‖ = Real.log 2 * ((fullBoxIntegers X).card : ℝ) := by
  unfold endpointBoxFourier
  dsimp only
  rw [box_fourier_factor, endpoint_inner_eq, Finset.sum_singleton, ← endpoint_outer_card hX]
  · have hp : Nat.Prime 2 := by decide
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hnorm : ‖(Real.log (2 : ℝ) : ℂ)‖ = Real.log 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
    simp only [ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg, Int.cast_one,
      zero_mul, e, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one, norm_mul, norm_neg, norm_one, one_mul, Complex.norm_natCast]
    change ‖(Real.log (2 : ℝ) : ℂ)‖ * _ = _
    rw [hnorm]
  · intro u hu a ha
    exact Finset.mem_image.mpr ⟨(u, a), Finset.mem_product.mpr ⟨hu, ha⟩, rfl⟩

theorem endpoint_box_fourier_linear_lower {X : ℝ} (hX : 3 ≤ X) :
    (Real.log 2 / 2) * X ≤ ‖endpointBoxFourier X 0‖ := by
  have hfloor := Int.lt_floor_add_one (2 * X)
  have hceil := Int.ceil_lt_add_one X
  have hEndsReal : (⌈X⌉ : ℝ) ≤ (⌊2 * X⌋ : ℝ) + 1 := by linarith
  have hEnds : ⌈X⌉ ≤ ⌊2 * X⌋ + 1 := by exact_mod_cast hEndsReal
  have hcard : ((fullBoxIntegers X).card : ℝ) = (⌊2 * X⌋ : ℝ) + 1 - (⌈X⌉ : ℝ) := by
    exact_mod_cast Int.card_Icc_of_le ⌈X⌉ ⌊2 * X⌋ hEnds
  have hlarge : X / 2 ≤ ((fullBoxIntegers X).card : ℝ) := by linarith
  rw [endpoint_box_fourier_zero (by linarith : 0 ≤ X)]
  calc
    (Real.log 2 / 2) * X = Real.log 2 * (X / 2) := by ring
    _ ≤ Real.log 2 * ((fullBoxIntegers X).card : ℝ) :=
      mul_le_mul_of_nonneg_left hlarge (Real.log_nonneg (by norm_num : 1 ≤ (2 : ℝ)))

end SharpBox

section ShortPrime

open Filter Topology Asymptotics ArithmeticFunction

/-! ## Theorem 2: ternary orthogonality and roughness budgets -/

section TernaryRough

open RoughPrimeParity

/-- The two arithmetic functions to which the signed rough identities apply. -/
def IsParitySign (f : ArithmeticFunction ℤ) : Prop :=
  f = ArithmeticFunction.moebius ∨ f = ArithmeticFunction.liouville

/-- The signed coefficient after the roughness cutoff. -/
noncomputable def roughCoeff (f : ArithmeticFunction ℤ) (y : ℝ) (a : ℕ) : ℂ := by
  classical
  exact if IsRough y a then (f a : ℂ) else 0

/-- At cutoff one the arithmetic weight itself is recovered. -/
theorem roughCoeff_unsifted (f : ArithmeticFunction ℤ) (a : ℕ) :
    roughCoeff f 1 a = (f a : ℂ) := by
  classical
  by_cases ha : a = 0
  · simp [roughCoeff, RoughPrimeParity.isRough_at_one, ha]
  · simp [roughCoeff, RoughPrimeParity.isRough_at_one, ha]

private def primesThrough (P : ℕ) : Finset ℕ :=
  (Finset.Icc 2 P).filter Nat.Prime

/-- Both prime variables are unweighted. The third variable is positive. -/
noncomputable def roughTriple (P N : ℕ) (f : ArithmeticFunction ℤ) (y : ℝ) : ℂ :=
  ∑ pq ∈ (primesThrough P) ×ˢ (primesThrough N),
    if pq.1 + pq.2 < N then roughCoeff f y (N - (pq.1 + pq.2)) else 0

/-- The ordered two-prime count with the first prime at most P. -/
def twoPrimeCount (P N : ℕ) : ℕ :=
  ((primesThrough P).filter fun p => p < N ∧ (N - p).Prime).card

/-- The ordered three-prime count with first prime at most P and third prime above y. -/
noncomputable def thirdPrimeCount (P N : ℕ) (y : ℝ) : ℕ := by
  classical
  exact (((primesThrough P) ×ˢ (primesThrough N)).filter fun pq =>
    pq.1 + pq.2 < N ∧ (N - (pq.1 + pq.2)).Prime ∧ y < (↑(N - (pq.1 + pq.2)) : ℝ)).card

/-- The prime counting polynomial through P. -/
noncomputable def primePoly (P : ℕ) (α : ℝ) : ℂ :=
  ∑ p ∈ primesThrough P, e ((p : ℝ) * α)

/-- The finite rough parity polynomial through N. -/
noncomputable def sharpRoughPoly (N : ℕ) (f : ArithmeticFunction ℤ) (y α : ℝ) : ℂ :=
  ∑ a ∈ Finset.Icc 1 N, roughCoeff f y a * e ((a : ℝ) * α)

private theorem ternary_character_integral (p q a N : ℕ) (c : ℂ) :
    (∫ α in (0 : ℝ)..1,
      e ((p : ℝ) * α) * e ((q : ℝ) * α) * (c * e ((a : ℝ) * α)) *
        e (-(N : ℝ) * α)) =
      if p + q + a = N then c else 0 := by
  calc
    _ = ∫ α in (0 : ℝ)..1, c * e (α * (↑((p : ℤ) + q + a - N) : ℝ)) := by
      apply intervalIntegral.integral_congr
      intro α _
      dsimp only
      rw [show e ((p : ℝ) * α) * e ((q : ℝ) * α) *
          (c * e ((a : ℝ) * α)) * e (-(N : ℝ) * α) =
          c * (e ((p : ℝ) * α) * e ((q : ℝ) * α) * e ((a : ℝ) * α) *
            e (-(N : ℝ) * α)) by ring]
      rw [← e_add, ← e_add, ← e_add]
      congr 2
      push_cast
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, circle_orthogonality]
      have h : (p : ℤ) + q + a - N = 0 ↔ p + q + a = N := by omega
      rw [if_congr h rfl rfl]
      split_ifs <;> simp

private theorem sum_triple_coefficient (p q N : ℕ) (w : ℕ → ℂ) :
    (∑ a ∈ Finset.Icc 1 N, if p + q + a = N then w a else 0) =
      if p + q < N then w (N - (p + q)) else 0 := by
  by_cases hpq : p + q < N
  · rw [ite_eq_left hpq]
    have heq (a : ℕ) : p + q + a = N ↔ a = N - (p + q) := by omega
    simp_rw [heq]
    rw [Finset.sum_ite_eq']
    apply ite_eq_left
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [ite_eq_right hpq]
    apply Finset.sum_eq_zero
    intro a ha
    have ha' := (Finset.mem_Icc.mp ha).1
    exact ite_eq_right (by omega)

/-- The finite circle integral extracts exactly the ordered rough ternary coefficient. -/
theorem ternary_rough_orthogonality (P N : ℕ) (f : ArithmeticFunction ℤ) (y : ℝ) :
    (∫ α in (0 : ℝ)..1,
      primePoly P α * primePoly N α * sharpRoughPoly N f y α *
        e (-(N : ℝ) * α)) = roughTriple P N f y := by
  classical
  unfold primePoly sharpRoughPoly roughTriple
  simp only [Finset.sum_mul, Finset.mul_sum]
  have hint (p q a : ℕ) :
      IntervalIntegrable (fun α : ℝ =>
        e ((p : ℝ) * α) * e ((q : ℝ) * α) * (roughCoeff f y a * e ((a : ℝ) * α)) *
          e (-(N : ℝ) * α)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold e
    fun_prop
  rw [Finset.sum_product]
  trans ∑ a ∈ Finset.Icc 1 N, ∑ q ∈ primesThrough N, ∑ p ∈ primesThrough P,
      if p + q + a = N then roughCoeff f y a else 0
  · rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro a _
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro q _
        rw [intervalIntegral.integral_finsetSum]
        · simp_rw [ternary_character_integral]
        · exact fun p _ => hint p q a
      · intro q _
        apply Continuous.intervalIntegrable
        unfold e
        fun_prop
    · intro a _
      apply Continuous.intervalIntegrable
      unfold e
      fun_prop
  · calc
      _ = ∑ q ∈ primesThrough N, ∑ a ∈ Finset.Icc 1 N, ∑ p ∈ primesThrough P,
          if p + q + a = N then roughCoeff f y a else 0 := Finset.sum_comm
      _ = ∑ q ∈ primesThrough N, ∑ p ∈ primesThrough P, ∑ a ∈ Finset.Icc 1 N,
          if p + q + a = N then roughCoeff f y a else 0 :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ p ∈ primesThrough P, ∑ q ∈ primesThrough N, ∑ a ∈ Finset.Icc 1 N,
          if p + q + a = N then roughCoeff f y a else 0 := Finset.sum_comm
      _ = _ := by simp_rw [sum_triple_coefficient]

/-- Above the half-power cutoff, every surviving positive integer other than one is prime. -/
theorem half_power_rough_iff {N a : ℕ} {δ : ℝ} (hN : 3 ≤ N) (ha : 1 ≤ a)
    (haN : a ≤ N) (hδ : 1 / 2 ≤ δ) :
    IsRough ((N : ℝ) ^ δ) a ↔
      a = 1 ∨ a.Prime ∧ (N : ℝ) ^ δ < (a : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hcut : Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ δ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hδ
  constructor
  · intro hr
    by_cases h1 : a = 1
    · exact Or.inl h1
    right
    have hp : a.Prime := by
      by_contra hcomposite
      obtain ⟨u, v, hu, hv, huv⟩ :=
        (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ a)).mp hcomposite
      have hu1 : u ≠ 1 := by intro he; simp [he] at huv; omega
      have hv1 : v ≠ 1 := by intro he; simp [he] at huv; omega
      obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd hu1
      obtain ⟨q, hq, hqv⟩ := Nat.exists_prime_and_dvd hv1
      have hu0 : 0 < u := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at huv; omega
      have hv0 : 0 < v := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at huv; omega
      have hpa : p ∣ a := huv ▸ (dvd_mul_of_dvd_left hpu v)
      have hqa : q ∣ a := huv ▸ (dvd_mul_of_dvd_right hqv u)
      have hur : Real.sqrt (N : ℝ) < (u : ℝ) :=
        hcut.trans_lt ((lt_of_not_ge (fun h => hr.2 p hp h hpa)).trans_le
          (by exact_mod_cast Nat.le_of_dvd hu0 hpu))
      have hvr : Real.sqrt (N : ℝ) < (v : ℝ) :=
        hcut.trans_lt ((lt_of_not_ge (fun h => hr.2 q hq h hqa)).trans_le
          (by exact_mod_cast Nat.le_of_dvd hv0 hqv))
      have hc := mul_lt_mul hur hvr.le (by positivity : (0 : ℝ) < Real.sqrt (N : ℝ))
        (by positivity : (0 : ℝ) ≤ u)
      rw [← pow_two, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ N)] at hc
      have huvN : (u : ℝ) * (v : ℝ) ≤ N := by
        exact_mod_cast (huv ▸ haN : u * v ≤ N)
      exact (not_lt_of_ge huvN hc).elim
    exact ⟨hp, lt_of_not_ge (fun h => hr.2 a hp h (dvd_refl a))⟩
  · rintro (rfl | ⟨haP, hya⟩)
    · exact RoughPrimeParity.isRough_one _
    · refine ⟨haP.ne_zero, fun p hp hpy hpa => ?_⟩
      have hpa' := (Nat.prime_dvd_prime_iff_eq hp haP).mp hpa
      exact (not_lt_of_ge hpy) (hpa' ▸ hya)

private theorem parity_sign_one {f : ArithmeticFunction ℤ} (hf : IsParitySign f) :
    f 1 = 1 := by
  rcases hf with rfl | rfl
  · exact ArithmeticFunction.isMultiplicative_moebius.map_one
  · exact ArithmeticFunction.liouville_apply_one

private theorem parity_sign_prime {f : ArithmeticFunction ℤ} (hf : IsParitySign f)
    {p : ℕ} (hp : p.Prime) : f p = -1 := by
  rcases hf with rfl | rfl
  · exact ArithmeticFunction.moebius_apply_prime hp
  · rw [ArithmeticFunction.liouville_apply hp.ne_zero]
    simp [ArithmeticFunction.cardFactors, Nat.primeFactorsList_prime hp]

private theorem roughCoeff_half_power {N a : ℕ} {δ : ℝ} {f : ArithmeticFunction ℤ}
    (hN : 3 ≤ N) (ha : 1 ≤ a) (haN : a ≤ N) (hδ : 1 / 2 ≤ δ) (hf : IsParitySign f) :
    roughCoeff f ((N : ℝ) ^ δ) a = (if a = 1 then 1 else 0) -
      (if a.Prime ∧ (N : ℝ) ^ δ < (a : ℝ) then 1 else 0) := by
  classical
  by_cases h1 : a = 1
  · subst a
    simp [roughCoeff, RoughPrimeParity.isRough_one, parity_sign_one hf, Nat.not_prime_one]
  · by_cases hp : a.Prime ∧ (N : ℝ) ^ δ < (a : ℝ)
    · simp [roughCoeff, h1, hp, (half_power_rough_iff hN ha haN hδ).mpr (Or.inr hp),
        parity_sign_prime hf hp.1]
    · have hn : ¬IsRough ((N : ℝ) ^ δ) a := by
        rw [half_power_rough_iff hN ha haN hδ]
        exact not_or_intro h1 hp
      simp [roughCoeff, h1, hp, hn]

private theorem card_pairs_remainder_one (P N : ℕ) (hN : 3 ≤ N) :
    (((primesThrough P) ×ˢ (primesThrough N)).filter fun pq =>
      pq.1 + pq.2 < N ∧ N - (pq.1 + pq.2) = 1).card = twoPrimeCount P (N - 1) := by
  unfold twoPrimeCount
  apply Finset.card_bij (fun pq _ => pq.1)
  · rintro ⟨p, q⟩ h
    simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
    have hq : q = N - 1 - p := by omega
    exact ⟨h.1.1, by have := (Finset.mem_filter.mp h.1.2).2.two_le; omega,
      hq ▸ (Finset.mem_filter.mp h.1.2).2⟩
  · rintro ⟨p, q⟩ h ⟨p', q'⟩ h' heq
    simp only [Finset.mem_filter] at h h'
    change p = p' at heq
    have hq : q = q' := by omega
    simp [heq, hq]
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    refine ⟨(p, N - 1 - p), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hp'.1, ?_⟩, by omega, by omega⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp'.2.2.two_le, by omega⟩, hp'.2.2⟩

/-- The exact signed ternary count at and above the half-power roughness threshold. -/
theorem half_power_exact (P N : ℕ) (δ : ℝ) (f : ArithmeticFunction ℤ)
    (hN : 3 ≤ N) (hδ : 1 / 2 ≤ δ) (hf : IsParitySign f) :
    roughTriple P N f ((N : ℝ) ^ δ) =
      (twoPrimeCount P (N - 1) : ℂ) - (thirdPrimeCount P N ((N : ℝ) ^ δ) : ℂ) := by
  classical
  let S := (primesThrough P) ×ˢ (primesThrough N)
  calc
    _ = ∑ pq ∈ S, ((if pq.1 + pq.2 < N ∧ N - (pq.1 + pq.2) = 1 then (1 : ℂ) else 0) -
        (if pq.1 + pq.2 < N ∧ (N - (pq.1 + pq.2)).Prime ∧
          (N : ℝ) ^ δ < (↑(N - (pq.1 + pq.2)) : ℝ) then 1 else 0)) := by
      unfold roughTriple
      apply Finset.sum_congr rfl
      intro pq _
      by_cases hpq : pq.1 + pq.2 < N
      · rw [ite_eq_left hpq, roughCoeff_half_power hN (by omega) (by omega) hδ hf]
        simp only [hpq, true_and]
      · simp [hpq]
    _ = _ := by
      rw [Finset.sum_sub_distrib]
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [card_pairs_remainder_one P N hN]
      rfl

end TernaryRough

section BonferroniBudget

/-- The largest even truncation order at most s/4. -/
noncomputable def blockOrder (s : ℝ) : ℕ := 2 * ⌊s / 8⌋₊

/-- The upper endpoint of block j in the dyadic split of log y. -/
noncomputable def blockCeiling (y : ℝ) (j : ℕ) : ℝ := y ^ ((1 / 2 : ℝ) ^ j)

/-- The even order and its two-sided rounding bounds. -/
theorem block_order (s : ℝ) (hs : 8 ≤ s) :
    Even (blockOrder s) ∧ s / 4 - 2 < (blockOrder s : ℝ) ∧ (blockOrder s : ℝ) ≤ s / 4 := by
  have hfloor := Nat.floor_le (by linarith : 0 ≤ s / 8)
  have hnext := Nat.lt_floor_add_one (s / 8)
  refine ⟨⟨⌊s / 8⌋₊, two_mul _⟩, ?_, ?_⟩ <;>
    simp only [blockOrder, Nat.cast_mul, Nat.cast_ofNat] <;> linarith

/-- The extra factor in each error block still fits within the logarithmic sieve level. -/
theorem block_error_order (s : ℝ) (hs : 8 ≤ s) :
    2 * ((blockOrder s : ℝ) + 1) ≤ s := by
  linarith [(block_order s hs).2.2]

/-- Every finite initial sum of the dyadic log widths is strictly below two. -/
theorem dyadic_log_width_sum (J : ℕ) :
    (∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j) < 2 := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ', ← Finset.mul_sum, pow_zero]
    linarith

/-- The total log support, including the extra Bonferroni factor, is at most log(N^(1/4)). -/
theorem block_bonferroni_log_budget (N J : ℕ) (y : ℝ) (hy : 1 < y)
    (hs : 8 ≤ Real.log ((N : ℝ) ^ (1 / 4 : ℝ)) / Real.log y) :
    let s := Real.log ((N : ℝ) ^ (1 / 4 : ℝ)) / Real.log y
    (∑ j ∈ Finset.range J, ((blockOrder s : ℝ) + 1) * Real.log (blockCeiling y j)) ≤
      Real.log ((N : ℝ) ^ (1 / 4 : ℝ)) := by
  let s := Real.log ((N : ℝ) ^ (1 / 4 : ℝ)) / Real.log y
  have hlog := Real.log_pos hy
  have hslog : s * Real.log y = Real.log ((N : ℝ) ^ (1 / 4 : ℝ)) :=
    div_mul_cancel₀ _ hlog.ne'
  change (∑ j ∈ Finset.range J,
    ((blockOrder s : ℝ) + 1) * Real.log (blockCeiling y j)) ≤ _
  calc
    _ = ((blockOrder s : ℝ) + 1) * Real.log y *
        (∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [blockCeiling, Real.log_rpow (by linarith : 0 < y)]
      ring
    _ ≤ ((blockOrder s : ℝ) + 1) * Real.log y * 2 :=
      mul_le_mul_of_nonneg_left (dyadic_log_width_sum J).le (by positivity)
    _ ≤ s * Real.log y := by
      rw [show ((blockOrder s : ℝ) + 1) * Real.log y * 2 =
        (2 * ((blockOrder s : ℝ) + 1)) * Real.log y by ring]
      exact mul_le_mul_of_nonneg_right (block_error_order s hs) hlog.le
    _ = _ := hslog

end BonferroniBudget

section DickmanBudget

private theorem divide_by_transition_coefficient {L d M₀ K : ℝ} (hL : 0 < L)
    (hd : L ^ (-2 * M₀) ≤ d) :
    L ^ (2 - K) / d ≤ L ^ (2 * M₀ + 2 - K) := by
  have hpower : 0 < L ^ (-2 * M₀) := Real.rpow_pos_of_pos hL _
  calc
    _ ≤ L ^ (2 - K) / L ^ (-2 * M₀) :=
      div_le_div_of_nonneg_left (by positivity) hpower hd
    _ = _ := by
      rw [← Real.rpow_sub hL]
      congr 1
      ring

/-- Divide the two absolute error budgets by the transition coefficient. -/
theorem dickman_transition_relative_budget {L d M₀ M J₀ : ℝ} (hL : 0 < L)
    (hd : L ^ (-2 * M₀) ≤ d) :
    L ^ (2 - M) / d ≤ L ^ (2 * M₀ + 2 - M) ∧
      L ^ (2 - J₀) / d ≤ L ^ (2 * M₀ + 2 - J₀) :=
  ⟨divide_by_transition_coefficient hL hd, divide_by_transition_coefficient hL hd⟩

/-- Both transition-band exponent budgets vanish as the logarithmic scale grows. -/
theorem dickman_transition_power_limits {M₀ M J₀ : ℝ}
    (hM : 2 * M₀ + 4 < M) (hJ₀ : 2 * M₀ + 4 < J₀) :
    Tendsto (fun L : ℝ => L ^ (2 * M₀ + 2 - M)) atTop (𝓝 0) ∧
      Tendsto (fun L : ℝ => L ^ (2 * M₀ + 2 - J₀)) atTop (𝓝 0) := by
  constructor
  · rw [show 2 * M₀ + 2 - M = -(M - 2 * M₀ - 2) by ring]
    exact tendsto_rpow_neg_atTop (by linarith)
  · rw [show 2 * M₀ + 2 - J₀ = -(J₀ - 2 * M₀ - 2) by ring]
    exact tendsto_rpow_neg_atTop (by linarith)

/-- Both actual error ratios vanish for a transition coefficient above the stated lower bound. -/
theorem dickman_transition_relative_limits {d : ℝ → ℝ} {M₀ M J₀ : ℝ}
    (hd : ∀ᶠ L : ℝ in atTop, L ^ (-2 * M₀) ≤ d L)
    (hM : 2 * M₀ + 4 < M) (hJ₀ : 2 * M₀ + 4 < J₀) :
    Tendsto (fun L : ℝ => L ^ (2 - M) / d L) atTop (𝓝 0) ∧
      Tendsto (fun L : ℝ => L ^ (2 - J₀) / d L) atTop (𝓝 0) := by
  have hnonneg (K : ℝ) : ∀ᶠ L : ℝ in atTop, 0 ≤ L ^ (2 - K) / d L := by
    filter_upwards [hd, eventually_gt_atTop (0 : ℝ)] with L hL₁ hL₂
    exact div_nonneg (Real.rpow_nonneg hL₂.le _) ((Real.rpow_nonneg hL₂.le _).trans hL₁)
  have hbound (K : ℝ) : ∀ᶠ L : ℝ in atTop,
        L ^ (2 - K) / d L ≤ L ^ (2 * M₀ + 2 - K) := by
    filter_upwards [hd, eventually_gt_atTop (0 : ℝ)] with L hL₁ hL₂
    exact divide_by_transition_coefficient hL₂ hL₁
  obtain ⟨hM', hJ₀'⟩ := dickman_transition_power_limits hM hJ₀
  exact ⟨squeeze_zero' (hnonneg M) (hbound M) hM',
    squeeze_zero' (hnonneg J₀) (hbound J₀) hJ₀'⟩

end DickmanBudget

section UnsiftedBudget

/-- The unsifted arc denominator scale for a real exponent β. -/
noncomputable def unsiftedQ (P β : ℝ) : ℝ := P ^ β

/-- The inverse arc width at the chosen denominator scale. -/
noncomputable def unsiftedH (P β : ℝ) : ℝ := P / (4 * unsiftedQ P β)

/-- The height and the rounded Dirichlet cutoff used for either choice of β. -/
theorem unsifted_height_budget {P : ℝ} (hP : 0 < P) (β : ℝ) :
    unsiftedH P β = P ^ (1 - β) / 4 ∧
      (1 ≤ unsiftedH P β →
        (⌈2 * unsiftedH P β⌉₊ : ℝ) ≤ P / unsiftedQ P β) := by
  constructor
  · rw [unsiftedH, unsiftedQ, Real.rpow_sub hP, Real.rpow_one]
    simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  · intro hH
    have hceil := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * unsiftedH P β)
    have heq : 4 * unsiftedH P β = P / unsiftedQ P β := by
      unfold unsiftedH unsiftedQ
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    linarith

/-- The major arc energy parameter and the minor arc saving in terms of β. -/
theorem unsifted_arc_exponents {P : ℝ} (hP : 0 < P) (β : ℝ) :
    (unsiftedQ P β) ^ (6 : ℕ) / unsiftedH P β = 4 * P ^ (7 * β - 1) ∧
      (unsiftedQ P β) ^ (-(1 / 2) : ℝ) = P ^ (-β / 2) := by
  unfold unsiftedH unsiftedQ
  constructor
  · rw [div_div_eq_mul_div, ← Real.rpow_natCast, ← Real.rpow_mul hP.le,
      Real.rpow_sub hP, Real.rpow_one,
      show 7 * β = β * (6 : ℝ) + β by ring, Real.rpow_add hP]
    ring_nf
  · rw [← Real.rpow_mul hP.le, show β * -(1 / 2) = -β / 2 by ring]

/-- The precise arc exponents for both denominator cutoffs in §4.5. -/
theorem unsifted_arc_exponents_explicit {P : ℝ} (hP : 0 < P) :
    (unsiftedQ P (1 / 16)) ^ (6 : ℕ) / unsiftedH P (1 / 16) =
      4 * P ^ (-(9 / 16) : ℝ) ∧
    (unsiftedQ P (1 / 16)) ^ (-(1 / 2) : ℝ) = P ^ (-(1 / 32) : ℝ) ∧
    (unsiftedQ P (1 / 12)) ^ (6 : ℕ) / unsiftedH P (1 / 12) =
      4 * P ^ (-(5 / 12) : ℝ) ∧
    (unsiftedQ P (1 / 12)) ^ (-(1 / 2) : ℝ) = P ^ (-(1 / 24) : ℝ) := by
  obtain ⟨hM₁, hm₁⟩ := unsifted_arc_exponents hP (1 / 16)
  obtain ⟨hM₂, hm₂⟩ := unsifted_arc_exponents hP (1 / 12)
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hM₁ using 3; norm_num
  · convert hm₁ using 2; norm_num
  · convert hM₂ using 3; norm_num
  · convert hm₂ using 2; norm_num

/-- The lower cutoff still dominates all non-leading Vaughan exponents used in (4.5). -/
theorem unsifted_vaughan_budget {P β : ℝ} (hP : 1 ≤ P)
    (hβ : β = 1 / 16 ∨ β = 1 / 12) :
    P ^ (2 / 5 : ℝ) ≤ P ^ (1 - β / 2) ∧
      P ^ (1 / 5 : ℝ) ≤ P ^ (1 - β / 2) ∧
      P ^ (1 - β) ≤ P ^ (1 - β / 2) ∧
      P ^ (-(1 / 10) : ℝ) ≤ P ^ (-β / 2) := by
  rcases hβ with rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Real.rpow_le_rpow_of_exponent_le hP <;> norm_num

/-- The full Type I and Type II power budgets on the minor-arc denominator range. -/
theorem unsifted_minor_arc_terms {P β q : ℝ} (hP : 1 ≤ P)
    (hβ : β = 1 / 16 ∨ β = 1 / 12)
    (hqlo : unsiftedQ P β ≤ q) (hqhi : q ≤ P / unsiftedQ P β) :
    P / q + P ^ (2 / 5 : ℝ) + q + P ^ (1 / 5 : ℝ) ≤ 4 * P ^ (1 - β / 2) ∧
      q ^ (-(1 / 2) : ℝ) + (q / P) ^ (1 / 2 : ℝ) + P ^ (-(1 / 10) : ℝ) ≤
        3 * P ^ (-β / 2) := by
  have hP0 : 0 < P := by linarith
  have hQ : 0 < unsiftedQ P β := Real.rpow_pos_of_pos hP0 _
  have hQeq : P / unsiftedQ P β = P ^ (1 - β) := by
    rw [unsiftedQ, Real.rpow_sub hP0, Real.rpow_one]
  obtain ⟨hI₁, hI₂, hI₃, hII₃⟩ := unsifted_vaughan_budget hP hβ
  have hPq := div_le_div_of_nonneg_left hP0.le hQ hqlo
  rw [hQeq] at hPq hqhi
  have hII₁ := Real.rpow_le_rpow_of_nonpos hQ hqlo (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  rw [(unsifted_arc_exponents hP0 β).2] at hII₁
  have hqP : q / P ≤ P ^ (-β) := by
    calc
      _ ≤ P ^ (1 - β) / P := div_le_div_of_nonneg_right hqhi hP0.le
      _ = _ := by nth_rw 2 [← Real.rpow_one P]
                  rw [← Real.rpow_sub hP0, show 1 - β - 1 = -β by ring]
  have hII₂ := Real.rpow_le_rpow (div_nonneg (hQ.le.trans hqlo) hP0.le) hqP
    (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [← Real.rpow_mul hP0.le, show -β * (1 / 2) = -β / 2 by ring] at hII₂
  constructor <;> linarith

private theorem unsifted_major_relative_budget {N θ : ℝ} (hN : 0 < N) (β : ℝ) :
    N ^ (θ / 32) * Real.sqrt ((unsiftedQ (N ^ θ) β) ^ (6 : ℕ) / unsiftedH (N ^ θ) β) =
      2 * N ^ (θ * (1 / 32 + (7 * β - 1) / 2)) := by
  rw [(unsifted_arc_exponents (Real.rpow_pos_of_pos hN θ) β).1,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (Real.rpow_nonneg hN.le θ),
    ← Real.rpow_mul hN.le]
  rw [show N ^ (θ / 32) * (2 * N ^ (θ * ((7 * β - 1) * (1 / 2)))) =
    2 * (N ^ (θ / 32) * N ^ (θ * ((7 * β - 1) * (1 / 2)))) by ring, ← Real.rpow_add hN]
  congr 2
  ring

/-- The major arc square root after ε = θ/16 has the stated explicit saving for either cutoff. -/
theorem unsifted_major_relative_explicit {N θ : ℝ} (hN : 0 < N) :
    N ^ (θ / 32) *
        Real.sqrt ((unsiftedQ (N ^ θ) (1 / 16)) ^ (6 : ℕ) / unsiftedH (N ^ θ) (1 / 16)) =
      2 * N ^ (-(θ / 4)) ∧
    N ^ (θ / 32) *
        Real.sqrt ((unsiftedQ (N ^ θ) (1 / 12)) ^ (6 : ℕ) / unsiftedH (N ^ θ) (1 / 12)) =
      2 * N ^ (-(θ * (17 / 96))) := by
  constructor
  · rw [unsifted_major_relative_budget hN]
    congr 2
    ring
  · rw [unsifted_major_relative_budget hN]
    congr 2
    ring

/-- A strict power margin absorbs every fixed real power of log N. -/
theorem unsifted_absorb_log_power {θ a b : ℝ} (hθ : 0 < θ) (hab : b < a) (A : ℝ) :
    (fun N : ℝ => N ^ (-(θ * a)) * Real.log N ^ A) =o[atTop]
      (fun N : ℝ => N ^ (-(θ * b))) := by
  have hgap : 0 < θ * (a - b) := mul_pos hθ (sub_pos.mpr hab)
  have h := (isLittleO_log_rpow_rpow_atTop A hgap).mul_isBigO
    (isBigO_refl (fun N : ℝ => N ^ (-(θ * a))) atTop)
  refine h.congr' (Eventually.of_forall (fun N => mul_comm _ _)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  rw [← Real.rpow_add hN, show θ * (a - b) + -(θ * a) = -(θ * b) by ring]

/-- The improved minor and major arc contributions both save the pure power N^(-θ/32). -/
theorem unsifted_pure_power_budget {θ : ℝ} (hθ : 0 < θ) (A B : ℝ) :
    1 / 32 < (1 / 24 : ℝ) ∧ 1 / 32 < (17 / 96 : ℝ) ∧
    (fun N : ℝ => N ^ (-(θ / 24)) * Real.log N ^ A +
      N ^ (-(θ * (17 / 96))) * Real.log N ^ B) =o[atTop]
      (fun N : ℝ => N ^ (-(θ / 32))) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hminor := unsifted_absorb_log_power hθ (by norm_num : (1 / 32 : ℝ) < 1 / 24) A
  have hmajor := unsifted_absorb_log_power hθ (by norm_num : (1 / 32 : ℝ) < 17 / 96) B
  simpa only [div_eq_mul_inv, one_mul] using hminor.add hmajor

/-- The initial cutoff gives the exponent θ/32 with the sixth power of log N. -/
theorem unsifted_initial_arc_error_total {θ : ℝ} (hθ : 0 < θ) :
    (fun N : ℝ =>
      (unsiftedQ (N ^ θ) (1 / 16)) ^ (-(1 / 2) : ℝ) * Real.log N ^ (6 : ℝ) +
      (N ^ (θ / 32) *
        Real.sqrt ((unsiftedQ (N ^ θ) (1 / 16)) ^ (6 : ℕ) / unsiftedH (N ^ θ) (1 / 16))) *
        Real.log N ^ (1 / 2 : ℝ)) =O[atTop]
        (fun N : ℝ => N ^ (-(θ / 32)) * Real.log N ^ (6 : ℝ)) := by
  let target : ℝ → ℝ := fun N => N ^ (-(θ / 32)) * Real.log N ^ (6 : ℝ)
  have hmajor := (unsifted_absorb_log_power hθ
    (by norm_num : (1 / 32 : ℝ) < 1 / 4) (1 / 2 - 6)).mul_isBigO
    (isBigO_refl (fun N : ℝ => Real.log N ^ (6 : ℝ)) atTop)
  have hmajor' : (fun N : ℝ => N ^ (-(θ / 4)) * Real.log N ^ (1 / 2 : ℝ)) =O[atTop] target := by
    refine hmajor.isBigO.congr' ?_ (Eventually.of_forall (fun _ => ?_))
    · filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with N hL
      rw [mul_assoc, ← Real.rpow_add hL, sub_add_cancel, show θ * (1 / 4) = θ / 4 by ring]
    · dsimp [target]
      rw [show θ * (1 / 32) = θ / 32 by ring]
  refine ((isBigO_refl target atTop).add (hmajor'.const_mul_left 2)).congr' ?_
    EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  rw [(unsifted_arc_exponents_explicit (Real.rpow_pos_of_pos hN θ)).2.1,
    ← Real.rpow_mul hN.le, (unsifted_major_relative_explicit hN).1]
  dsimp [target]
  rw [show θ * -(1 / 32) = -(θ / 32) by ring]
  ring

/-- The normalized arc budget at the improved cutoff, with the logarithms from §4.5. -/
theorem unsifted_arc_error_total {θ : ℝ} (hθ : 0 < θ) :
    (fun N : ℝ =>
      (unsiftedQ (N ^ θ) (1 / 12)) ^ (-(1 / 2) : ℝ) * Real.log N ^ (6 : ℝ) +
      (N ^ (θ / 32) *
        Real.sqrt ((unsiftedQ (N ^ θ) (1 / 12)) ^ (6 : ℕ) / unsiftedH (N ^ θ) (1 / 12))) *
        Real.log N ^ (1 / 2 : ℝ)) =O[atTop] (fun N : ℝ => N ^ (-(θ / 32))) := by
  have hminor := unsifted_absorb_log_power hθ (by norm_num : (1 / 32 : ℝ) < 1 / 24) 6
  have hmajor := unsifted_absorb_log_power hθ (by norm_num : (1 / 32 : ℝ) < 17 / 96) (1 / 2)
  have h := hminor.isBigO.add (hmajor.isBigO.const_mul_left 2)
  have hpower : (fun N : ℝ => N ^ (-(θ * (1 / 32)))) =ᶠ[atTop]
      (fun N : ℝ => N ^ (-(θ / 32))) := by
    exact Eventually.of_forall (fun _ => by rw [show θ * (1 / 32) = θ / 32 by ring])
  apply h.congr' _ hpower
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  rw [(unsifted_arc_exponents_explicit (Real.rpow_pos_of_pos hN θ)).2.2.2,
    ← Real.rpow_mul hN.le, (unsifted_major_relative_explicit hN).2,
    show θ * -(1 / 24) = -(θ * (1 / 24)) by ring]
  ring

end UnsiftedBudget

end ShortPrime

section WindowAssembly

open Filter

/-! ## Theorem 3: real windows, Farey cells, and common exceptional sets -/

section ShortWindow

/-- The bounds for either half-width of a Farey cell, given its adjacent denominator. -/
theorem farey_half_width {q s Q : ℕ} (hq : 0 < q)
    (hlo : Q < q + s) (hhi : q + s ≤ 2 * Q) :
    1 / (2 * (q : ℝ) * (Q : ℝ)) ≤ 1 / ((q : ℝ) * ((q : ℝ) + (s : ℝ))) ∧
    1 / ((q : ℝ) * ((q : ℝ) + (s : ℝ))) < 1 / ((q : ℝ) * (Q : ℝ)) := by
  have hQ : 0 < Q := by omega
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hQ' : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hlo' : (Q : ℝ) < (q : ℝ) + (s : ℝ) := by exact_mod_cast hlo
  have hhi' : (q : ℝ) + (s : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hhi
  constructor
  · apply one_div_le_one_div_of_le
    · positivity
    · simpa only [mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_left hhi' hq'.le
  · exact one_div_lt_one_div_of_lt (mul_pos hq' hQ') (mul_lt_mul_of_pos_left hlo' hq')

/-- The signed distance from a reduced fraction to the mediant with its right neighbor. -/
theorem farey_mediant_distance {a b q s : ℤ} (hq : 0 < q) (hs : 0 < s)
    (hdet : b * q - a * s = 1) :
    ((a : ℝ) + (b : ℝ)) / ((q : ℝ) + (s : ℝ)) - (a : ℝ) / (q : ℝ) =
      1 / ((q : ℝ) * ((q : ℝ) + (s : ℝ))) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hdet' : (b : ℝ) * (q : ℝ) - (a : ℝ) * (s : ℝ) = 1 := by exact_mod_cast hdet
  field_simp [hq'.ne', (add_pos hq' hs').ne']
  linear_combination hdet'

def fareyOrder (H : ℕ) : ℕ := max 4 (Nat.sqrt H)

/-- The actual Farey order of §5.2 is comparable to the square root of the window length. -/
theorem farey_order_scale {H : ℕ} (hH : 16 ≤ H) :
    Real.sqrt (H : ℝ) / 2 ≤ (fareyOrder H : ℝ) ∧
      (fareyOrder H : ℝ) ≤ Real.sqrt (H : ℝ) := by
  have hfour : 4 ≤ Nat.sqrt H := Nat.le_sqrt'.2 (by simpa using hH)
  rw [fareyOrder, max_eq_right hfour]
  have hl : ((Nat.sqrt H : ℕ) : ℝ) ^ 2 ≤ (H : ℝ) := by exact_mod_cast Nat.sqrt_le' H
  have hu : (H : ℝ) < (((Nat.sqrt H : ℕ) : ℝ) + 1) ^ 2 := by
    exact_mod_cast Nat.lt_succ_sqrt' H
  have hs := (Real.sqrt_lt_sqrt_iff (Nat.cast_nonneg H)).2 hu
  rw [Real.sqrt_sq (by positivity)] at hs
  constructor
  · have hfour' : (4 : ℝ) ≤ (Nat.sqrt H : ℝ) := by exact_mod_cast hfour
    linarith
  · exact Real.le_sqrt_of_sq_le hl

/-- The integer points of the closed real window. -/
noncomputable def realClosedWindow (X H : ℝ) : Finset ℤ :=
  Finset.Icc ⌈X⌉ ⌊X + H⌋

theorem mem_realClosedWindow {X H : ℝ} {n : ℤ} :
    n ∈ realClosedWindow X H ↔ X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + H := by
  simp [realClosedWindow, Int.ceil_le, Int.le_floor]

/-- Rounding both ends changes the number of integer points by at most one. -/
theorem real_window_rounding (X H : ℝ) (hH : 0 ≤ H) :
    |((realClosedWindow X H).card : ℝ) - H| ≤ 1 := by
  have hx : X ≤ X + H := by linarith
  have hbounds : ⌈X⌉ ≤ ⌊X + H⌋ + 1 :=
    (Int.ceil_le_floor_add_one X).trans (add_le_add_left (Int.floor_mono hx) 1)
  have hcard : ((realClosedWindow X H).card : ℤ) = ⌊X + H⌋ + 1 - ⌈X⌉ := by
    exact Int.card_Icc_of_le ⌈X⌉ ⌊X + H⌋ hbounds
  have hcard' : ((realClosedWindow X H).card : ℝ) =
      ((⌊X + H⌋ : ℤ) : ℝ) + 1 - ((⌈X⌉ : ℤ) : ℝ) := by exact_mod_cast hcard
  rw [hcard', abs_le]
  constructor
  · linarith [Int.lt_floor_add_one (X + H), Int.ceil_lt_add_one X]
  · linarith [Int.floor_le (X + H), Int.le_ceil X]

theorem real_window_card_error (X H : ℝ) (hH : 0 ≤ H) :
    |((realClosedWindow X H).card : ℝ) - H| ≤ 2 :=
  (real_window_rounding X H hH).trans (by norm_num)

theorem real_window_normalized_count {ι : Type*} {l : Filter ι} (X H : ι → ℝ)
    (hH : Tendsto H l atTop) :
    Tendsto (fun j => ((realClosedWindow (X j) (H j)).card : ℝ) / H j) l (𝓝 1) := by
  have hinv : Tendsto (fun j => (H j)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hH
  have hlo := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hhi := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  simp only [sub_zero] at hlo
  simp only [add_zero] at hhi
  have hpos := hH.eventually (eventually_gt_atTop (0 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hpos] with j hj
    have h := (abs_le.mp (real_window_rounding (X j) (H j) hj.le)).1
    apply (le_div_iff₀ hj).2
    rw [sub_mul, one_mul, inv_mul_cancel₀ hj.ne']
    linarith
  · filter_upwards [hpos] with j hj
    have h := (abs_le.mp (real_window_rounding (X j) (H j) hj.le)).2
    apply (div_le_iff₀ hj).2
    rw [add_mul, one_mul, inv_mul_cancel₀ hj.ne']
    linarith

/-- The square of the rate in §5.5 is the inverse window-to-logarithm ratio. -/
theorem short_window_rate_sq {L H : ℝ} (hH : 0 ≤ H) :
    (L ^ 3 / Real.sqrt H) ^ 2 = (H / L ^ 6)⁻¹ := by
  rw [div_pow, Real.sq_sqrt hH, inv_div]
  congr 1
  ring

theorem short_window_rate_iff {ι : Type*} {l : Filter ι} {L H : ι → ℝ}
    (hL : ∀ᶠ j in l, 0 < L j) (hH : ∀ᶠ j in l, 0 < H j) :
    Tendsto (fun j => L j ^ 3 / Real.sqrt (H j)) l (𝓝 0) ↔
    Tendsto (fun j => H j / L j ^ 6) l atTop := by
  have hsquare : (fun j => (L j ^ 3 / Real.sqrt (H j)) ^ 2) =ᶠ[l]
      (fun j => (H j / L j ^ 6)⁻¹) := by
    filter_upwards [hH] with j hHj using short_window_rate_sq hHj.le
  have hpos : ∀ᶠ j in l, 0 < H j / L j ^ 6 := by
    filter_upwards [hL, hH] with j hLj hHj
    positivity
  constructor
  · intro h
    have hzero : Tendsto (fun j => (H j / L j ^ 6)⁻¹) l (𝓝 0) :=
      ((by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using h.pow 2 :
        Tendsto (fun j => (L j ^ 3 / Real.sqrt (H j)) ^ 2) l (𝓝 0))).congr' hsquare
    have hzeroGT : Tendsto (fun j => (H j / L j ^ 6)⁻¹) l (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hzero, by
        filter_upwards [hpos] with j hj
        exact inv_pos.mpr hj⟩
    have hinv := tendsto_inv_nhdsGT_zero.comp hzeroGT
    change Tendsto (fun j => ((H j / L j ^ 6)⁻¹)⁻¹) l atTop at hinv
    simpa only [inv_inv] using hinv
  · intro h
    have hs : Tendsto (fun j => (L j ^ 3 / Real.sqrt (H j)) ^ 2) l (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp h).congr' hsquare.symm
    have hsqrt : Tendsto (fun j => Real.sqrt ((L j ^ 3 / Real.sqrt (H j)) ^ 2)) l
        (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp hs
    simp only [Real.sqrt_zero, Real.sqrt_sq_eq_abs] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [hL, hH] with j hLj hHj
    exact abs_of_nonneg (by positivity)

theorem short_window_adaptive_tolerance {ι : Type*} {l : Filter ι} {L H : ι → ℝ}
    (hL : ∀ᶠ j in l, 0 < L j) (hH : ∀ᶠ j in l, 0 < H j)
    (hwide : Tendsto (fun j => H j / L j ^ 6) l atTop) :
    Tendsto (fun j => (L j ^ 3 / Real.sqrt (H j)) ^ (1 / 4 : ℝ)) l (𝓝 0) := by
  have hr := (short_window_rate_iff hL hH).2 hwide
  have hpow := Real.continuousAt_rpow_const 0 (1 / 4) (Or.inr (by norm_num))
  have h : Tendsto (fun j => (L j ^ 3 / Real.sqrt (H j)) ^ (1 / 4 : ℝ)) l
      (𝓝 ((0 : ℝ) ^ (1 / 4 : ℝ))) := hpow.tendsto.comp hr
  simpa only [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using h

/-- Finite Markov bound for the square of the projection error. -/
theorem short_window_exception_count {ι : Type*} (S : Finset ι) (E : ι → ℂ)
    {X H L C ε : ℝ} (hX : 0 < X) (hL : 0 < L) (hε : 0 < ε)
    (henergy : ∑ j ∈ S, ‖E j‖ ^ 2 ≤ C * X ^ 2 * Real.sqrt H * L) :
    ((S.filter fun j => ε * X / L < ‖E j‖).card : ℝ) ≤
      C / ε ^ 2 * Real.sqrt H * L ^ 3 := by
  let B := S.filter fun j => ε * X / L < ‖E j‖
  have hthreshold : 0 < ε * X / L := by positivity
  have hB : (B.card : ℝ) * (ε * X / L) ^ 2 ≤ C * X ^ 2 * Real.sqrt H * L := calc
    (B.card : ℝ) * (ε * X / L) ^ 2 = ∑ _j ∈ B, (ε * X / L) ^ 2 := by simp
    _ ≤ ∑ j ∈ B, ‖E j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      exact pow_le_pow_left₀ hthreshold.le (Finset.mem_filter.mp hj).2.le 2
    _ ≤ ∑ j ∈ S, ‖E j‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => sq_nonneg ‖E j‖)
    _ ≤ C * X ^ 2 * Real.sqrt H * L := henergy
  have hε' : ε ^ 2 ≠ 0 := pow_ne_zero _ hε.ne'
  have hscale : (C / ε ^ 2 * Real.sqrt H * L ^ 3) * (ε * X / L) ^ 2 =
      C * X ^ 2 * Real.sqrt H * L := by field_simp [hL.ne', hε']
  have hresult := (le_div_iff₀ (sq_pos_of_pos hthreshold)).2 hB
  rwa [← hscale, mul_div_cancel_right₀ _ (pow_ne_zero _ hthreshold.ne')] at hresult

/-- The adaptive threshold converts the projection bound to a bad-point density bound. -/
theorem short_window_exception_density {ι : Type*} (S : Finset ι) (E : ι → ℂ)
    {X H L C : ℝ} (hX : 0 < X) (hH : 0 < H) (hL : 0 < L)
    (henergy : ∑ j ∈ S, ‖E j‖ ^ 2 ≤ C * X ^ 2 * Real.sqrt H * L) :
    let r := L ^ 3 / Real.sqrt H
    ((S.filter fun j => r ^ (1 / 4 : ℝ) * X / L < ‖E j‖).card : ℝ) / H ≤
      C * Real.sqrt r := by
  intro r
  have hr : 0 < r := by dsimp [r]; positivity
  have hε : 0 < r ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hr _
  have hbound := short_window_exception_count S E hX hL hε henergy
  have hpow : (r ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, Real.sqrt_eq_rpow]
    norm_num
  have hr' : Real.sqrt r * Real.sqrt H = L ^ 3 / Real.sqrt r := by
    apply (eq_div_iff (Real.sqrt_ne_zero'.mpr hr)).2
    rw [mul_comm (Real.sqrt r) (Real.sqrt H), mul_assoc, ← pow_two, Real.sq_sqrt hr.le]
    dsimp [r]
    field_simp [Real.sqrt_ne_zero'.mpr hH]
  apply (div_le_iff₀ hH).2
  rw [hpow] at hbound
  refine hbound.trans_eq ?_
  calc
    C / Real.sqrt r * Real.sqrt H * L ^ 3 =
        C * Real.sqrt H * (L ^ 3 / Real.sqrt r) := by ring
    _ = C * Real.sqrt r * H := by
      rw [← hr']
      calc
        C * Real.sqrt H * (Real.sqrt r * Real.sqrt H) =
          C * Real.sqrt r * (Real.sqrt H) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hH.le]

/-- With the adaptive threshold, the exceptional density converges to zero. -/
theorem short_window_exception_density_tendsto {ι κ : Type*} {l : Filter ι}
    (S : ι → Finset κ) (E : ι → κ → ℂ) (X H L : ι → ℝ) (C : ℝ)
    (hX : ∀ᶠ j in l, 0 < X j) (hH : ∀ᶠ j in l, 0 < H j) (hL : ∀ᶠ j in l, 0 < L j)
    (henergy : ∀ᶠ j in l, ∑ n ∈ S j, ‖E j n‖ ^ 2 ≤ C * X j ^ 2 * Real.sqrt (H j) * L j)
    (hwide : Tendsto (fun j => H j / L j ^ 6) l atTop) :
    Tendsto (fun j =>
      ((S j).filter fun n => (L j ^ 3 / Real.sqrt (H j)) ^ (1 / 4 : ℝ) * X j / L j <
        ‖E j n‖).card / H j) l (𝓝 0) := by
  have hr := (short_window_rate_iff hL hH).2 hwide
  have hb := (Real.continuous_sqrt.continuousAt.tendsto.comp hr).const_mul C
  simp only [Function.comp_apply, Real.sqrt_zero, mul_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards [hH] with j hj
    positivity
  · filter_upwards [hX, hH, hL, henergy] with j hXj hHj hLj hEj
    exact short_window_exception_density (S j) (E j) hXj hHj hLj hEj

/-- Power budget for the Farey order and central arc truncation. -/
theorem farey_central_width_budget {H L Q W Cq Cw : ℝ} {k : ℕ}
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hQ : 0 ≤ Q) (hW : 0 ≤ W)
    (hCw : 0 ≤ Cw) (hHmax : H ≤ 2 * L ^ 7)
    (hQmax : Q ≤ Cq * Real.sqrt H) (hWmax : W ≤ Cw * L ^ k) :
    Q ^ 2 * W ≤ (2 * Cq ^ 2 * Cw) * L ^ (7 + k) := by
  have hQsq : Q ^ 2 ≤ Cq ^ 2 * H := calc
    Q ^ 2 ≤ (Cq * Real.sqrt H) ^ 2 := pow_le_pow_left₀ hQ hQmax 2
    _ = Cq ^ 2 * H := by rw [mul_pow, Real.sq_sqrt hH]
  calc
    Q ^ 2 * W ≤ (Cq ^ 2 * H) * (Cw * L ^ k) :=
      mul_le_mul hQsq hWmax hW (by positivity)
    _ ≤ (Cq ^ 2 * (2 * L ^ 7)) * (Cw * L ^ k) := by gcongr
    _ = (2 * Cq ^ 2 * Cw) * L ^ (7 + k) := by rw [pow_add]; ring

theorem farey_central_width_pow_sixteen {H L Q W Cq Cw : ℝ}
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hQ : 0 ≤ Q) (hW : 0 ≤ W)
    (hCw : 0 ≤ Cw) (hHmax : H ≤ 2 * L ^ 7)
    (hQmax : Q ≤ Cq * Real.sqrt H) (hWmax : W ≤ Cw * L ^ 9) :
    Q ^ 2 * W ≤ (2 * Cq ^ 2 * Cw) * L ^ 16 :=
  farey_central_width_budget hH hL hQ hW hCw hHmax hQmax hWmax

theorem farey_central_width_pow_nineteen {H L Q Cq : ℝ}
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hQ : 0 ≤ Q) (hHmax : H ≤ 2 * L ^ 7)
    (hQmax : Q ≤ Cq * Real.sqrt H) :
    Q ^ 2 * L ^ 12 ≤ (2 * Cq ^ 2) * L ^ 19 := by
  simpa only [mul_one] using
    farey_central_width_budget hH hL hQ (pow_nonneg hL 12) zero_le_one
      hHmax hQmax (show L ^ 12 ≤ 1 * L ^ 12 by rw [one_mul])

/-- Every fixed log-power arc budget is small compared with the window location. -/
theorem farey_central_width_tendsto {ι : Type*} {l : Filter ι} (X H Q W : ι → ℝ)
    (Cq Cw : ℝ) (k : ℕ) (hCw : 0 ≤ Cw) (hX : Tendsto X l atTop)
    (hbudget : ∀ᶠ j in l, 0 ≤ H j ∧ 0 ≤ Q j ∧ 0 ≤ W j ∧ H j ≤ 2 * Real.log (X j) ^ 7 ∧
      Q j ≤ Cq * Real.sqrt (H j) ∧ W j ≤ Cw * Real.log (X j) ^ k) :
    Tendsto (fun j => Q j ^ 2 * W j / X j) l (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x ^ (7 + k) / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop ((7 + k : ℕ) : ℝ) (show (0 : ℝ) < 1 by norm_num)
        ).tendsto_div_nhds_zero
  have hcomp : Tendsto (fun j => Real.log (X j) ^ (7 + k) / X j) l (𝓝 0) := hlog.comp hX
  have hupper := hcomp.const_mul (2 * Cq ^ 2 * Cw)
  have hb : Tendsto (fun j => (2 * Cq ^ 2 * Cw) * (Real.log (X j) ^ (7 + k) / X j)) l
      (𝓝 0) := by simpa only [mul_zero] using hupper
  have hX' := hX.eventually (eventually_ge_atTop (1 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards [hX', hbudget] with j hj h
    have hpos : 0 < X j := zero_lt_one.trans_le hj
    exact div_nonneg (mul_nonneg (sq_nonneg _) h.2.2.1) hpos.le
  · filter_upwards [hX', hbudget] with j hj h
    obtain ⟨hh, hq, hw, hHmax, hQmax, hWmax⟩ := h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (farey_central_width_budget hh (Real.log_nonneg hj) hq hw hCw hHmax hQmax hWmax)
      (zero_le_one.trans hj)

/-- Splitting a squarefree modulus by its gcd with the argument splits its Ramanujan sum. -/
theorem ramanujan_squarefree_factorization {q N : ℕ} (hq : 0 < q) (hsf : Squarefree q) :
    let d := q.gcd N
    let k := q / d
    d * k = q ∧ d ∣ N ∧ Nat.Coprime d k ∧ Squarefree d ∧ Squarefree k ∧
      FareyGoldbach.ramanujanSum q N =
        (d.totient : ℂ) * (ArithmeticFunction.moebius k : ℂ) := by
  intro d k
  have hdq : d ∣ q := Nat.gcd_dvd_left q N
  have hdN : d ∣ N := Nat.gcd_dvd_right q N
  have hdk : d * k = q := Nat.mul_div_cancel' hdq
  have hd : 0 < d := Nat.gcd_pos_of_pos_left N hq
  have hk : 0 < k := Nat.pos_of_mul_pos_left (hdk ▸ hq)
  have hkq : k ∣ q := ⟨d, by rw [mul_comm, hdk]⟩
  have hsd := hsf.squarefree_of_dvd hdq
  have hsk := hsf.squarefree_of_dvd hkq
  have hkN : Nat.Coprime k N := by
    apply Nat.coprime_of_dvd
    intro p hp hpk hpN
    have hpd : p ∣ d := Nat.dvd_gcd (hpk.trans hkq) hpN
    have hpp : p * p ∣ q := hdk ▸ mul_dvd_mul hpd hpk
    exact hp.not_isUnit (hsf p hpp)
  have hcop : Nat.Coprime d k := (hkN.coprime_dvd_right hdN).symm
  refine ⟨hdk, hdN, hcop, hsd, hsk, ?_⟩
  rw [← FareyGoldbach.ramanujanSum_eq_totient_of_dvd hd hsd hdN,
      ← FareyGoldbach.ramanujanSum_eq_moebius_of_coprime hk hsk hkN,
      ← FareyGoldbach.ramanujanSum_mul_of_coprime hd hk hcop, hdk]

theorem ramanujan_squarefree_abs {q N : ℕ} (hq : 0 < q) (hsf : Squarefree q) :
    ‖FareyGoldbach.ramanujanSum q N‖ = ((q.gcd N).totient : ℝ) := by
  obtain ⟨_, _, _, _, hk, hsum⟩ := ramanujan_squarefree_factorization (N := N) hq hsf
  rw [hsum, norm_mul, ArithmeticFunction.moebius_apply_of_squarefree hk]
  simp

/-- The squarefree absolute summand after the gcd split in §5.4. -/
theorem singular_tail_summand {q N : ℕ} (hq : 0 < q) (hsf : Squarefree q) :
    ‖(ArithmeticFunction.moebius q : ℂ) ^ 2 * FareyGoldbach.ramanujanSum q N /
      (q.totient : ℂ) ^ 2‖ =
      1 / ((q.gcd N).totient : ℝ) / (((q / q.gcd N).totient : ℝ) ^ 2) := by
  obtain ⟨hdk, _, hcop, _, _, _⟩ := ramanujan_squarefree_factorization (N := N) hq hsf
  have hd : 0 < q.gcd N := Nat.gcd_pos_of_pos_left N hq
  have htot : 0 < ((q.gcd N).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hqtot : (q.totient : ℝ) = ((q.gcd N).totient : ℝ) * ((q / q.gcd N).totient : ℝ) := by
    exact_mod_cast hdk ▸ Nat.totient_mul hcop
  rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
      ramanujan_squarefree_abs hq hsf, ArithmeticFunction.moebius_apply_of_squarefree hsf]
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, hqtot, mul_pow, ← div_div]
  congr 1
  field_simp

/-- The combined good set contains the points passing both fixed tolerances. -/
noncomputable def commonWindowGood {ι : Type*} (S : Finset ι)
    (signed unsigned : ι → ℝ) (εs εu : ℝ) : Finset ι :=
  S.filter fun n => signed n ≤ εs ∧ unsigned n ≤ εu

theorem common_window_good_card {ι : Type*} (S : Finset ι) (signed unsigned : ι → ℝ)
    (εs εu : ℝ) :
    S.card - ((S.filter fun n => εs < signed n).card +
      (S.filter fun n => εu < unsigned n).card) ≤
      (commonWindowGood S signed unsigned εs εu).card ∧
      (commonWindowGood S signed unsigned εs εu).card ≤ S.card := by
  classical
  let G := commonWindowGood S signed unsigned εs εu
  let Bs := S.filter fun n => εs < signed n
  let Bu := S.filter fun n => εu < unsigned n
  have hcover : G ∪ (Bs ∪ Bu) = S := by
    ext n
    simp only [G, Bs, Bu, commonWindowGood, Finset.mem_union, Finset.mem_filter]
    by_cases h : n ∈ S <;> simp only [h, false_and, false_or, true_and]
    rcases le_or_gt (signed n) εs with hs | hs
    · rcases le_or_gt (unsigned n) εu with hu | hu
      · simp [hs, hu]
      · simp [hu]
    · simp [hs]
  have hu := Finset.card_union_le Bs Bu
  have hg := Finset.card_union_le G (Bs ∪ Bu)
  rw [hcover] at hg
  change S.card - (Bs.card + Bu.card) ≤ G.card ∧ G.card ≤ S.card
  exact ⟨by omega, Finset.card_le_card (Finset.filter_subset _ _)⟩

/-- Vanishing signed and unsigned bad densities give asymptotically full common good density. -/
theorem common_window_good_density {ι κ : Type*} {l : Filter ι}
    (S : ι → Finset κ) (signed unsigned : ι → κ → ℝ) (scale : ι → ℝ)
    (hs : ∀ᶠ j in l, 0 < scale j)
    (hnorm : Tendsto (fun j => ((S j).card : ℝ) / scale j) l (𝓝 1))
    (hSigned : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun j => (((S j).filter fun n => ε < signed j n).card : ℝ) / scale j) l (𝓝 0))
    (hUnsigned : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun j => (((S j).filter fun n => ε < unsigned j n).card : ℝ) / scale j) l (𝓝 0))
    {εs εu : ℝ} (hεs : 0 < εs) (hεu : 0 < εu) :
    Tendsto (fun j => ((commonWindowGood (S j) (signed j) (unsigned j) εs εu).card : ℝ) /
      scale j) l (𝓝 1) := by
  have hlo := (hnorm.sub (hSigned εs hεs)).sub (hUnsigned εu hεu)
  simp only [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hnorm ?_ ?_
  · filter_upwards [hs] with j hj
    let G := commonWindowGood (S j) (signed j) (unsigned j) εs εu
    let Bs := (S j).filter fun n => εs < signed j n
    let Bu := (S j).filter fun n => εu < unsigned j n
    have hcard := (common_window_good_card (S j) (signed j) (unsigned j) εs εu).1
    change (S j).card - (Bs.card + Bu.card) ≤ G.card at hcard
    have hn : (S j).card ≤ G.card + Bs.card + Bu.card := by omega
    have hr : ((S j).card : ℝ) ≤ (G.card : ℝ) + (Bs.card : ℝ) + (Bu.card : ℝ) := by
      exact_mod_cast hn
    change ((S j).card : ℝ) / scale j - (Bs.card : ℝ) / scale j -
      (Bu.card : ℝ) / scale j ≤ (G.card : ℝ) / scale j
    rw [← sub_div, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hj.le
  · filter_upwards [hs] with j hj
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast (common_window_good_card (S j) (signed j) (unsigned j) εs εu).2)
      hj.le

/-- The common good density is one when normalized by the length of the real window. -/
theorem common_real_window_good_density {ι : Type*} {l : Filter ι} (X H : ι → ℝ)
    (signed unsigned : ι → ℤ → ℝ) (hH : Tendsto H l atTop)
    (hSigned : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun j =>
        (((realClosedWindow (X j) (H j)).filter fun n => ε < signed j n).card : ℝ) / H j)
        l (𝓝 0))
    (hUnsigned : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun j =>
        (((realClosedWindow (X j) (H j)).filter fun n => ε < unsigned j n).card : ℝ) / H j)
        l (𝓝 0))
    {εs εu : ℝ} (hεs : 0 < εs) (hεu : 0 < εu) :
    Tendsto (fun j =>
      ((commonWindowGood (realClosedWindow (X j) (H j)) (signed j) (unsigned j) εs εu).card : ℝ) /
        H j)
      l (𝓝 1) :=
  common_window_good_density (fun j => realClosedWindow (X j) (H j)) signed unsigned H
    (hH.eventually (eventually_gt_atTop (0 : ℝ))) (real_window_normalized_count X H hH)
    hSigned hUnsigned hεs hεu

end ShortWindow

end WindowAssembly

/-! ## Theorem 4: Joint interval and residue localization -/

theorem local_modulus_budget {N H L B : ℝ} {r : ℕ}
    (hN : 0 < N) (hH : 0 < H) (hHN : H ≤ N)
    (h : N * (r : ℝ) / H ≤ L ^ B) :
    (r : ℝ) ≤ L ^ B ∧ N * (r : ℝ) / L ^ B ≤ H := by
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have hprod := (div_le_iff₀ hH).mp h
  have hbound : (r : ℝ) ≤ L ^ B := by
    calc
      (r : ℝ) = N * (r : ℝ) / N := by field_simp
      _ ≤ N * (r : ℝ) / H := div_le_div_of_nonneg_left (mul_nonneg hN.le hr) hH hHN
      _ ≤ L ^ B := h
  refine ⟨hbound, ?_⟩
  rcases eq_or_lt_of_le hr with hr0 | hrpos
  · simp [← hr0, hH.le]
  · exact (div_le_iff₀ (hrpos.trans_le hbound)).mpr (by simpa [mul_comm] using hprod)

theorem mul_residue_reduce {m n a r : ℕ} (hr : 0 < r) (hm : Nat.Coprime m r) :
    Nat.ModEq r (m * n) a ↔
      (r.gcd a ∣ n) ∧
      Nat.ModEq (r / r.gcd a) (m * (n / r.gcd a)) (a / r.gcd a) := by
  let d := r.gcd a
  have hdr : d ∣ r := Nat.gcd_dvd_left r a
  have hda : d ∣ a := Nat.gcd_dvd_right r a
  have hd : d ≠ 0 := (Nat.gcd_pos_of_pos_left a hr).ne'
  have hcancel (hdn : d ∣ n) :
      Nat.ModEq r (m * n) a ↔ Nat.ModEq (r / d) (m * (n / d)) (a / d) := by
    have heq : d * (m * (n / d)) = m * n := by
      rw [mul_left_comm, Nat.mul_div_cancel' hdn]
    simpa only [heq, Nat.mul_div_cancel' hda, Nat.mul_div_cancel' hdr] using
      (Nat.ModEq.mul_left_cancel_iff' (a := m * (n / d)) (b := a / d) (m := r / d) hd)
  constructor
  · intro h
    have hzero : Nat.ModEq d a 0 := Nat.modEq_zero_iff_dvd.mpr hda
    have hmn : d ∣ m * n := Nat.modEq_zero_iff_dvd.mp ((h.of_dvd hdr).trans hzero)
    have hdn := (hm.symm.coprime_dvd_left hdr).dvd_of_dvd_mul_left hmn
    exact ⟨hdn, (hcancel hdn).mp h⟩
  · rintro ⟨hdn, h⟩
    exact (hcancel hdn).mpr h

theorem reflected_residue {N u r a : ℕ} (hu : u ≤ N) :
    Nat.ModEq r u a → Int.ModEq (r : ℤ) ((N - u : ℕ) : ℤ) ((N : ℤ) - a) := by
  intro h
  rw [Int.natCast_sub hu]
  exact Int.ModEq.rfl.sub (Int.modEq_of_dvd h.dvd)

theorem crt_local_intersection {r s x a b c : ℕ}
    (hcr : Nat.ModEq r c a) (hcs : Nat.ModEq s c b) :
    Nat.ModEq r x a ∧ Nat.ModEq s x b ↔ Nat.ModEq (r.lcm s) x c := by
  rw [← Nat.modEq_and_modEq_iff_modEq_lcm]
  exact and_congr ⟨fun h => h.trans hcr.symm, fun h => h.trans hcr⟩
    ⟨fun h => h.trans hcs.symm, fun h => h.trans hcs⟩

theorem coprime_local_crt {r s : ℕ} (hcop : r.Coprime s) (a b : ℕ) :
    ∃ c : ℕ, Nat.ModEq r c a ∧ Nat.ModEq s c b ∧
      ∀ x : ℕ, Nat.ModEq r x a ∧ Nat.ModEq s x b ↔ Nat.ModEq (r * s) x c := by
  let c := Nat.chineseRemainder hcop a b
  refine ⟨c.val, c.prop.1, c.prop.2, fun x => ?_⟩
  rw [← hcop.lcm_eq_mul]
  exact crt_local_intersection (x := x) c.prop.1 c.prop.2

theorem exchange_mask (TU TV : ℂ) :
    TV + (1 - TV) * TU + (1 - TV) * (1 - TU) = 1 := by ring

theorem alternating_binomial {h : ℕ} (hh : 0 < h) (s : ℕ) :
    (∑ j ∈ Finset.range (s + 1), (-1 : ℤ) ^ j * (h.choose j : ℤ)) =
      (-1 : ℤ) ^ s * ((h - 1).choose s : ℤ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  simpa using (Int.alternating_sum_range_choose_eq_choose (n := n) (m := s))

structure LocalRealInterval where
  lower : ℝ
  upper : ℝ
  leftClosed : Bool
  rightClosed : Bool

def LocalRealInterval.length (I : LocalRealInterval) : ℝ := I.upper - I.lower

def LocalRealInterval.Contains (I : LocalRealInterval) (x : ℝ) : Prop :=
  (I.lower < x ∨ I.leftClosed = true ∧ I.lower = x) ∧
    (x < I.upper ∨ I.rightClosed = true ∧ x = I.upper)

def localJ (N : ℕ) (I : LocalRealInterval) : Finset ℕ :=
  (Finset.Icc 1 (N - 1)).filter fun n => I.Contains (n : ℝ)

def localAP (N r : ℕ) (a : ℤ) (I : LocalRealInterval) : Finset ℕ :=
  (localJ N I).filter fun n => Int.ModEq (r : ℤ) (n : ℤ) a

def discreteBVNorm (J : Finset ℕ) (w : ℕ → ℂ) : ℝ :=
  ((J.sup (fun n => ‖w n‖₊) : NNReal) : ℝ) + (eVariationOn w (J : Set ℕ)).toReal

def localCompatible (N r : ℕ) (a : ℤ) (y : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ r → (p : ℝ) ≤ y → ¬ (p : ℤ) ∣ (N : ℤ) - a

def localDensity (N r : ℕ) (a : ℤ) (y : ℝ) : ℝ :=
  if localCompatible N r a y then
    ∏ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ N * r),
      (1 - 1 / ((p : ℝ) - 1))
  else 0

def localRoughIndicator (y : ℝ) (n : ℕ) : ℝ :=
  if RoughPrimeParity.IsRough y n then 1 else 0

def localRoughMangoldt (N r : ℕ) (a : ℤ) (I : LocalRealInterval)
    (w : ℕ → ℂ) (f : ArithmeticFunction ℤ) (y : ℝ) : ℂ :=
  ∑ n ∈ localAP N r a I,
    (ArithmeticFunction.vonMangoldt n : ℂ) * roughCoeff f y (N - n) * w n

def localRoughPrime (N r : ℕ) (a : ℤ) (I : LocalRealInterval)
    (w : ℕ → ℂ) (f : ArithmeticFunction ℤ) (y : ℝ) : ℂ :=
  ∑ n ∈ (localAP N r a I).filter Nat.Prime, roughCoeff f y (N - n) * w n

def localMoebiusChowla (N r : ℕ) (a : ℤ) (I : LocalRealInterval) (w : ℕ → ℂ) : ℂ :=
  ∑ n ∈ localAP N r a I,
    (ArithmeticFunction.moebius n : ℂ) * (ArithmeticFunction.moebius (N - n) : ℂ) * w n

private theorem localAP_mem {N r n : ℕ} {a : ℤ} {I : LocalRealInterval}
    (h : n ∈ localAP N r a I) :
    n ∈ localJ N I ∧ 1 ≤ n ∧ n < N ∧ Int.ModEq (r : ℤ) (n : ℤ) a := by
  have ⟨hJ, hc⟩ := Finset.mem_filter.mp h
  have ⟨h₁, h₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hJ).1
  exact ⟨hJ, h₁, by omega, hc⟩

private theorem dvd_of_residue {d n r : ℕ} {a : ℤ} (hd : d ∣ r) (ha : d ∣ a.natAbs)
    (hc : Int.ModEq (r : ℤ) (n : ℤ) a) : d ∣ n := by
  have hdiff := (Int.natCast_dvd_natCast.mpr hd).trans hc.dvd
  have hac : (d : ℤ) ∣ a := Int.natAbs_dvd_natAbs.mp (by simpa using ha)
  exact Int.natCast_dvd_natCast.mp (show (d : ℤ) ∣ (n : ℤ) from by
    simpa using dvd_sub hac hdiff)

private theorem local_norm_le_bv {J : Finset ℕ} {w : ℕ → ℂ} {n : ℕ} (hn : n ∈ J) :
    ‖w n‖ ≤ discreteBVNorm J w := by
  have hsup : ‖w n‖₊ ≤ J.sup (fun i => ‖w i‖₊) := Finset.le_sup (f := fun i => ‖w i‖₊) hn
  exact le_add_of_le_of_nonneg hsup ENNReal.toReal_nonneg

private theorem norm_roughCoeff_le_one {f : ArithmeticFunction ℤ} (hf : IsParitySign f)
    (y : ℝ) (n : ℕ) : ‖roughCoeff f y n‖ ≤ 1 := by
  have habs : |f n| ≤ 1 := by
    rcases hf with rfl | rfl
    · exact ArithmeticFunction.abs_moebius_le_one
    · exact RoughPrimeParity.abs_liouville_le_one n
  unfold roughCoeff
  split_ifs with hn
  · rw [Complex.norm_intCast]
    exact_mod_cast habs
  · simp

/-- A prime in a nonunit class must equal its gcd with the modulus. -/
theorem nonunit_prime_eq_gcd {n r : ℕ} {a : ℤ} (hd : 1 < a.natAbs.gcd r)
    (hn : n.Prime) (hc : Int.ModEq (r : ℤ) (n : ℤ) a) : n = a.natAbs.gcd r := by
  have hdn := dvd_of_residue (Nat.gcd_dvd_right a.natAbs r) (Nat.gcd_dvd_left a.natAbs r) hc
  exact ((Nat.dvd_prime hn).mp hdn).resolve_left (by omega) |>.symm

private theorem mangoldt_dvd_prime_power {n p N : ℕ} (hp : p.Prime) (hn : n ≤ N)
    (hpn : p ∣ n) (hΛ : ArithmeticFunction.vonMangoldt n ≠ 0) :
    n ∣ p ^ Nat.log p N := by
  obtain ⟨q, j, hq, _, rfl⟩ := (isPrimePow_nat_iff n).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
  have hqeq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpn)
  subst q
  exact pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt hn)

theorem nonunit_rough_prime_reflection (N r : ℕ) (a : ℤ) (I : LocalRealInterval)
    (w : ℕ → ℂ) (f : ArithmeticFunction ℤ) (y : ℝ) (hN : 3 ≤ N)
    (hd : 1 < a.natAbs.gcd r) (hf : IsParitySign f) :
    ‖localRoughMangoldt N r a I w f y‖ ≤ discreteBVNorm (localJ N I) w * Real.log N ∧
      ‖localRoughPrime N r a I w f y‖ ≤ discreteBVNorm (localJ N I) w := by
  let J := localJ N I
  let S := localAP N r a I
  let V := discreteBVNorm J w
  have hV : 0 ≤ V := add_nonneg (NNReal.coe_nonneg _) ENNReal.toReal_nonneg
  have hweight (n : ℕ) (hn : n ∈ S) : ‖roughCoeff f y (N - n) * w n‖ ≤ V := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_roughCoeff_le_one hf y _)).trans
      (local_norm_le_bv (localAP_mem hn).1)
  constructor
  · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show a.natAbs.gcd r ≠ 1 by omega)
    have hpr := hpd.trans (Nat.gcd_dvd_right a.natAbs r)
    have hpa := hpd.trans (Nat.gcd_dvd_left a.natAbs r)
    let D := p ^ Nat.log p N
    have hD : 0 < D := pow_pos hp.pos _
    have hbound : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n ≤ Real.log N := by
      have hs (n : ℕ) (hn : n ∈ S) (hΛ : ArithmeticFunction.vonMangoldt n ≠ 0) :
          n ∈ D.divisors := Nat.mem_divisors.mpr
        ⟨mangoldt_dvd_prime_power hp (localAP_mem hn).2.2.1.le
          (dvd_of_residue hpr hpa (localAP_mem hn).2.2.2) hΛ, hD.ne'⟩
      calc
        ∑ n ∈ S, ArithmeticFunction.vonMangoldt n =
            ∑ n ∈ S.filter (· ∈ D.divisors), ArithmeticFunction.vonMangoldt n := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨hn, hs n hn hne⟩)
        _ ≤ ∑ n ∈ D.divisors, ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.mp hn).2)
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        _ = Real.log D := ArithmeticFunction.vonMangoldt_sum
        _ ≤ Real.log N := Real.log_le_log (by exact_mod_cast hD)
          (by exact_mod_cast Nat.pow_log_le_self p (show N ≠ 0 by omega))
    calc
      ‖localRoughMangoldt N r a I w f y‖ ≤
          ∑ n ∈ S, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * roughCoeff f y (N - n) * w n‖ :=
        norm_sum_le _ _
      _ ≤ ∑ n ∈ S, V * ArithmeticFunction.vonMangoldt n := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_comm V]
        exact mul_le_mul_of_nonneg_left (hweight n hn) ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ V * Real.log N := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hbound hV
  · let P := S.filter Nat.Prime
    have hcard : P.card ≤ 1 := Finset.card_le_one.mpr fun m hm n hn => by
      have hmem₁ := Finset.mem_filter.mp hm
      have hmem₂ := Finset.mem_filter.mp hn
      rw [nonunit_prime_eq_gcd hd hmem₁.2 (localAP_mem hmem₁.1).2.2.2,
        nonunit_prime_eq_gcd hd hmem₂.2 (localAP_mem hmem₂.1).2.2.2]
    calc
      ‖localRoughPrime N r a I w f y‖ ≤ ∑ n ∈ P, ‖roughCoeff f y (N - n) * w n‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ ∈ P, V := Finset.sum_le_sum fun n hn => hweight n (Finset.mem_filter.mp hn).1
      _ ≤ V := by simpa using mul_le_mul_of_nonneg_right (show (P.card : ℝ) ≤ 1 by exact_mod_cast hcard) hV

theorem nonunit_distinct_prime_divisors_zero {N r p q : ℕ} {a : ℤ} (I : LocalRealInterval)
    (w : ℕ → ℂ) (f : ArithmeticFunction ℤ) (y : ℝ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpd : p ∣ a.natAbs.gcd r) (hqd : q ∣ a.natAbs.gcd r) :
    localRoughMangoldt N r a I w f y = 0 ∧ localRoughPrime N r a I w f y = 0 := by
  have noPrimePower (n : ℕ) (hn : n ∈ localAP N r a I) : ¬ IsPrimePow n := by
    intro h
    have hc := (localAP_mem hn).2.2.2
    have hd := dvd_of_residue (Nat.gcd_dvd_right a.natAbs r) (Nat.gcd_dvd_left a.natAbs r) hc
    obtain ⟨t, j, ht, _, rfl⟩ := (isPrimePow_nat_iff n).mp h
    exact hpq (((Nat.prime_dvd_prime_iff_eq hp ht).mp (hp.dvd_of_dvd_pow (hpd.trans hd))).trans
      ((Nat.prime_dvd_prime_iff_eq hq ht).mp (hq.dvd_of_dvd_pow (hqd.trans hd))).symm)
  constructor
  · apply Finset.sum_eq_zero
    intro n hn
    have hz := not_ne_iff.mp (mt ArithmeticFunction.vonMangoldt_ne_zero_iff.mp (noPrimePower n hn))
    simp [hz]
  · apply Finset.sum_eq_zero
    intro n hn
    have ⟨hmem, hprime⟩ := Finset.mem_filter.mp hn
    exact (noPrimePower n hmem hprime.isPrimePow).elim

theorem forced_rough_obstruction_pointwise {N r n p : ℕ} {a : ℤ} {y : ℝ}
    (hp : p.Prime) (hpy : (p : ℝ) ≤ y) (hpr : p ∣ r) (hpa : (p : ℤ) ∣ (N : ℤ) - a)
    (hc : Int.ModEq (r : ℤ) (n : ℤ) a) :
    localDensity N r a y = 0 ∧ localRoughIndicator y (N - n) = 0 := by
  refine ⟨ite_eq_right (fun h => h p hp hpr hpy hpa), ?_⟩
  apply ite_eq_right
  intro hrough
  have hn : n ≤ N := by
    by_contra! h
    exact hrough.1 (Nat.sub_eq_zero_of_le h.le)
  have hdiff := (Int.natCast_dvd_natCast.mpr hpr).trans hc.dvd
  have hdvd : p ∣ N - n := Int.natCast_dvd_natCast.mp (by
    rw [Int.natCast_sub hn]
    simpa using (show (p : ℤ) ∣ ((N : ℤ) - a) + (a - (n : ℤ)) from dvd_add hpa hdiff))
  exact hrough.2 p hp hpy hdvd

theorem forced_rough_obstruction_zero {N r : ℕ} {a : ℤ} {y : ℝ} (I : LocalRealInterval)
    (w : ℕ → ℂ) (f : ArithmeticFunction ℤ) (h : ¬ localCompatible N r a y) :
    localRoughMangoldt N r a I w f y = 0 ∧ localRoughPrime N r a I w f y = 0 := by
  have he := h
  simp only [localCompatible, not_forall, not_not] at he
  obtain ⟨p, hp, hpr, hpy, hpa⟩ := he
  have hz (n : ℕ) (hn : n ∈ localAP N r a I) : roughCoeff f y (N - n) = 0 := by
    have hzero := (forced_rough_obstruction_pointwise hp hpy hpr hpa (localAP_mem hn).2.2.2).2
    have hnot : ¬ RoughPrimeParity.IsRough y (N - n) := by
      intro hr
      simp [localRoughIndicator, hr] at hzero
    simp [roughCoeff, hnot]
  constructor
  · exact Finset.sum_eq_zero fun n hn => by simp [hz n hn]
  · exact Finset.sum_eq_zero fun n hn => by simp [hz n (Finset.mem_filter.mp hn).1]

theorem compatible_zero_density_two_power_support {N r : ℕ} {a : ℤ} {y : ℝ}
    (I : LocalRealInterval) (hcomp : localCompatible N r a y) (hD : localDensity N r a y = 0)
    {n : ℕ} (hn : n ∈ localAP N r a I) (hΛ : ArithmeticFunction.vonMangoldt n ≠ 0)
    (hrough : RoughPrimeParity.IsRough y (N - n)) : ∃ j : ℕ, 0 < j ∧ n = 2 ^ j := by
  unfold localDensity at hD
  rw [ite_eq_left hcomp, Finset.prod_eq_zero_iff] at hD
  obtain ⟨p, hp, hval⟩ := hD
  have ⟨hpwin, _, hpNr⟩ := Finset.mem_filter.mp hp
  have ⟨hp₂, hpfloor⟩ := Finset.mem_Icc.mp hpwin
  have hpge : (2 : ℝ) ≤ p := by exact_mod_cast hp₂
  have hpne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hpeq : p = 2 := by
    field_simp [hpne] at hval
    exact_mod_cast (show (p : ℝ) = (2 : ℝ) by linarith)
  subst p
  have hy : (2 : ℝ) ≤ y := by
    by_contra! h
    have hf := Nat.floor_lt (show 0 ≤ max y 0 by positivity) (n := 2)
    have : ⌊max y 0⌋₊ < 2 := hf.mpr (by simpa using h)
    exact (not_lt_of_ge hpfloor) (lt_of_le_of_lt (Nat.floor_mono (le_max_left y 0)) this)
  have hnot : ¬ 2 ∣ N := fun hd => hpNr (dvd_mul_of_dvd_left hd r)
  have hnle := (localAP_mem hn).2.2.1.le
  have hndvd : 2 ∣ n := by
    have hodd : ¬ 2 ∣ N - n := hrough.2 2 Nat.prime_two hy
    rw [Nat.dvd_iff_mod_eq_zero] at hnot hodd ⊢
    omega
  obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff n).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
  have hp₂ := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow hndvd)
  exact ⟨j, hj, by rw [hp₂]⟩

theorem reflected_moebius_square_pointwise {N r n p : ℕ} {a : ℤ} (hp : p.Prime)
    (hpN : p ^ 2 ∣ N) (hpr : p ^ 2 ∣ r) (hpa : p ^ 2 ∣ a.natAbs)
    (hc : Int.ModEq (r : ℤ) (n : ℤ) a) :
    ArithmeticFunction.moebius n = 0 ∧ ArithmeticFunction.moebius (N - n) = 0 := by
  have hpn := dvd_of_residue hpr hpa hc
  have hpref := Nat.dvd_sub hpN hpn
  refine ⟨?_, ?_⟩
  · exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree
      (fun h => Nat.squarefree_iff_prime_squarefree.mp h p hp (by simpa [pow_two] using hpn))
  · exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree
      (fun h => Nat.squarefree_iff_prime_squarefree.mp h p hp (by simpa [pow_two] using hpref))

/-- A square dividing the reflected residue forces the reflected Möbius factor to vanish. -/
theorem reflected_residue_moebius_zero {N r n p : ℕ} {a : ℤ} (hp : p.Prime)
    (hpr : p ^ 2 ∣ r) (hpa : ((p ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) - a)
    (hn : n ≤ N) (hc : Int.ModEq (r : ℤ) (n : ℤ) a) :
    ArithmeticFunction.moebius (N - n) = 0 := by
  have hdiff := (Int.natCast_dvd_natCast.mpr hpr).trans hc.dvd
  have hcast : ((p ^ 2 : ℕ) : ℤ) ∣ ((N - n : ℕ) : ℤ) := by
    rw [Int.natCast_sub hn, show (N : ℤ) - (n : ℤ) = ((N : ℤ) - a) + (a - (n : ℤ)) by ring]
    exact dvd_add hpa hdiff
  have hsq := Int.natCast_dvd_natCast.mp hcast
  exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree
    (fun h => Nat.squarefree_iff_prime_squarefree.mp h p hp (by simpa [pow_two] using hsq))

theorem reflected_moebius_chowla_square_zero {N r p : ℕ} {a : ℤ} (I : LocalRealInterval)
    (w : ℕ → ℂ) (hp : p.Prime) (hpN : p ^ 2 ∣ N) (hpr : p ^ 2 ∣ r) (hpa : p ^ 2 ∣ a.natAbs) :
    localMoebiusChowla N r a I w = 0 := by
  refine Finset.sum_eq_zero fun n hn => ?_
  have hmem := localAP_mem hn
  have hz := reflected_moebius_square_pointwise hp hpN hpr hpa hmem.2.2.2
  simp [hz.1, hz.2]

/-! ## Theorem 5: Shared-cofactor diagonalization -/

def effStep (r q : ℕ) : ℕ := r / r.gcd q

theorem cofactor_difference {N x₁ x₂ A₁ A₂ : ℤ} {q : ℕ}
    (h₁ : x₁ + A₁ * q = N) (h₂ : x₂ + A₂ * q = N) :
    x₁ - x₂ = (A₂ - A₁) * q := by linear_combination h₁ - h₂

theorem cofactor_determinant {N x₁ x₂ A₁ A₂ : ℤ} {q : ℕ}
    (h₁ : x₁ + A₁ * q = N) (h₂ : x₂ + A₂ * q = N) :
    A₂ * x₁ - A₁ * x₂ = N * (A₂ - A₁) := by
  linear_combination A₂ * h₁ - A₁ * h₂

theorem positive_cofactor_iff {N x₁ x₂ A₁ A₂ : ℤ}
    (ha : 0 < A₁) (hpos : x₁ < N) (hcop : A₁.gcd A₂ = 1) :
    (∃! q : ℤ, 0 < q ∧ x₁ + A₁ * q = N ∧ x₂ + A₂ * q = N) ↔
      A₂ * x₁ - A₁ * x₂ = N * (A₂ - A₁) := by
  simpa only [mul_one] using
    (QuantitativeTarget3A.direct_positive_cofactor_iff (n := 1) (s := 1) (m := x₁) (r := x₂)
      ha (by simpa using hpos) hcop)

theorem effective_step_dvd {r q : ℕ} {z : ℤ} (hr : 0 < r)
    (h : (r : ℤ) ∣ (q : ℤ) * z) : (effStep r q : ℤ) ∣ z := by
  have hnat : r ∣ q * z.natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h
  have hm : Nat.ModEq r (q * z.natAbs) (q * 0) := by
    simpa using Nat.modEq_zero_iff_dvd.mpr hnat
  have hz : effStep r q ∣ z.natAbs := Nat.modEq_zero_iff_dvd.mp (hm.cancel_left_div_gcd hr)
  exact Int.natAbs_dvd_natAbs.mp (by simpa using hz)

theorem effective_step_lcm {r q : ℕ} (hq : 0 < q) : q * effStep r q = Nat.lcm r q := by
  have hg := Nat.gcd_pos_of_pos_right r hq
  apply Nat.eq_of_mul_eq_mul_left hg
  calc
    r.gcd q * (q * effStep r q) = q * (r.gcd q * effStep r q) := mul_left_comm _ _ _
    _ = q * r := by rw [effStep, Nat.mul_div_cancel' (Nat.gcd_dvd_left r q)]
    _ = r.gcd q * Nat.lcm r q := by rw [Nat.gcd_mul_lcm, mul_comm]

theorem divisor_gap {d : ℕ} {z : ℤ} (hd : 0 < d) (hdiv : (d : ℤ) ∣ z)
    (hgap : |(z : ℝ)| < (d : ℝ)) : z = 0 := by
  obtain ⟨a, rfl⟩ := hdiv
  have hdreal : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hdreal] at hgap
  have ha : |(a : ℝ)| < 1 := lt_of_mul_lt_mul_left (by simpa using hgap) hdreal.le
  have halt : |a| < (1 : ℤ) := by exact_mod_cast ha
  rw [Int.eq_zero_of_abs_lt_dvd (one_dvd a) halt, mul_zero]

theorem localized_shared_cofactor {N x₁ x₂ A₁ A₂ : ℤ} {q r : ℕ} {Y H : ℝ}
    (hq : 0 < q) (hr : 0 < r) (h₁ : x₁ + A₁ * q = N) (h₂ : x₂ + A₂ * q = N)
    (hA₁ : (A₁ : ℝ) ∈ Set.Icc Y (4 * Y)) (hA₂ : (A₂ : ℝ) ∈ Set.Icc Y (4 * Y))
    (hwin : |((x₁ - x₂ : ℤ) : ℝ)| ≤ H) (hclass : (r : ℤ) ∣ x₁ - x₂) :
    ((effStep r q : ℤ) ∣ A₁ - A₂) ∧
      |((A₁ - A₂ : ℤ) : ℝ)| ≤ min (3 * Y) (H / (q : ℝ)) ∧
      (min (3 * Y) (H / (q : ℝ)) < (effStep r q : ℝ) → A₁ = A₂ ∧ x₁ = x₂) := by
  have hdiff := cofactor_difference h₂ h₁
  have hdiv : (effStep r q : ℤ) ∣ A₁ - A₂ := by
    apply effective_step_dvd hr
    rw [mul_comm, ← hdiff]
    exact dvd_sub_comm.mp hclass
  have hqreal : 0 < (q : ℝ) := by exact_mod_cast hq
  have hlength : |((A₁ - A₂ : ℤ) : ℝ)| ≤ H / (q : ℝ) := by
    apply (le_div_iff₀ hqreal).mpr
    rw [← abs_of_pos hqreal, ← abs_mul, ← Int.cast_natCast, ← Int.cast_mul, ← hdiff]
    simpa only [Int.cast_sub, abs_sub_comm] using hwin
  have hsize : |((A₁ - A₂ : ℤ) : ℝ)| ≤ 3 * Y := by
    rw [Int.cast_sub, abs_le]
    exact ⟨by linarith [hA₁.1, hA₂.2], by linarith [hA₁.2, hA₂.1]⟩
  have hmin := le_min hsize hlength
  refine ⟨hdiv, hmin, fun hg => ?_⟩
  have hd : 0 < effStep r q := by
    unfold effStep
    exact Nat.div_pos (Nat.gcd_le_left q hr) (Nat.gcd_pos_of_pos_left q hr)
  have he := sub_eq_zero.mp (divisor_gap hd hdiv (hmin.trans_lt hg))
  exact ⟨he, by linarith [congrArg (fun a : ℤ => a * (q : ℤ)) he]⟩

theorem localized_shared_cofactor_zero_endpoint {N x₁ x₂ A₁ A₂ : ℤ} {q r : ℕ} {H : ℝ}
    (hq : 0 < q) (hr : 0 < r) (h₁ : x₁ + A₁ * q = N) (h₂ : x₂ + A₂ * q = N)
    (hA₁ : (A₁ : ℝ) ∈ Set.Icc 0 (4 * 0)) (hA₂ : (A₂ : ℝ) ∈ Set.Icc 0 (4 * 0))
    (hwin : |((x₁ - x₂ : ℤ) : ℝ)| ≤ H) (hclass : (r : ℤ) ∣ x₁ - x₂) :
    A₁ = A₂ ∧ x₁ = x₂ := by
  have hd : 0 < effStep r q := Nat.div_pos (Nat.gcd_le_left q hr) (Nat.gcd_pos_of_pos_left q hr)
  have hg : min (3 * 0 : ℝ) (H / (q : ℝ)) < (effStep r q : ℝ) := by
    apply (min_le_left _ _).trans_lt
    simpa using (show (0 : ℝ) < (effStep r q : ℝ) by exact_mod_cast hd)
  exact (localized_shared_cofactor hq hr h₁ h₂ hA₁ hA₂ hwin hclass).2.2 hg

theorem short_window_from_trim {N H Y T q : ℝ} (hN : 1 < N) (hY : 0 < Y)
    (hq : N / (4 * Y * (Real.log N) ^ T) ≤ q)
    (hwin : 4 * H * Y * (Real.log N) ^ T / N < 1) : H < q := by
  have hlog := Real.log_pos hN
  have hpos : 0 < 4 * Y * (Real.log N) ^ T := by positivity
  have h := (div_lt_iff₀ (zero_lt_one.trans hN)).mp hwin
  exact ((lt_div_iff₀ hpos).mpr (by simpa [mul_assoc, mul_left_comm, mul_comm] using h)).trans_le hq

theorem label_constant_on_path (vertexLabel edgeLeftLabel edgeRightLabel : ℕ → ℤ) (k : ℕ)
    (hvertex : ∀ i < k, edgeLeftLabel i = vertexLabel i ∧ edgeRightLabel i = vertexLabel (i + 1))
    (hdiagonal : ∀ i < k, edgeLeftLabel i = edgeRightLabel i) :
    ∀ i ≤ k, vertexLabel i = vertexLabel 0 := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have hik : i < k := by omega
    have ⟨hl, hr⟩ := hvertex i hik
    exact hr.symm.trans ((hdiagonal i hik).symm.trans (hl.trans (ih hik.le)))

theorem diagonal_square {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℂ)
    (h : ∀ i ∈ S, ∀ j ∈ S, w i ≠ 0 → w j ≠ 0 → i = j) :
    ‖∑ i ∈ S, w i‖ ^ 2 = ∑ i ∈ S, ‖w i‖ ^ 2 := by
  by_cases hz : ∃ i ∈ S, w i ≠ 0
  · obtain ⟨i, hi, hwi⟩ := hz
    have hzero (j : ι) (hj : j ∈ S) (hne : j ≠ i) : w j = 0 := by
      by_contra hNZ
      exact hne (h j hj i hi hNZ hwi)
    rw [Finset.sum_eq_single_of_mem i hi hzero,
      Finset.sum_eq_single_of_mem i hi (fun j hj hne => by simp [hzero j hj hne])]
  · push Not at hz
    rw [Finset.sum_eq_zero hz, Finset.sum_eq_zero (fun j hj => by simp [hz j hj])]
    simp

/-- The finite raw square (7.3), with each label's factorizations already combined in `w`. -/
theorem localized_diagonal_square (Q : Finset ℕ) (S : Finset ℤ) (w : ℤ → ℤ → ℂ)
    {N c : ℤ} {r : ℕ} {X H Y : ℝ} (hr : 0 < r)
    (hgap : ∀ q ∈ Q, 0 < q ∧ min (3 * Y) (H / (q : ℝ)) < (effStep r q : ℝ))
    (hsupport : ∀ q ∈ Q, ∀ A ∈ S, w A (N - A * q) ≠ 0 →
      (A : ℝ) ∈ Set.Icc Y (4 * Y) ∧ (((N - A * q : ℤ) : ℝ)) ∈ Set.Icc X (X + H) ∧
        Int.ModEq (r : ℤ) (N - A * q) c) :
    (∑ q ∈ Q, ‖∑ A ∈ S, w A (N - A * q)‖ ^ 2) =
      ∑ q ∈ Q, ∑ A ∈ S, ‖w A (N - A * q)‖ ^ 2 := by
  refine Finset.sum_congr rfl fun q hq => diagonal_square S _ fun A hA B hB hAw hBw => ?_
  let x : ℤ := N - A * q
  let y : ℤ := N - B * q
  have hx : x + A * q = N := sub_add_cancel _ _
  have hy : y + B * q = N := sub_add_cancel _ _
  obtain ⟨hAlabel, hX, hxc⟩ := hsupport q hq A hA hAw
  obtain ⟨hBlabel, hY, hyc⟩ := hsupport q hq B hB hBw
  have hwin : |((x - y : ℤ) : ℝ)| ≤ H := by
    rw [Int.cast_sub, abs_le]
    change (-(H) ≤ (x : ℝ) - (y : ℝ)) ∧ (x : ℝ) - (y : ℝ) ≤ H
    exact ⟨by linarith [hX.1, hY.2], by linarith [hX.2, hY.1]⟩
  have hclass : (r : ℤ) ∣ x - y := (hyc.trans hxc.symm).dvd
  have ⟨hqpos, hqgap⟩ := hgap q hq
  exact ((localized_shared_cofactor hqpos hr hx hy hAlabel hBlabel hwin hclass).2.2 hqgap).1

theorem counterexample_raw_step :
    (32 : ℝ) * 3 / 1024 < 1 ∧ (3 : ℝ) * 3 < 26 ∧ effStep 26 13 = 2 ∧
    (2 : ℝ) < 32 / 13 ∧ (3 : ℤ) ≠ 5 ∧
    (985 : ℤ) + 3 * 13 = 1024 ∧ (959 : ℤ) + 5 * 13 = 1024 ∧
    (985 : ℤ) - 959 = (5 - 3) * 13 ∧
    (5 : ℤ) * 985 - 3 * 959 = 1024 * (5 - 3) ∧
    (3 : ℤ) ∈ Set.Icc 3 12 ∧ (5 : ℤ) ∈ Set.Icc 3 12 ∧
    (985 : ℤ) ∈ Set.Icc 958 (958 + 32) ∧ (959 : ℤ) ∈ Set.Icc 958 (958 + 32) ∧
    (985 : ℤ) = 197 * 5 ∧ (959 : ℤ) = 137 * 7 ∧
    Nat.Coprime 985 1024 ∧ Nat.Coprime 959 1024 ∧
    Int.ModEq 26 985 23 ∧ Int.ModEq 26 959 23 := by
  norm_num [effStep, Set.mem_Icc, Int.ModEq, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]

theorem counterexample_unshared_vertex_label :
    ((3 : ℤ) ≠ 5 ∧ (979 : ℤ) + 3 * 15 = 1024 ∧ (979 : ℤ) + 5 * 9 = 1024 ∧
      (3 : ℤ) ∈ Set.Icc 3 12 ∧ (5 : ℤ) ∈ Set.Icc 3 12 ∧
      (979 : ℤ) ∈ Set.Icc 979 (979 + 1) ∧ Int.ModEq 1 979 0 ∧
      min (3 * 3 : ℝ) (1 / 15) < effStep 1 15 ∧
      min (3 * 3 : ℝ) (1 / 9) < effStep 1 9) ∧
    ¬ ∃ v : ℕ → ℤ, v 0 = 3 ∧ v 1 = 3 ∧ v 1 = 5 ∧ v 2 = 5 := by
  constructor
  · norm_num [effStep, Set.mem_Icc, Int.ModEq, Nat.gcd_rec, min_def]
  · rintro ⟨v, _, h₃, h₅, _⟩
    omega

end

end MidscaleLocalizedParity
