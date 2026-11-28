import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.OrderClosed

/-!
# Rough reflected prime parity

This certificate accompanies `RoughPrimeParity_Proof.md`. It checks the parameter
and divisibility steps, the finite square correction, the conditional prefix-to-BV
and prefix-to-prime assembly, and the finite change of variables in the Dickman
argument. The analytic prefix estimates and the Dickman limit are theorem inputs
where indicated. The manuscript proves these using its stated analytic sources.

Lean 4.36.0 and mathlib v4.36.0. The core assembly adapts the Abel, variation,
and Chebyshev lemmas from the local `ReflectedPrimeMoebius.lean` certificate.
-/

namespace RoughPrimeParity

/-! ## Parameters, roughness, and square support -/

open ArithmeticFunction

/-- The internal parameter in the stretched-exponential window. -/
noncomputable def windowE (ε : ℝ) : ℝ := min (ε / 4) (1 / 10)

theorem windowE_pos {ε : ℝ} (hε : 0 < ε) : 0 < windowE ε :=
  lt_min (by linarith) (by norm_num)

theorem windowE_le_quarter (ε : ℝ) : windowE ε ≤ ε / 4 := min_le_left _ _

theorem stretched_exception_gap {ε : ℝ} (hε : 0 < ε) :
    11 * ε / 16 ≤ ε - 5 * windowE ε / 4 ∧ 0 < ε - 5 * windowE ε / 4 := by
  have he := windowE_le_quarter ε
  constructor <;> linarith

/-- Parameter inequalities for the stretched cutoff, including both history budgets. -/
theorem stretched_parameter_budget {α₀ ε : ℝ} (hα₀ : 0 < α₀) (hε : 0 < ε)
    (hεgap : ε < 1 / 2 - α₀) :
    let e := windowE ε
    let α := α₀ + e / 4
    let ι := e / 4
    let β := 1 / 2 - e
    let ϱ := 1 / 2 - e / 2
    let ζ := (1 + β) / 2
    let γ := β - α
    0 < ι ∧ 0 < α ∧ α₀ < α ∧ α < β ∧ β < ζ ∧ ζ < 1 ∧
      γ = 1 / 2 - α₀ - 5 * e / 4 ∧ 1 / 2 - α₀ - ε < γ ∧
      β + ι < ϱ ∧ ϱ + β + ι < 1 := by
  have he := windowE_pos hε
  have heε := windowE_le_quarter ε
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem stretched_cutoff_lt_mode_start {L α₀ ε : ℝ} (hL : 1 < L) (hε : 0 < ε) :
    Real.exp (L ^ α₀) < Real.exp (L ^ (α₀ + windowE ε / 4)) := by
  apply Real.exp_lt_exp.mpr
  apply Real.rpow_lt_rpow_of_exponent_lt hL
  linarith [windowE_pos hε]

/-- A positive integer is rough at a real cutoff `y` if each prime divisor is greater than `y`. -/
def IsRough (y : ℝ) (n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ p : ℕ, p.Prime → (p : ℝ) ≤ y → ¬ p ∣ n

theorem isRough_one (y : ℝ) : IsRough y 1 :=
  ⟨one_ne_zero, fun _ hp _ ↦ hp.not_dvd_one⟩

theorem isRough_at_one (n : ℕ) : IsRough 1 n ↔ n ≠ 0 := by
  refine ⟨fun h ↦ h.1, fun hn ↦ ⟨hn, ?_⟩⟩
  intro p hp hpy
  have hp' : p ≤ 1 := by exact_mod_cast hpy
  have hp₂ := hp.two_le
  omega

theorem isRough_mul (y : ℝ) (m n : ℕ) : IsRough y (m * n) ↔ IsRough y m ∧ IsRough y n := by
  constructor
  · rintro ⟨hmn, h⟩
    refine ⟨⟨left_ne_zero_of_mul hmn, ?_⟩, ⟨right_ne_zero_of_mul hmn, ?_⟩⟩
    · exact fun p hp hpy hpm ↦ h p hp hpy (hp.dvd_mul.mpr (Or.inl hpm))
    · exact fun p hp hpy hpn ↦ h p hp hpy (hp.dvd_mul.mpr (Or.inr hpn))
  · rintro ⟨⟨hm, hmR⟩, ⟨hn, hnR⟩⟩
    exact ⟨mul_ne_zero hm hn, fun p hp hpy ↦ hp.not_dvd_mul (hmR p hp hpy) (hnR p hp hpy)⟩

/-- The Type II mask can be moved from a product to its cofactor. -/
theorem isRough_mul_label_iff {y : ℝ} {a q₀ : ℕ} (ha : a ≠ 0)
    (hlabel : ∀ p : ℕ, p.Prime → p ∣ a → y < (p : ℝ)) :
    IsRough y (a * q₀) ↔ IsRough y q₀ := by
  have haR : IsRough y a := ⟨ha, fun p hp hpy hpa ↦ (not_lt_of_ge hpy) (hlabel p hp hpa)⟩
  simp only [isRough_mul, haR, true_and]

/-- At a nonnegative real cutoff, the natural prime bound can equivalently use its floor. -/
theorem isRough_floor {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    IsRough y n ↔ n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ≤ ⌊y⌋₊ → ¬ p ∣ n := by
  simp only [IsRough, Nat.le_floor_iff hy]

/-- Primes dividing `N` are redundant in the roughness test on the exact unit slice. -/
theorem isRough_on_unit_slice {y : ℝ} {V N : ℕ} (hcop : Nat.Coprime V N) :
    IsRough y V ↔
      V ≠ 0 ∧ ∀ p : ℕ, p.Prime → (p : ℝ) ≤ y → ¬ p ∣ N → ¬ p ∣ V := by
  constructor
  · exact fun ⟨hV, h⟩ ↦ ⟨hV, fun p hp hpy _ ↦ h p hp hpy⟩
  · rintro ⟨hV, h⟩
    refine ⟨hV, fun p hp hpy hpV ↦ h p hp hpy ?_ hpV⟩
    intro hpN
    have hpG := Nat.dvd_gcd hpV hpN
    exact hp.not_dvd_one ((show Nat.gcd V N = 1 from hcop) ▸ hpG)

/-- With the corrected Type I prime set, every solvable expanded congruence is coprime. -/
theorem coprime_typeI_divisors {d d₀ dV h V N : ℕ} (hd₀ : d₀ ∣ h) (hdV : dV ∣ V)
    (hN : d * h + V = N) (havoids : ∀ p : ℕ, p.Prime → p ∣ dV → ¬ p ∣ N) :
    Nat.Coprime (d * d₀) dV := by
  by_contra hcop
  obtain ⟨p, hp, hpleft, hpright⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
  have hpU := dvd_trans hpleft (mul_dvd_mul_left d hd₀)
  have hpV := dvd_trans hpright hdV
  exact havoids p hp hpright (hN ▸ dvd_add hpU hpV)

theorem moebius_eq_liouville_of_squarefree {n : ℕ} (hn : n ≠ 0)
    (hnSq : Squarefree n) : moebius n = liouville n := by
  rw [moebius_apply_of_squarefree hnSq, liouville_apply hn]

/-- On the rough support, differences between the signs are exactly the large prime squares. -/
theorem moebius_ne_liouville_iff_rough_prime_square {y : ℝ} {n : ℕ} (hn : IsRough y n) :
    moebius n ≠ liouville n ↔ ∃ p : ℕ, p.Prime ∧ y < (p : ℝ) ∧ p ^ 2 ∣ n := by
  constructor
  · intro hneq
    by_contra h
    apply hneq
    apply moebius_eq_liouville_of_squarefree hn.1
    refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpSq ↦ h ?_
    have hpDvd : p ∣ n := dvd_trans (dvd_mul_right p p) hpSq
    exact ⟨p, hp, lt_of_not_ge (fun hpy ↦ hn.2 p hp hpy hpDvd), by simpa only [pow_two]⟩
  · rintro ⟨p, hp, _, hpSq⟩
    have hnSq : ¬ Squarefree n := fun h ↦ Nat.squarefree_iff_prime_squarefree.mp h p hp
      (by simpa only [pow_two] using hpSq)
    rw [moebius_eq_zero_of_not_squarefree hnSq]
    exact Ne.symm (liouville_ne_zero hn.1)

theorem abs_liouville_le_one (n : ℕ) : |liouville n| ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [liouville_apply hn, abs_pow]

theorem abs_moebius_sub_liouville_le_one (n : ℕ) : |moebius n - liouville n| ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  by_cases hSq : Squarefree n
  · simp [moebius_eq_liouville_of_squarefree hn hSq]
  · simpa [moebius_eq_zero_of_not_squarefree hSq] using abs_liouville_le_one n


end RoughPrimeParity

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
open Finset

namespace RoughPrimeParity

/-- An explicit constant for absorbing the exceptional log-log factor at any positive gap. -/
noncomputable def paddingConstant (gap : ℝ) (j : ℕ) : ℝ :=
  let t := gap / (2 * ((j : ℝ) + 1))
  (1 + (1 / t) ^ 2) ^ j

theorem paddingConstant_nonneg (gap : ℝ) (j : ℕ) : 0 ≤ paddingConstant gap j := by
  unfold paddingConstant
  positivity

theorem loglog_power_absorption {L gap : ℝ} (hL : 1 ≤ L) (hgap : 0 < gap) (j : ℕ) :
    (1 + (Real.log L) ^ 2) ^ j ≤ paddingConstant gap j * L ^ gap := by
  let t : ℝ := gap / (2 * ((j : ℝ) + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hL2 : 1 ≤ L ^ (2 * t) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL (show (0 : ℝ) ≤ 2 * t by positivity)
  have hlog : Real.log L ≤ L ^ t * (1 / t) := by
    simpa only [div_eq_mul_inv, one_mul] using Real.log_le_rpow_div hLpos.le ht
  have hsq : (Real.log L) ^ 2 ≤ L ^ (2 * t) * (1 / t) ^ 2 := by
    calc
      _ ≤ (L ^ t * (1 / t)) ^ 2 := pow_le_pow_left₀ (Real.log_nonneg hL) hlog _
      _ = _ := by
        rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul hLpos.le, mul_comm t]
  have hbase : 1 + (Real.log L) ^ 2 ≤ (1 + (1 / t) ^ 2) * L ^ (2 * t) := by
    calc
      _ ≤ L ^ (2 * t) + L ^ (2 * t) * (1 / t) ^ 2 := add_le_add hL2 hsq
      _ = _ := by ring
  have hexponent : 2 * t * (j : ℝ) ≤ gap := by
    dsimp [t]
    rw [show 2 * (gap / (2 * ((j : ℝ) + 1))) * (j : ℝ) =
      gap * (j : ℝ) / ((j : ℝ) + 1) by field_simp]
    exact (div_le_iff₀ (by positivity : 0 < (j : ℝ) + 1)).mpr (by nlinarith)
  calc
    _ ≤ ((1 + (1 / t) ^ 2) * L ^ (2 * t)) ^ j := pow_le_pow_left₀ (by positivity) hbase _
    _ = paddingConstant gap j * L ^ (2 * t * (j : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (L ^ (2 * t)) j, ← Real.rpow_mul hLpos.le]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL hexponent) (paddingConstant_nonneg gap j)

noncomputable def reflectedCoefficient (F : ℕ → ℕ → ℂ) (N a : ℕ) : ℂ :=
  (Λ a : ℂ) * F N (N - a)

/-- This sum includes the zero index for Abel summation. Its zero-index summand vanishes. -/
noncomputable def weightedReflectedSum (F : ℕ → ℕ → ℂ) (N : ℕ) (w : ℝ → ℂ) : ℂ :=
  ∑ a ∈ range N, reflectedCoefficient F N a * w ((a : ℝ) / N)

theorem weightedReflectedSum_eq_Ico (F : ℕ → ℕ → ℂ) (N : ℕ) (w : ℝ → ℂ) :
    weightedReflectedSum F N w =
      ∑ a ∈ Ico 1 N, (Λ a : ℂ) * F N (N - a) * w ((a : ℝ) / N) := by
  by_cases hN : N = 0
  · simp [hN, weightedReflectedSum]
  have hr : range N = insert 0 (Ico 1 N) := by
    ext a
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  rw [weightedReflectedSum, hr, sum_insert (by simp)]
  simp [reflectedCoefficient]

/-- A prefix-sum bound times the sampled sup norm and variation bounds the weighted sum. -/
theorem discrete_abel_norm_bound (f w : ℕ → ℂ) (N : ℕ) {B A V : ℝ}
    (hB : 0 ≤ B)
    (hprefix : ∀ n ≤ N, ‖∑ a ∈ range n, f a‖ ≤ B)
    (hA : ‖w (N - 1)‖ ≤ A)
    (hV : ∑ a ∈ range (N - 1), ‖w (a + 1) - w a‖ ≤ V) :
    ‖∑ a ∈ range N, f a * w a‖ ≤ (A + V) * B := by
  simp_rw [← smul_eq_mul]
  rw [Finset.sum_range_by_parts' f w N]
  calc
    _ ≤ ‖(∑ a ∈ range N, f a) • w (N - 1)‖ +
        ‖∑ a ∈ range (N - 1), (∑ i ∈ range (a + 1), f i) • (w (a + 1) - w a)‖ :=
      norm_sub_le _ _
    _ ≤ A * B +
        ∑ a ∈ range (N - 1), (‖w (a + 1) - w a‖ * B) := by
      apply add_le_add
      · rw [norm_smul, mul_comm]
        exact mul_le_mul hA (hprefix N le_rfl) (norm_nonneg _) (le_trans (norm_nonneg _) hA)
      · refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_left (hprefix (a + 1) (by
          have := mem_range.mp ha
          omega)) (norm_nonneg _)
    _ = A * B + (∑ a ∈ range (N - 1), ‖w (a + 1) - w a‖) * B := by rw [sum_mul]
    _ ≤ A * B + V * B := add_le_add le_rfl (mul_le_mul_of_nonneg_right hV hB)
    _ = _ := by ring

theorem log_N_ge_one {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log (N : ℝ) := by
  apply (Real.le_log_iff_exp_le (by positivity : 0 < (N : ℝ))).mpr
  exact Real.exp_one_lt_three.le.trans (by exact_mod_cast hN)

private theorem log_cube_le {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 3 ≤ 27 * x := by
  have hlog := Real.log_le_rpow_div (zero_le_one.trans hx) (by norm_num : (0 : ℝ) < 1 / 3)
  calc
    _ ≤ (x ^ (1 / 3 : ℝ) / (1 / 3)) ^ 3 :=
      pow_le_pow_left₀ (Real.log_nonneg hx) hlog _
    _ = _ := by
      rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 3,
        ← Real.rpow_mul (zero_le_one.trans hx)]
      norm_num
      ring

/-- The analytic contributions after the unit and endpoint reductions. -/
structure PrefixPieces where
  typical : ℕ → ℕ → ℂ
  exceptional : ℕ → ℕ → ℂ
  endpoint : ℕ → ℕ → ℂ
  nonunit : ℕ → ℕ → ℂ
  roughDeletion : ℕ → ℕ → ℂ
  squareTransfer : ℕ → ℕ → ℂ

/-- Analytic input for all prefixes, with constants fixed before the choice of \(N\) or the weight. -/
structure PrefixEstimates (F : ℕ → ℕ → ℂ) (P : PrefixPieces) (ε S : ℝ) (j : ℕ)
    (Kt Ke Kb Kg Kr Ks : ℝ) : Prop where
  typical_nonneg : 0 ≤ Kt
  exceptional_nonneg : 0 ≤ Ke
  endpoint_nonneg : 0 ≤ Kb
  nonunit_nonneg : 0 ≤ Kg
  rough_nonneg : 0 ≤ Kr
  square_nonneg : 0 ≤ Ks
  split : ∀ N ≥ 3, ∀ n ≤ N, (∑ a ∈ range n, reflectedCoefficient F N a) =
    P.typical N n + P.exceptional N n + P.endpoint N n + P.nonunit N n + P.roughDeletion N n +
       P.squareTransfer N n
  typical_bound : ∀ N ≥ 3, ∀ n ≤ N,
    ‖P.typical N n‖ ≤ Kt * (N : ℝ) * Real.log N ^ (-S)
  exceptional_bound : ∀ N ≥ 3, ∀ n ≤ N,
    ‖P.exceptional N n‖ ≤ Ke * (N : ℝ) * Real.log N ^ (-(1 / 2 - 5 * windowE ε / 4)) *
      (1 + (Real.log (Real.log N)) ^ 2) ^ j
  endpoint_bound : ∀ N ≥ 3, ∀ n ≤ N,
    ‖P.endpoint N n‖ ≤ Kb * ((N : ℝ) / Real.log N)
  nonunit_bound : ∀ N ≥ 3, ∀ n ≤ N, ‖P.nonunit N n‖ ≤ Kg * (Real.log N) ^ 2
  rough_bound : ∀ N ≥ 3, ∀ n ≤ N,
    ‖P.roughDeletion N n‖ ≤ Kr * (N : ℝ) * Real.log N ^ (-S)
  square_bound : ∀ N ≥ 3, ∀ n ≤ N,
    ‖P.squareTransfer N n‖ ≤ Ks * (N : ℝ) * Real.log N ^ (-S)

noncomputable def assemblyConstant (ε : ℝ) (j : ℕ) (Kt Ke Kb Kg Kr Ks : ℝ) : ℝ :=
  Kt + Ke * paddingConstant (ε - 5 * windowE ε / 4) j + Kb + 27 * Kg + Kr + Ks

theorem assemblyConstant_nonneg {F : ℕ → ℕ → ℂ} {P : PrefixPieces}
    {ε S : ℝ} {j : ℕ} {Kt Ke Kb Kg Kr Ks : ℝ}
    (I : PrefixEstimates F P ε S j Kt Ke Kb Kg Kr Ks) :
    0 ≤ assemblyConstant ε j Kt Ke Kb Kg Kr Ks := by
  unfold assemblyConstant
  positivity [I.typical_nonneg, I.exceptional_nonneg, I.endpoint_nonneg, I.nonunit_nonneg,
    I.rough_nonneg, I.square_nonneg, paddingConstant_nonneg (ε - 5 * windowE ε / 4) j]

theorem assembled_reflected_prefix_bound {F : ℕ → ℕ → ℂ} {P : PrefixPieces} {ε S : ℝ} {j : ℕ}
    {Kt Ke Kb Kg Kr Ks : ℝ} (I : PrefixEstimates F P ε S j Kt Ke Kb Kg Kr Ks)
    (hε : 0 < ε) (hεhalf : ε < 1 / 2) (hS : 1 ≤ S) {N n : ℕ} (hN : 3 ≤ N) (hn : n ≤ N) :
    ‖∑ a ∈ range n, reflectedCoefficient F N a‖ ≤
      assemblyConstant ε j Kt Ke Kb Kg Kr Ks * (N : ℝ) * Real.log N ^ (-(1 / 2 : ℝ) + ε) := by
  let L := Real.log (N : ℝ)
  let E : ℝ := -(1 / 2 : ℝ) + ε
  let γ : ℝ := ε - 5 * windowE ε / 4
  have hL : 1 ≤ L := log_N_ge_one hN
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hγ : 0 < γ := by
    dsimp [γ]
    linarith [show windowE ε ≤ ε / 4 from min_le_left _ _]
  have hpoly := loglog_power_absorption hL hγ j
  have hfast : L ^ (-S) ≤ L ^ E := Real.rpow_le_rpow_of_exponent_le hL (by dsimp [E]; linarith)
  have hslow : L ^ (-1 : ℝ) ≤ L ^ E :=
    Real.rpow_le_rpow_of_exponent_le hL (by dsimp [E]; linarith)
  have hbase : (N : ℝ) / L ≤ (N : ℝ) * L ^ E := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left hslow (Nat.cast_nonneg _)
  have hsmall : L ^ 2 ≤ 27 * (N : ℝ) / L := by
    apply (le_div_iff₀ hLpos).mpr
    simpa only [pow_succ] using log_cube_le (Nat.one_le_cast.mpr (show 1 ≤ N by omega) :
      (1 : ℝ) ≤ N)
  have ht : ‖P.typical N n‖ ≤ Kt * (N : ℝ) * L ^ E := (I.typical_bound N hN n hn).trans
    (mul_le_mul_of_nonneg_left hfast (mul_nonneg I.typical_nonneg (Nat.cast_nonneg _)))
  have he : ‖P.exceptional N n‖ ≤ Ke * paddingConstant γ j * (N : ℝ) * L ^ E := by
    refine (I.exceptional_bound N hN n hn).trans ?_
    change Ke * (N : ℝ) * L ^ (-(1 / 2 - 5 * windowE ε / 4)) * _ ≤ _
    refine (mul_le_mul_of_nonneg_left hpoly (by positivity [I.exceptional_nonneg])).trans_eq ?_
    rw [show E = -(1 / 2 - 5 * windowE ε / 4) + γ by dsimp [E, γ]; ring,
      Real.rpow_add hLpos]
    ring
  have hb : ‖P.endpoint N n‖ ≤ Kb * (N : ℝ) * L ^ E := (I.endpoint_bound N hN n hn).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbase I.endpoint_nonneg)
  have hg : ‖P.nonunit N n‖ ≤ (27 * Kg) * (N : ℝ) * L ^ E := by
    calc
      _ ≤ Kg * L ^ 2 := I.nonunit_bound N hN n hn
      _ ≤ Kg * (27 * (N : ℝ) / L) := mul_le_mul_of_nonneg_left hsmall I.nonunit_nonneg
      _ = (27 * Kg) * ((N : ℝ) / L) := by ring
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbase (by positivity [I.nonunit_nonneg] :
          0 ≤ 27 * Kg)
  have hr : ‖P.roughDeletion N n‖ ≤ Kr * (N : ℝ) * L ^ E := (I.rough_bound N hN n hn).trans
    (mul_le_mul_of_nonneg_left hfast (mul_nonneg I.rough_nonneg (Nat.cast_nonneg _)))
  have hs : ‖P.squareTransfer N n‖ ≤ Ks * (N : ℝ) * L ^ E := (I.square_bound N hN n hn).trans
    (mul_le_mul_of_nonneg_left hfast (mul_nonneg I.square_nonneg (Nat.cast_nonneg _)))
  rw [I.split N hN n hn]
  calc
    _ ≤ ‖P.typical N n‖ + ‖P.exceptional N n‖ + ‖P.endpoint N n‖ + ‖P.nonunit N n‖ +
        ‖P.roughDeletion N n‖ + ‖P.squareTransfer N n‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact norm_add_le _ _
    _ ≤ _ := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ht he) hb) hg) hr) hs).trans_eq
      (by change _ = assemblyConstant ε j Kt Ke Kb Kg Kr Ks * (N : ℝ) * L ^ E
          unfold assemblyConstant
          dsimp only [γ]
          ring)

/-- From uniform prefix estimates to the claimed weighted sum. The two weight hypotheses
are the precise sampled consequences of a sup norm bound and a total variation bound. -/
theorem conditional_weighted_reflected_bound {F : ℕ → ℕ → ℂ} {P : PrefixPieces} {ε S : ℝ} {j : ℕ}
    {Kt Ke Kb Kg Kr Ks : ℝ} (I : PrefixEstimates F P ε S j Kt Ke Kb Kg Kr Ks)
    (hε : 0 < ε) (hεhalf : ε < 1 / 2) (hS : 1 ≤ S) {N : ℕ} (hN : 3 ≤ N)
    (w : ℝ → ℂ) {A V : ℝ}
    (hA : ‖w (((N - 1 : ℕ) : ℝ) / N)‖ ≤ A)
    (hV : ∑ a ∈ range (N - 1),
      ‖w (((a + 1 : ℕ) : ℝ) / N) - w ((a : ℝ) / N)‖ ≤ V) :
    ‖weightedReflectedSum F N w‖ ≤
      assemblyConstant ε j Kt Ke Kb Kg Kr Ks * (A + V) * (N : ℝ) *
        Real.log N ^ (-(1 / 2 : ℝ) + ε) := by
  have hB : 0 ≤ assemblyConstant ε j Kt Ke Kb Kg Kr Ks * (N : ℝ) *
      Real.log N ^ (-(1 / 2 : ℝ) + ε) := by
    have hlog : 0 ≤ Real.log (N : ℝ) := zero_le_one.trans (log_N_ge_one hN)
    positivity [assemblyConstant_nonneg I]
  exact (discrete_abel_norm_bound (reflectedCoefficient F N) (fun a => w ((a : ℝ) / N))
    N hB (fun _ hn => assembled_reflected_prefix_bound I hε hεhalf hS hN hn) hA hV).trans_eq
      (by ring)


/-- Prime sum over \(p<N\), regarded as a complex number to match the weighted sum. -/
noncomputable def reflectedPrimeSum (F : ℕ → ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ p ∈ (range N).filter Nat.Prime, F N (N - p)

noncomputable def primeLogCorrection (N : ℕ) : ℝ :=
  ∑ p ∈ (range N).filter Nat.Prime, (Real.log N - Real.log p)

noncomputable def nonprimeMangoldtMass (N : ℕ) : ℝ :=
  ∑ a ∈ (range N).filter (fun a => ¬ a.Prime), Λ a


/-- Remove the factors \(\log p\) and all higher prime powers with explicit scalar errors. -/
theorem reflected_log_removal (F : ℕ → ℕ → ℂ) (N : ℕ)
    (hF : ∀ v, ‖F N v‖ ≤ 1) :
    ‖weightedReflectedSum F N (fun _ => 1) - (Real.log N : ℂ) * reflectedPrimeSum F N‖ ≤
      primeLogCorrection N + nonprimeMangoldtMass N := by
  let P := (range N).filter Nat.Prime
  let Q := (range N).filter (fun a => ¬ a.Prime)
  let L := Real.log (N : ℝ)
  have hsplit : (∑ a ∈ range N, reflectedCoefficient F N a) =
      (∑ a ∈ P, reflectedCoefficient F N a) + ∑ a ∈ Q, reflectedCoefficient F N a :=
    (sum_filter_add_sum_filter_not (range N) Nat.Prime (reflectedCoefficient F N)).symm
  have hweighted : weightedReflectedSum F N (fun _ => 1) =
      ∑ a ∈ range N, reflectedCoefficient F N a := by simp [weightedReflectedSum]
  have hP : (∑ a ∈ P, reflectedCoefficient F N a) -
      (L : ℂ) * reflectedPrimeSum F N =
      ∑ a ∈ P, ((Real.log a - L : ℝ) : ℂ) * F N (N - a) := by
    change _ - _ * (∑ a ∈ P, F N (N - a)) = _
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a ha => ?_
    rw [reflectedCoefficient, ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp ha).2,
      Complex.ofReal_sub, sub_mul]
  rw [hweighted, hsplit, add_sub_right_comm, hP]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro a ha
    have hprime := (mem_filter.mp ha).2
    have halt := mem_range.mp (mem_filter.mp ha).1
    have hlog : Real.log (a : ℝ) ≤ L := Real.log_le_log
      (Nat.cast_pos.mpr hprime.pos) (by exact_mod_cast halt.le)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hlog), neg_sub]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hlog) (hF _)
  · apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro a _
    rw [reflectedCoefficient, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hF _)

private theorem log_sq_le_sixteen_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 16 * Real.sqrt x := by
  have hlog := Real.log_le_rpow_div (zero_le_one.trans hx) (by norm_num : (0 : ℝ) < 1 / 4)
  calc
    _ ≤ (x ^ (1 / 4 : ℝ) / (1 / 4)) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg hx) hlog _
    _ = _ := by
      rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 2,
        ← Real.rpow_mul (zero_le_one.trans hx), Real.sqrt_eq_rpow]
      norm_num
      ring

theorem nonprimeMangoldtMass_le {N : ℕ} (hN : 3 ≤ N) :
    nonprimeMangoldtMass N ≤ 32 * ((N : ℝ) / Real.log N) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le (log_N_ge_one hN)
  have hsubset : (range N).filter (fun a => ¬ a.Prime) ⊆
      (Ioc 0 N).filter (fun a => ¬ a.Prime) ∪ {0} := by
    intro a ha
    have ⟨hlt, hnotprime⟩ := mem_filter.mp ha
    have halt := mem_range.mp hlt
    by_cases h0 : a = 0
    · simp [h0]
    · simp only [mem_union, mem_filter, mem_Ioc, mem_singleton]
      exact Or.inl ⟨⟨by omega, halt.le⟩, hnotprime⟩
  have h0 : 0 ∉ (Ioc 0 N).filter (fun a => ¬ a.Prime) := by simp
  have hmass : nonprimeMangoldtMass N ≤ ∑ a ∈ (Ioc 0 N).filter (fun a => ¬ a.Prime), Λ a := by
    unfold nonprimeMangoldtMass
    refine (sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ =>
      ArithmeticFunction.vonMangoldt_nonneg)).trans_eq ?_
    rw [union_singleton, sum_insert h0]
    simp
  have hidentity := Chebyshev.psi_sub_theta_eq_sum_not_prime (N : ℝ)
  rw [Nat.floor_natCast] at hidentity
  refine hmass.trans (hidentity.ge.trans ?_)
  refine (Chebyshev.psi_sub_theta_le hN1).trans ?_
  have hsq := log_sq_le_sixteen_sqrt hN1
  calc
    2 * Real.sqrt (N : ℝ) * Real.log N
      ≤ 32 * (N : ℝ) / Real.log N := by
        apply (le_div_iff₀ hlog).mpr
        calc
          _ = 2 * Real.sqrt (N : ℝ) * (Real.log N) ^ 2 := by ring
          _ ≤ 2 * Real.sqrt (N : ℝ) * (16 * Real.sqrt (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = _ := by
            rw [show (2 * Real.sqrt (N : ℝ)) * (16 * Real.sqrt (N : ℝ)) =
              32 * (Real.sqrt (N : ℝ)) ^ 2 by ring, Real.sq_sqrt (Nat.cast_nonneg _)]
    _ = _ := by ring

theorem primeCounting_normalization {N : ℕ} (hN : 3 ≤ N) :
    (N : ℝ) / Real.log N ≤ 3 * (Nat.primeCounting N : ℝ) := by
  have hlog := log_N_ge_one hN
  have hlogpos : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hlog
  by_cases hN4 : 4 ≤ N
  · have hp := Chebyshev.pi_ge_of_four_le hN4
    have hlog2 : (1 : ℝ) ≤ 3 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdiv : 0 ≤ (N : ℝ) / Real.log N := div_nonneg (Nat.cast_nonneg _) hlogpos.le
    calc
      _ = 1 * ((N : ℝ) / Real.log N) := (one_mul _).symm
      _ ≤ (3 * Real.log 2) * ((N : ℝ) / Real.log N) := mul_le_mul_of_nonneg_right hlog2 hdiv
      _ = 3 * ((N : ℝ) * Real.log 2 / Real.log N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by norm_num)
  · have heq : N = 3 := by omega
    subst N
    have hc : Nat.primeCounting 3 = 2 := by decide
    rw [hc]
    refine (div_le_self (by norm_num : (0 : ℝ) ≤ 3) hlog).trans ?_
    norm_num

/-- Prime-only consequence of the prefix certificates. The scalar log-correction
bound is the elementary estimate obtained by integrating \(\pi(t)/t\). -/
theorem conditional_unweighted_reflected_prime_bound {F : ℕ → ℕ → ℂ} {P : PrefixPieces} {ε S : ℝ} {j : ℕ}
    {Kt Ke Kb Kg Kr Ks Klog : ℝ} (I : PrefixEstimates F P ε S j Kt Ke Kb Kg Kr Ks)
    (hε : 0 < ε) (hεhalf : ε < 1 / 2) (hS : 1 ≤ S)
    (hF : ∀ N v, ‖F N v‖ ≤ 1)
    (hKlog : 0 ≤ Klog)
    (hlogCorrection : ∀ N ≥ 3, primeLogCorrection N ≤ Klog * ((N : ℝ) / Real.log N))
    {N : ℕ} (hN : 3 ≤ N) :
    ‖reflectedPrimeSum F N‖ ≤
      3 * (assemblyConstant ε j Kt Ke Kb Kg Kr Ks + Klog + 32) *
        (Nat.primeCounting N : ℝ) * Real.log N ^ (-(1 / 2 : ℝ) + ε) := by
  let L := Real.log (N : ℝ)
  let E : ℝ := -(1 / 2 : ℝ) + ε
  let C := assemblyConstant ε j Kt Ke Kb Kg Kr Ks
  let K := Klog + 32
  have hL : 1 ≤ L := log_N_ge_one hN
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hC : 0 ≤ C := assemblyConstant_nonneg I
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hweighted : ‖weightedReflectedSum F N (fun _ => 1)‖ ≤ C * (N : ℝ) * L ^ E := by
    simpa [weightedReflectedSum, C, L, E] using assembled_reflected_prefix_bound I hε hεhalf hS hN
      (show N ≤ N from le_rfl)
  have hremove : ‖weightedReflectedSum F N (fun _ => 1) - (L : ℂ) * reflectedPrimeSum F N‖
      ≤ K * ((N : ℝ) / L) := by
    refine (reflected_log_removal F N (hF N)).trans ?_
    calc
      _ ≤ Klog * ((N : ℝ) / L) + 32 * ((N : ℝ) / L) :=
        add_le_add (hlogCorrection N hN) (nonprimeMangoldtMass_le hN)
      _ = _ := by dsimp [K]; ring
  have hconvert : L * ‖reflectedPrimeSum F N‖ ≤
      C * (N : ℝ) * L ^ E + K * ((N : ℝ) / L) := by
    have heq :
        (L : ℂ) * reflectedPrimeSum F N =
          weightedReflectedSum F N (fun _ => 1) -
            (weightedReflectedSum F N (fun _ => 1) - (L : ℂ) * reflectedPrimeSum F N) := by ring
    calc
      _ = ‖(L : ℂ) * reflectedPrimeSum F N‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hLpos.le]
      _ ≤ _ := by rw [heq]; exact (norm_sub_le _ _).trans (add_le_add hweighted hremove)
  have hfast : L ^ (-1 : ℝ) ≤ L ^ E :=
    Real.rpow_le_rpow_of_exponent_le hL (by dsimp [E]; linarith)
  have hmass : (N : ℝ) / L ≤ (N : ℝ) * L ^ E := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left hfast (Nat.cast_nonneg _)
  have hcount := primeCounting_normalization hN
  have hstep : L * ‖reflectedPrimeSum F N‖ ≤ (C + K) * (N : ℝ) * L ^ E := by
    calc
      _ ≤ _ := hconvert
      _ ≤ C * (N : ℝ) * L ^ E + K * ((N : ℝ) * L ^ E) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hmass hK)
      _ = _ := by ring
  have hscale : 0 ≤ (C + K) * L ^ E := mul_nonneg (add_nonneg hC hK) (Real.rpow_nonneg hLpos.le _)
  calc
    _ ≤ ((C + K) * (N : ℝ) * L ^ E) / L := (le_div_iff₀ hLpos).mpr (by
      simpa only [mul_comm (‖reflectedPrimeSum F N‖) L] using hstep)
    _ = ((C + K) * L ^ E) * ((N : ℝ) / L) := by ring
    _ ≤ ((C + K) * L ^ E) * (3 * (Nat.primeCounting N : ℝ)) :=
      mul_le_mul_of_nonneg_left hcount hscale
    _ = _ := by dsimp [C, K, L, E]; ring


/-- The pointwise supremum norm on the closed interval, including its endpoints. -/
noncomputable def bvSupNorm (w : ℝ → ℂ) : ℝ :=
  ⨆ x : Set.Icc (0 : ℝ) 1, ‖w x‖

private theorem gridPoint_mem_unit_interval {N a : ℕ} (hN : 0 < N) (ha : a ≤ N) :
    (a : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  exact ⟨div_nonneg (Nat.cast_nonneg _) hNR.le,
    (div_le_one hNR).mpr (by exact_mod_cast ha)⟩

theorem norm_le_bvSupNorm {w : ℝ → ℂ} (hw : BoundedVariationOn w (Set.Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : ‖w x‖ ≤ bvSupNorm w := by
  unfold bvSupNorm
  refine le_ciSup (f := fun y : Set.Icc (0 : ℝ) 1 => ‖w (y : ℝ)‖) ?_ ⟨x, hx⟩
  refine ⟨‖w 0‖ + (eVariationOn w (Set.Icc (0 : ℝ) 1)).toReal, ?_⟩
  rintro _ ⟨⟨y, hy⟩, rfl⟩
  have hz : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  change ‖w y‖ ≤ _
  calc
    _ = ‖w 0 + (w y - w 0)‖ := by rw [add_comm, sub_add_cancel]
    _ ≤ ‖w 0‖ + ‖w y - w 0‖ := norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl (by simpa only [dist_eq_norm] using hw.dist_le hy hz)

theorem gridVariation_le {w : ℝ → ℂ} (hw : BoundedVariationOn w (Set.Icc (0 : ℝ) 1))
    {N : ℕ} (hN : 0 < N) :
    (∑ a ∈ Finset.range (N - 1),
      ‖w (((a + 1 : ℕ) : ℝ) / N) - w ((a : ℝ) / N)‖) ≤
      (eVariationOn w (Set.Icc (0 : ℝ) 1)).toReal := by
  let u (a : ℕ) := (a : ℝ) / N
  have hu : Monotone u := fun _ _ hab =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (Nat.cast_nonneg _)
  have humem : ∀ a ≤ N - 1, u a ∈ Set.Icc (0 : ℝ) 1 :=
    fun a ha => gridPoint_mem_unit_interval hN (ha.trans (Nat.sub_le _ _))
  have he := eVariationOn.sum_le_of_monotoneOn_Iic (f := w) (hu.monotoneOn _) humem
  have hr := ENNReal.toReal_mono hw he
  rw [ENNReal.toReal_sum (fun _ _ => edist_ne_top _ _)] at hr
  simpa only [← dist_edist, dist_eq_norm, u] using hr

/-- Uniform conditional assembly stated with the actual sup norm and Mathlib total variation. -/
theorem conditional_BV_reflected_bound {F : ℕ → ℕ → ℂ} {P : PrefixPieces} {ε S : ℝ} {j : ℕ}
    {Kt Ke Kb Kg Kr Ks : ℝ} (I : PrefixEstimates F P ε S j Kt Ke Kb Kg Kr Ks)
    (hε : 0 < ε) (hεhalf : ε < 1 / 2) (hS : 1 ≤ S) {N : ℕ} (hN : 3 ≤ N)
    {w : ℝ → ℂ} (hw : BoundedVariationOn w (Set.Icc (0 : ℝ) 1)) :
    ‖weightedReflectedSum F N w‖ ≤ assemblyConstant ε j Kt Ke Kb Kg Kr Ks *
      (bvSupNorm w + (eVariationOn w (Set.Icc (0 : ℝ) 1)).toReal) *
      (N : ℝ) * Real.log N ^ (-(1 / 2 : ℝ) + ε) :=
  conditional_weighted_reflected_bound I hε hεhalf hS hN w
    (norm_le_bvSupNorm hw (gridPoint_mem_unit_interval (by omega) (Nat.sub_le _ _)))
    (gridVariation_le hw (by omega))


open Finset MeasureTheory

private theorem sqrt_le_two_div_log {x : ℝ} (hx : 1 < x) :
    Real.sqrt x ≤ 2 * x / Real.log x := by
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx0)
  rw [Real.log_sqrt hx0.le] at hlog
  apply (le_div_iff₀ (Real.log_pos hx)).mpr
  calc
    Real.sqrt x * Real.log x ≤ Real.sqrt x * (2 * Real.sqrt x) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    _ = 2 * x := by rw [show Real.sqrt x * (2 * Real.sqrt x) = 2 * (Real.sqrt x)^2 by ring,
      Real.sq_sqrt hx0.le]

private theorem nat_prime_count_le_self (n : ℕ) : Nat.primeCounting n ≤ n := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
  exact (Finset.card_filter_le _ _).trans (by simp)

private theorem pi_div_le_one {x : ℝ} (hx : 0 < x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) / x ≤ 1 := by
  rw [div_le_iff₀ hx, one_mul]
  exact (Nat.cast_le.mpr (nat_prime_count_le_self _)).trans (Nat.floor_le hx.le)

private theorem pi_div_le_chebyshev {x : ℝ} (hx : 1 < x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) / x ≤ (2 + 2 * Real.log 4) / Real.log x := by
  have hx0 : 0 < x := by linarith
  have hP := Chebyshev.pi_le_log4_mul_div hx
  rw [Real.log_sqrt hx0.le] at hP
  apply (div_le_iff₀ hx0).mpr
  calc
    _ ≤ Real.log 4 * x / (Real.log x / 2) + Real.sqrt x := hP
    _ ≤ Real.log 4 * x / (Real.log x / 2) + 2 * x / Real.log x :=
      add_le_add le_rfl (sqrt_le_two_div_log hx)
    _ = _ := by ring

private theorem intervalIntegrable_pi_div {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ) / t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Icc a b) :=
    ContinuousOn.integrableOn_Icc fun t ht =>
      (continuousAt_inv₀ (show t ≠ 0 by linarith [ht.1])).continuousWithinAt
  refine (integrableOn_mul_sum_Icc (m := 0) (fun n : ℕ => if n.Prime then (1 : ℝ) else 0)
    (show 0 ≤ a by linarith) hi).congr_fun ?_ measurableSet_Icc
  intro t _
  change t⁻¹ * (∑ k ∈ Icc 0 ⌊t⌋₊, if k.Prime then (1 : ℝ) else 0) =
    (Nat.primeCounting ⌊t⌋₊ : ℝ) / t
  rw [div_eq_mul_inv, mul_comm _ t⁻¹, ← Finset.sum_filter,
    ← Nat.primesLE_eq_filter_Icc_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    Nat.primesLE_card_eq_primeCounting]

private theorem primeLogCorrection_eq_integral {N : ℕ} (hN : 2 ≤ N) :
    primeLogCorrection N = ∫ t in (2 : ℝ)..(N : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / t := by
  have hsum : primeLogCorrection N = ∑ p ∈ Nat.primesLE N, (Real.log N - Real.log p) := by
    change (∑ p ∈ Nat.primesBelow N, (Real.log N - Real.log p)) = _
    apply Finset.sum_subset
    · intro p hp
      have hp' := Nat.mem_primesBelow.mp hp
      exact Nat.mem_primesLE.mpr ⟨hp'.1.le, hp'.2⟩
    · intro p hp hnot
      have hp' := Nat.mem_primesLE.mp hp
      have hpn : ¬ p < N := fun h => hnot (Nat.mem_primesBelow.mpr ⟨h, hp'.2⟩)
      have he : p = N := le_antisymm hp'.1 (le_of_not_gt hpn)
      subst p
      simp
  have hid := Chebyshev.theta_eq_primeCounting_mul_log_sub_integral
    (show (2 : ℝ) ≤ N by exact_mod_cast hN)
  rw [Nat.floor_natCast, Chebyshev.theta_eq_sum_primesLE_log] at hid
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Nat.primesLE_card_eq_primeCounting]
  linarith only [hid]

/-- Effective logarithmic weight correction, with no analytic hypothesis. -/
theorem primeLogCorrection_le {N : ℕ} (hN : 3 ≤ N) :
    primeLogCorrection N ≤ (6 + 4 * Real.log 4) * ((N : ℝ) / Real.log N) := by
  have hx : 2 ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hx1 : 1 < (N : ℝ) := by linarith
  have hL := Real.log_pos hx1
  let B := max (2 : ℝ) (Real.sqrt N)
  have hB : 2 ≤ B := le_max_left _ _
  have hS : Real.sqrt (N : ℝ) ≤ N := by
    apply (Real.sqrt_le_left (Nat.cast_nonneg N)).2
    nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (show 0 ≤ (N : ℝ) - 1 by linarith)]
  have hBN : B ≤ N := max_le hx hS
  have hBS : Real.sqrt (N : ℝ) ≤ B := le_max_right _ _
  have hsmallB : B - 2 ≤ Real.sqrt (N : ℝ) := by
    rw [show B = max (2 : ℝ) (Real.sqrt N) from rfl]
    rcases le_total (2 : ℝ) (Real.sqrt N) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith [Real.sqrt_nonneg (N : ℝ)]
  let g : ℝ → ℝ := fun t => (Nat.primeCounting ⌊t⌋₊ : ℝ) / t
  have hi1 : IntervalIntegrable g volume 2 B := intervalIntegrable_pi_div (by norm_num) hB
  have hi2 : IntervalIntegrable g volume B N :=
    intervalIntegrable_pi_div (one_le_two.trans hB) hBN
  have hsmall : (∫ t in (2 : ℝ)..B, g t) ≤ B - 2 := by
    simpa using intervalIntegral.integral_mono_on hB hi1
      (intervalIntegrable_const (c := (1 : ℝ))) (fun t ht => pi_div_le_one (by linarith [ht.1]))
  let C := 2 + 2 * Real.log (4 : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  have hlarge : (∫ t in B..(N : ℝ), g t) ≤ (N - B) * (2 * C / Real.log N) := by
    have h := intervalIntegral.integral_mono_on hBN hi2
      (intervalIntegrable_const (c := (2 * C / Real.log N))) (fun t ht => by
        have ht1 : 1 < t := by linarith [hB, ht.1]
        have hlog := Real.log_le_log (Real.sqrt_pos.2 (show (0 : ℝ) < N by linarith))
          (hBS.trans ht.1)
        rw [Real.log_sqrt (Nat.cast_nonneg N)] at hlog
        calc
          g t ≤ C / Real.log t := pi_div_le_chebyshev ht1
          _ ≤ C / (Real.log N / 2) := div_le_div_of_nonneg_left hC (by positivity) hlog
          _ = _ := by ring)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
  rw [primeLogCorrection_eq_integral (by omega : 2 ≤ N)]
  change (∫ t in (2 : ℝ)..(N : ℝ), g t) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  calc
    _ ≤ (B - 2) + (N - B) * (2 * C / Real.log N) := add_le_add hsmall hlarge
    _ ≤ 2 * N / Real.log N + N * (2 * C / Real.log N) := by
      exact add_le_add (hsmallB.trans (sqrt_le_two_div_log hx1))
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = _ := by dsimp [C]; ring

/-- The prime-only bound from the same analytic prefix estimates as the weighted bound. -/
theorem conditional_unweighted_reflected_prime_bound_from_prefix
    {F : ℕ → ℕ → ℂ} {P : PrefixPieces} {ε S : ℝ} {j : ℕ} {Kt Ke Kb Kg Kr Ks : ℝ}
    (I : PrefixEstimates F P ε S j Kt Ke Kb Kg Kr Ks)
    (hε : 0 < ε) (hεhalf : ε < 1 / 2) (hS : 1 ≤ S)
    (hF : ∀ N v, ‖F N v‖ ≤ 1) {N : ℕ} (hN : 3 ≤ N) :
    ‖reflectedPrimeSum F N‖ ≤
      3 * (assemblyConstant ε j Kt Ke Kb Kg Kr Ks + (6 + 4 * Real.log 4) + 32) *
        (Nat.primeCounting N : ℝ) * Real.log N ^ (-(1 / 2 : ℝ) + ε) := by
  have hK : 0 ≤ 6 + 4 * Real.log (4 : ℝ) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  exact conditional_unweighted_reflected_prime_bound I hε hεhalf hS hF hK
    (fun _ h => primeLogCorrection_le h) hN

/-- The stretch-exponential cutoff. -/
noncomputable def stretchCutoff (α₀ : ℝ) (N : ℕ) : ℝ :=
  Real.exp (Real.log (N : ℝ) ^ α₀)

/-- The rough-scale normalization, with (X=N) or (X=\pi(N)). -/
noncomputable def stretchScale (α₀ ε X : ℝ) (N : ℕ) : ℝ :=
  X / Real.log (stretchCutoff α₀ N) * Real.log (N : ℝ) ^ (-(1 / 2 - α₀) + ε)

theorem stretchScale_eq {N : ℕ} (hN : 3 ≤ N) (α₀ ε X : ℝ) :
    stretchScale α₀ ε X N = X * Real.log (N : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
  have hL : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le (log_N_ge_one hN)
  have hexponent : (-(1 / 2 - α₀) + ε) - α₀ = -(1 / 2 : ℝ) + ε := by ring
  rw [stretchScale, stretchCutoff, Real.log_exp, div_mul_eq_mul_div, mul_div_assoc,
    ← Real.rpow_sub hL, hexponent]

open scoped Classical

/-- The actual rough Möbius or Liouville coefficient, with the cutoff depending on N. -/
noncomputable def roughReflectedValue (α₀ : ℝ) (f : ArithmeticFunction ℤ) (N v : ℕ) : ℂ :=
  if IsRough (stretchCutoff α₀ N) v then (f v : ℂ) else 0

/-- The unrestricted Liouville coefficient. -/
noncomputable def unrestrictedLiouvilleValue (_N v : ℕ) : ℂ :=
  (ArithmeticFunction.liouville v : ℂ)

theorem norm_liouville_cast_le_one (v : ℕ) : ‖(ArithmeticFunction.liouville v : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast, ← Int.cast_abs]
  have h : |ArithmeticFunction.liouville v| ≤ 1 := by
    by_cases hv : v = 0
    · simp [hv]
    · simp [ArithmeticFunction.liouville_apply hv, abs_pow]
  exact_mod_cast h

private theorem norm_moebius_cast_le_one (v : ℕ) : ‖((μ v : ℤ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := v)

private theorem norm_roughReflectedValue_le_one {f : ArithmeticFunction ℤ}
    (hf : f = ArithmeticFunction.moebius ∨ f = ArithmeticFunction.liouville)
    (α₀ : ℝ) (N v : ℕ) : ‖roughReflectedValue α₀ f N v‖ ≤ 1 := by
  rw [roughReflectedValue]
  split
  · rcases hf with rfl | rfl
    · exact norm_moebius_cast_le_one v
    · exact norm_liouville_cast_le_one v
  · simp

theorem weightedRough_eq_filter (α₀ : ℝ) (f : ArithmeticFunction ℤ) (N : ℕ) (w : ℝ → ℂ) :
    weightedReflectedSum (roughReflectedValue α₀ f) N w =
      ∑ a ∈ (Ico 1 N).filter (fun a => IsRough (stretchCutoff α₀ N) (N - a)),
        (Λ a : ℂ) * (f (N - a) : ℂ) * w ((a : ℝ) / N) := by
  rw [weightedReflectedSum_eq_Ico, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : IsRough (stretchCutoff α₀ N) (N - a) <;> simp [roughReflectedValue, ha]

theorem primeRough_eq_filter (α₀ : ℝ) (f : ArithmeticFunction ℤ) (N : ℕ) :
    reflectedPrimeSum (roughReflectedValue α₀ f) N =
      ∑ p ∈ ((range N).filter Nat.Prime).filter
        (fun p => IsRough (stretchCutoff α₀ N) (N - p)), (f (N - p) : ℂ) := by
  exact (Finset.sum_filter (s := (range N).filter Nat.Prime)
    (p := fun p => IsRough (stretchCutoff α₀ N) (N - p))
    (f := fun p => (f (N - p) : ℂ))).symm

/-- The BV and unweighted prime conclusions of Theorem 1 from the displayed prefix pieces. -/
theorem conditional_stretched_bounds
    {α₀ ε S : ℝ} {j : ℕ} {P : PrefixPieces} {Kt Ke Kb Kg Kr Ks : ℝ}
    {f : ArithmeticFunction ℤ}
    (hf : f = ArithmeticFunction.moebius ∨ f = ArithmeticFunction.liouville)
    (hα₀ : 0 < α₀) (hε : 0 < ε) (hgap : ε < 1 / 2 - α₀) (hS : 1 ≤ S)
    (I : PrefixEstimates (roughReflectedValue α₀ f) P ε S j Kt Ke Kb Kg Kr Ks)
    {N : ℕ} (hN : 3 ≤ N) :
    (∀ w : ℝ → ℂ, BoundedVariationOn w (Set.Icc (0 : ℝ) 1) →
      ‖∑ a ∈ (Ico 1 N).filter (fun a => IsRough (stretchCutoff α₀ N) (N - a)),
        (Λ a : ℂ) * (f (N - a) : ℂ) * w ((a : ℝ) / N)‖ ≤
        assemblyConstant ε j Kt Ke Kb Kg Kr Ks *
        (bvSupNorm w + (eVariationOn w (Set.Icc (0 : ℝ) 1)).toReal) *
        stretchScale α₀ ε N N) ∧
    ‖∑ p ∈ ((range N).filter Nat.Prime).filter
        (fun p => IsRough (stretchCutoff α₀ N) (N - p)), (f (N - p) : ℂ)‖ ≤
      3 * (assemblyConstant ε j Kt Ke Kb Kg Kr Ks + (6 + 4 * Real.log 4) + 32) *
        stretchScale α₀ ε (Nat.primeCounting N) N := by
  have hεhalf : ε < 1 / 2 := by linarith
  constructor
  · intro w hw
    rw [← weightedRough_eq_filter, stretchScale_eq hN]
    simpa only [mul_assoc] using conditional_BV_reflected_bound I hε hεhalf hS hN hw
  · rw [← primeRough_eq_filter, stretchScale_eq hN]
    simpa only [mul_assoc] using conditional_unweighted_reflected_prime_bound_from_prefix
      I hε hεhalf hS (norm_roughReflectedValue_le_one hf α₀) hN

/-- The BV and unweighted prime conclusions of Theorem 2 from the displayed prefix pieces. -/
theorem conditional_unrestricted_liouville_bounds
    {ε S : ℝ} {j : ℕ} {P : PrefixPieces} {Kt Ke Kb Kg Kr Ks : ℝ}
    (hε : 0 < ε) (hεhalf : ε < 1 / 2) (hS : 1 ≤ S)
    (I : PrefixEstimates unrestrictedLiouvilleValue P ε S j Kt Ke Kb Kg Kr Ks)
    {N : ℕ} (hN : 3 ≤ N) :
    (∀ w : ℝ → ℂ, BoundedVariationOn w (Set.Icc (0 : ℝ) 1) →
      ‖∑ a ∈ Ico 1 N, (Λ a : ℂ) * (ArithmeticFunction.liouville (N - a) : ℂ) *
        w ((a : ℝ) / N)‖ ≤ assemblyConstant ε j Kt Ke Kb Kg Kr Ks *
          (bvSupNorm w + (eVariationOn w (Set.Icc (0 : ℝ) 1)).toReal) *
          (N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 : ℝ) + ε)) ∧
    ‖∑ p ∈ (range N).filter Nat.Prime, (ArithmeticFunction.liouville (N - p) : ℂ)‖ ≤
      3 * (assemblyConstant ε j Kt Ke Kb Kg Kr Ks + (6 + 4 * Real.log 4) + 32) *
        (Nat.primeCounting N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
  constructor
  · intro w hw
    simpa only [weightedReflectedSum_eq_Ico, unrestrictedLiouvilleValue] using
      conditional_BV_reflected_bound I hε hεhalf hS hN hw
  · exact conditional_unweighted_reflected_prime_bound_from_prefix I hε hεhalf hS
      (fun _ v => norm_liouville_cast_le_one v) hN

/-- Theorem 2 for any positive tolerance, using analytic inputs at the capped tolerance. -/
theorem conditional_unrestricted_liouville_bounds_all_epsilon
    {ε S : ℝ} {j : ℕ} {P : PrefixPieces} {Kt Ke Kb Kg Kr Ks : ℝ}
    (hε : 0 < ε) (hS : 1 ≤ S)
    (I : PrefixEstimates unrestrictedLiouvilleValue P (min ε (1 / 4)) S j Kt Ke Kb Kg Kr Ks)
    {N : ℕ} (hN : 3 ≤ N) :
    (∀ w : ℝ → ℂ, BoundedVariationOn w (Set.Icc (0 : ℝ) 1) →
      ‖∑ a ∈ Ico 1 N, (Λ a : ℂ) * (ArithmeticFunction.liouville (N - a) : ℂ) *
        w ((a : ℝ) / N)‖ ≤ assemblyConstant (min ε (1 / 4)) j Kt Ke Kb Kg Kr Ks *
          (bvSupNorm w + (eVariationOn w (Set.Icc (0 : ℝ) 1)).toReal) *
          (N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 : ℝ) + ε)) ∧
    ‖∑ p ∈ (range N).filter Nat.Prime, (ArithmeticFunction.liouville (N - p) : ℂ)‖ ≤
      3 * (assemblyConstant (min ε (1 / 4)) j Kt Ke Kb Kg Kr Ks +
        (6 + 4 * Real.log 4) + 32) *
        (Nat.primeCounting N : ℝ) * Real.log (N : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
  have hepos : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
  have hehalf : min ε (1 / 4) < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hpow : Real.log (N : ℝ) ^ (-(1 / 2 : ℝ) + min ε (1 / 4)) ≤
      Real.log (N : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le (log_N_ge_one hN) (by linarith [min_le_left ε (1 / 4)])
  obtain ⟨hw, hp⟩ := conditional_unrestricted_liouville_bounds hepos hehalf hS I hN
  have hC := assemblyConstant_nonneg I
  constructor
  · intro w hBV
    have hSup : 0 ≤ bvSupNorm w :=
      (norm_nonneg (w 0)).trans (norm_le_bvSupNorm hBV ⟨le_rfl, zero_le_one⟩)
    exact (hw w hBV).trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  · have hlog4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
    exact hp.trans (mul_le_mul_of_nonneg_left hpow (by positivity))


end RoughPrimeParity

namespace RoughPrimeParity

open Finset
open scoped BigOperators Classical

/-- The exact correction when replacing the rough Möbius coefficient by Liouville. -/
noncomputable def roughPrefixSquareCorrection (α₀ : ℝ) (N n : ℕ) : ℂ :=
  ∑ a ∈ (range n).filter (fun a =>
    IsRough (stretchCutoff α₀ N) (N - a) ∧
      ∃ p : ℕ, p.Prime ∧ stretchCutoff α₀ N < (p : ℝ) ∧ p ^ 2 ∣ N - a),
    (ArithmeticFunction.vonMangoldt a : ℂ) *
      ((ArithmeticFunction.liouville (N - a) : ℂ) - (ArithmeticFunction.moebius (N - a) : ℂ))

theorem rough_prefix_liouville_sub_moebius (α₀ : ℝ) (N n : ℕ) :
    (∑ a ∈ range n, reflectedCoefficient (roughReflectedValue α₀ ArithmeticFunction.liouville) N a) -
      (∑ a ∈ range n, reflectedCoefficient (roughReflectedValue α₀ ArithmeticFunction.moebius) N a) =
      roughPrefixSquareCorrection α₀ N n := by
  rw [roughPrefixSquareCorrection, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hrough : IsRough (stretchCutoff α₀ N) (N - a)
  · by_cases hsquare : ∃ p : ℕ, p.Prime ∧ stretchCutoff α₀ N < (p : ℝ) ∧ p ^ 2 ∣ N - a
    · simp [reflectedCoefficient, roughReflectedValue, hrough, hsquare, mul_sub]
    · have hsign : ArithmeticFunction.moebius (N - a) = ArithmeticFunction.liouville (N - a) :=
        Classical.not_not.mp fun h => hsquare ((moebius_ne_liouville_iff_rough_prime_square hrough).mp h)
      simp [reflectedCoefficient, roughReflectedValue, hrough, hsquare, hsign]
  · simp [reflectedCoefficient, roughReflectedValue, hrough]

/-- A uniform estimate for the actual square correction transfers the same prefix assembly
from Möbius to Liouville. -/
theorem rough_liouville_prefix_estimates_of_moebius
    {α₀ ε S : ℝ} {j : ℕ} {P : PrefixPieces} {Kt Ke Kb Kg Kr Ks Ksq : ℝ}
    (I : PrefixEstimates (roughReflectedValue α₀ ArithmeticFunction.moebius) P ε S j Kt Ke Kb Kg Kr Ks)
    (hKsq : 0 ≤ Ksq)
    (hSq : ∀ N ≥ 3, ∀ n ≤ N,
      ‖roughPrefixSquareCorrection α₀ N n‖ ≤ Ksq * (N : ℝ) * Real.log N ^ (-S)) :
    ∃ P' : PrefixPieces,
      PrefixEstimates (roughReflectedValue α₀ ArithmeticFunction.liouville) P' ε S j
        Kt Ke Kb Kg Kr (Ks + Ksq) := by
  let P' : PrefixPieces :=
    { P with squareTransfer := fun N n => P.squareTransfer N n + roughPrefixSquareCorrection α₀ N n }
  refine ⟨P', ?_⟩
  refine {
    typical_nonneg := I.typical_nonneg
    exceptional_nonneg := I.exceptional_nonneg
    endpoint_nonneg := I.endpoint_nonneg
    nonunit_nonneg := I.nonunit_nonneg
    rough_nonneg := I.rough_nonneg
    square_nonneg := add_nonneg I.square_nonneg hKsq
    typical_bound := I.typical_bound
    exceptional_bound := I.exceptional_bound
    endpoint_bound := I.endpoint_bound
    nonunit_bound := I.nonunit_bound
    rough_bound := I.rough_bound
    split := ?_
    square_bound := ?_
  }
  · intro N hN n hn
    have hdiff := eq_add_of_sub_eq (rough_prefix_liouville_sub_moebius α₀ N n)
    rw [hdiff, I.split N hN n hn]
    simp only [P', add_assoc]
    ac_rfl
  · intro N hN n hn
    change ‖P.squareTransfer N n + roughPrefixSquareCorrection α₀ N n‖ ≤ _
    exact (norm_add_le _ _).trans ((add_le_add (I.square_bound N hN n hn) (hSq N hN n hn)).trans_eq
      (by ring))


end RoughPrimeParity

namespace RoughPrimeParity

open Finset Filter
open scoped BigOperators Topology

/-- For odd `N`, a reflected odd number can accompany only a power of the prime `2`. -/
theorem odd_reflected_prime_power_base {N V p j : ℕ} (hp : p.Prime)
    (hline : p ^ j + V = N) (hN : ¬2 ∣ N) (hV : ¬2 ∣ V) : p = 2 := by
  have hdvd : 2 ∣ p ^ j := by omega
  exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow hdvd)).symm

/-- With the cutoff held fixed in the reflected variable, this counts the possible primes. -/
def reflectedBlockPrimes (X v : ℕ) : Finset ℕ :=
  (Nat.primesLE (2 * X - v)).filter (fun p => X < p + v)

theorem reflectedBlockPrimes_card {X v : ℕ} (hv : v ≤ 2 * X) :
    (reflectedBlockPrimes X v).card = Nat.primeCounting (2 * X - v) -
      Nat.primeCounting (X - v) := by
  have hset : reflectedBlockPrimes X v =
      Nat.primesLE (2 * X - v) \ Nat.primesLE (X - v) := by
    apply Finset.ext
    intro p
    rw [reflectedBlockPrimes, Finset.mem_filter, Finset.mem_sdiff]
    simp only [Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hupper, hp⟩, hblock⟩
      exact ⟨⟨hupper, hp⟩, fun h => by have := hp.two_le; omega⟩
    · rintro ⟨⟨hupper, hp⟩, hlower⟩
      exact ⟨⟨hupper, hp⟩, by
        have hpl : ¬ p ≤ X - v := fun h => hlower ⟨h, hp⟩
        omega⟩
  rw [hset, card_sdiff_of_subset, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]
  intro p hp
  have ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
  exact Nat.mem_primesLE.mpr ⟨by omega, hprime⟩

/-- The exact finite change of variables in the fixed-cutoff average. -/
theorem reflectedBlock_sum_swap (X : ℕ) (f : ℕ → ℝ) :
    (∑ N ∈ Ioc X (2 * X), ∑ p ∈ N.primesBelow, f (N - p)) =
      ∑ v ∈ Icc 1 (2 * X),
        ((Nat.primeCounting (2 * X - v) : ℝ) - Nat.primeCounting (X - v)) * f v := by
  classical
  have hswap :
      (∑ z ∈ (Ioc X (2 * X)).sigma (fun N => N.primesBelow), f (z.1 - z.2)) =
        ∑ z ∈ (Icc 1 (2 * X)).sigma (reflectedBlockPrimes X), f z.1 := by
    refine Finset.sum_bij (fun z _ => ⟨z.1 - z.2, z.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨N, p⟩ hz
      simp only [mem_sigma, mem_Ioc, Nat.mem_primesBelow] at hz
      simp only [mem_sigma, mem_Icc, reflectedBlockPrimes, mem_filter, Nat.mem_primesLE]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, hz.2.2⟩, by omega⟩
    · rintro ⟨N, p⟩ hz ⟨N', p'⟩ hz' heq
      simp only [mem_sigma, mem_Ioc, Nat.mem_primesBelow] at hz hz'
      have hv : N - p = N' - p' := congrArg Sigma.fst heq
      have hp : p = p' := congrArg (fun z : Sigma (fun _ : ℕ => ℕ) => z.2) heq
      have hN : N = N' := by omega
      cases hN
      cases hp
      rfl
    · rintro ⟨v, p⟩ hz
      simp only [mem_sigma, mem_Icc, reflectedBlockPrimes, mem_filter, Nat.mem_primesLE] at hz
      refine ⟨⟨p + v, p⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_Ioc, Nat.mem_primesBelow]
        exact ⟨⟨hz.2.2, by omega⟩, by omega, hz.2.1.2⟩
      · have hpv : p + v - p = v := by omega
        simp [hpv]
    · intro _ _
      rfl
  rw [Finset.sum_sigma', hswap, Finset.sum_sigma]
  refine sum_congr rfl (fun v hv => ?_)
  have hvX : v ≤ 2 * X := (mem_Icc.mp hv).2
  have hmono : Nat.primeCounting (X - v) ≤ Nat.primeCounting (2 * X - v) :=
    Nat.monotone_primeCounting (by omega)
  change (∑ _p ∈ reflectedBlockPrimes X v, f v) = _
  rw [sum_const, nsmul_eq_mul, reflectedBlockPrimes_card hvX, Nat.cast_sub hmono]

/-- Dyadic blocks restricted to the even integers. -/
def evenReflectionBlock (X : ℕ) : Finset ℕ :=
  (Ioc X (2 * X)).filter (fun N => Even N)

/-- A strictly negative normalized average contradicts a uniform relative little-o bound.
The asymptotic and the scale comparison enter as ordinary theorem hypotheses. -/
theorem no_uniform_even_smallness_of_negative_average
    (f weight scale : ℕ → ℝ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hscale : ∀ᶠ X in atTop, 0 < scale X)
    (hmass : ∀ᶠ X in atTop,
      (∑ N ∈ evenReflectionBlock X, weight N) ≤ C * scale X)
    (havg : Tendsto (fun X => (∑ N ∈ evenReflectionBlock X, f N) / scale X) atTop (𝓝 (-c))) :
    ¬ (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, Even N → |f N| ≤ ε * weight N) := by
  intro hsmall
  let η := c / (2 * C)
  have hη : 0 < η := div_pos hc (by positivity)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hsmall η hη)
  have hlower : ∀ᶠ X in atTop,
      -(c / 2) ≤ (∑ N ∈ evenReflectionBlock X, f N) / scale X := by
    filter_upwards [eventually_ge_atTop M, hscale, hmass] with X hXM hpos hmassX
    have hsum : (∑ N ∈ evenReflectionBlock X, -f N) ≤
        η * ∑ N ∈ evenReflectionBlock X, weight N := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun N hN => ?_)
      have ⟨hblock, hEven⟩ := Finset.mem_filter.mp hN
      exact (neg_le_abs (f N)).trans (hM N (hXM.trans (mem_Ioc.mp hblock).1.le) hEven)
    rw [Finset.sum_neg_distrib] at hsum
    have hηC : η * C = c / 2 := by
      dsimp [η]
      field_simp
    have hbound := hsum.trans (mul_le_mul_of_nonneg_left hmassX hη.le)
    rw [← mul_assoc, hηC] at hbound
    exact (le_div_iff₀ hpos).mpr (by linarith)
  have hcon : -(c / 2) ≤ -c := ge_of_tendsto havg hlower
  linarith


end RoughPrimeParity
