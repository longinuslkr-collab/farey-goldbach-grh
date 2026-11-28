import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Ring
import Mathlib.Topology.EMetricSpace.BoundedVariation

namespace ReflectedPrimeMoebius

open ArithmeticFunction
open scoped BigOperators

/-! ## Arithmetic part of the certificate -/

/-- A positive integer is rough at cutoff `z` if it has no prime divisor at most `z`. -/
def IsRough (z n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ n

theorem isRough_one (z : ℕ) : IsRough z 1 := by
  exact ⟨one_ne_zero, fun _ hp _ => hp.not_dvd_one⟩

theorem isRough_mul (z m n : ℕ) : IsRough z (m * n) ↔ IsRough z m ∧ IsRough z n := by
  constructor
  · rintro ⟨hmn, h⟩
    refine ⟨⟨left_ne_zero_of_mul hmn, ?_⟩, ⟨right_ne_zero_of_mul hmn, ?_⟩⟩
    · exact fun p hp hpz hpm => h p hp hpz (hp.dvd_mul.mpr (Or.inl hpm))
    · exact fun p hp hpz hpn => h p hp hpz (hp.dvd_mul.mpr (Or.inr hpn))
  · rintro ⟨⟨hm, hmR⟩, ⟨hn, hnR⟩⟩
    exact ⟨mul_ne_zero hm hn, fun p hp hpz => hp.not_dvd_mul (hmR p hp hpz) (hnR p hp hpz)⟩

/-- Flooring a nonnegative real cutoff preserves both sides of the integer partition. -/
theorem real_cutoff_floor {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    (n ≤ ⌊z⌋₊ ↔ (n : ℝ) ≤ z) ∧ (⌊z⌋₊ < n ↔ z < (n : ℝ)) :=
  ⟨Nat.le_floor_iff hz, lt_iff_lt_of_le_iff_le (Nat.le_floor_iff hz)⟩

/-- The natural cutoff in the convolution certificate represents the same real cutoff
as in the manuscript, since all divisors under consideration are integers. -/
theorem isRough_floor {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    IsRough ⌊z⌋₊ n ↔ n ≠ 0 ∧ ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → ¬ p ∣ n := by
  unfold IsRough
  simp only [Nat.le_floor_iff hz]

/-- The `z`-rough indicator as a real arithmetic function. -/
noncomputable def roughMask (z : ℕ) : ArithmeticFunction ℝ := by
  classical
  exact ⟨fun n => if IsRough z n then 1 else 0, by simp [IsRough]⟩

theorem roughMask_apply (z n : ℕ) :
    roughMask z n = @ite ℝ (IsRough z n) (Classical.propDecidable _) 1 0 := rfl

theorem roughMask_one (z : ℕ) : roughMask z 1 = 1 := by
  classical
  simp [roughMask_apply, isRough_one]

/-- Complete multiplicativity, including arguments that are not coprime. -/
theorem roughMask_mul (z m n : ℕ) : roughMask z (m * n) = roughMask z m * roughMask z n := by
  classical
  by_cases hm : IsRough z m <;> by_cases hn : IsRough z n <;>
    simp [roughMask_apply, isRough_mul, hm, hn]

/-- Pointwise restriction of an arithmetic function to rough inputs. -/
noncomputable def roughRestrict (z : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  f.pmul (roughMask z)

/-- Restriction commutes with Dirichlet convolution by complete multiplicativity. -/
theorem roughRestrict_mul (z : ℕ) (f g : ArithmeticFunction ℝ) :
    roughRestrict z (f * g) = roughRestrict z f * roughRestrict z g := by
  ext n
  simp only [roughRestrict, pmul_apply, ArithmeticFunction.mul_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have h := roughMask_mul z x.1 x.2
  rw [(Nat.mem_divisorsAntidiagonal.mp hx).1] at h
  rw [h]
  ring

theorem roughRestrict_zeta (z : ℕ) :
    roughRestrict z (zeta : ArithmeticFunction ℝ) = roughMask z := by
  exact zeta_pmul (roughMask z)

theorem roughRestrict_one (z : ℕ) : roughRestrict z (1 : ArithmeticFunction ℝ) = 1 := by
  ext n
  by_cases hn : n = 1
  · subst n
    simp [roughRestrict, roughMask_one]
  · simp [roughRestrict, ArithmeticFunction.one_apply_ne hn]

noncomputable def roughMoebius (z : ℕ) : ArithmeticFunction ℝ :=
  roughRestrict z (moebius : ArithmeticFunction ℝ)

noncomputable def roughMangoldt (z : ℕ) : ArithmeticFunction ℝ :=
  roughRestrict z vonMangoldt

noncomputable def roughLog (z : ℕ) : ArithmeticFunction ℝ :=
  roughRestrict z ArithmeticFunction.log

theorem roughMoebius_mul_roughMask (z : ℕ) : roughMoebius z * roughMask z = 1 := by
  rw [roughMoebius, ← roughRestrict_zeta z, ← roughRestrict_mul,
    coe_moebius_mul_coe_zeta, roughRestrict_one]

theorem roughMangoldt_mul_roughMask (z : ℕ) :
    roughMangoldt z * roughMask z = roughLog z := by
  rw [roughMangoldt, ← roughRestrict_zeta z, ← roughRestrict_mul, vonMangoldt_mul_zeta]
  rfl

/-- The four terms of Vaughan's identity in a commutative convolution ring. -/
theorem roughVaughanRing {A : Type*} [CommRing A]
    (nu R lam ell nuShort lamShort : A) (hnu : nu * R = 1) (hell : lam * R = ell) :
    lam = lamShort + nuShort * ell - (nuShort * lamShort) * R
      + (nu - nuShort) * ((lam - lamShort) * R) := by
  rw [← hell]
  calc
    lam = lamShort + lam * (nu * R) - lamShort * (nu * R) := by
      rw [hnu]
      ring
    _ = lamShort + nuShort * (lam * R) - (nuShort * lamShort) * R
        + (nu - nuShort) * ((lam - lamShort) * R) := by ring

noncomputable def arithAtMost (u : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ u then f n else 0, by simp⟩

noncomputable def arithAbove (u : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  f - arithAtMost u f

theorem arithAtMost_apply (u : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    arithAtMost u f n = if n ≤ u then f n else 0 := rfl

theorem arithAbove_apply (u : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    arithAbove u f n = if u < n then f n else 0 := by
  by_cases h : n ≤ u
  · simp [arithAbove, arithAtMost_apply, h, Nat.not_lt.mpr h]
  · simp [arithAbove, arithAtMost_apply, h, Nat.lt_of_not_ge h]

/-- The four terms with the concrete rough Möbius, rough von Mangoldt and rough log. -/
theorem roughVaughan (z u v : ℕ) :
    roughMangoldt z = arithAtMost v (roughMangoldt z)
      + arithAtMost u (roughMoebius z) * roughLog z
      - (arithAtMost u (roughMoebius z) * arithAtMost v (roughMangoldt z)) * roughMask z
      + arithAbove u (roughMoebius z) * (arithAbove v (roughMangoldt z) * roughMask z) :=
  roughVaughanRing (roughMoebius z) (roughMask z) (roughMangoldt z) (roughLog z)
    (arithAtMost u (roughMoebius z)) (arithAtMost v (roughMangoldt z))
    (roughMoebius_mul_roughMask z) (roughMangoldt_mul_roughMask z)

/-- The unmasked sum in the second Type II coefficient. -/
noncomputable def largeMangoldtSum (v n : ℕ) : ℝ :=
  ∑ r ∈ n.divisors.filter (fun r => v < r), vonMangoldt r

theorem largeMangoldtSum_bounds (v n : ℕ) :
    0 ≤ largeMangoldtSum v n ∧
    largeMangoldtSum v n ≤ (∑ r ∈ n.divisors, vonMangoldt r) ∧
    (∑ r ∈ n.divisors, vonMangoldt r) = Real.log (n : ℝ) := by
  refine ⟨Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg), ?_, vonMangoldt_sum⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => vonMangoldt_nonneg)

/-- The second convolution factor is the rough indicator times the long divisor sum. -/
theorem roughTypeIIBeta_convolution (z v n : ℕ) :
    (arithAbove v (roughMangoldt z) * roughMask z) n = roughMask z n * largeMangoldtSum v n := by
  have h : arithAbove v (roughMangoldt z) = roughRestrict z (arithAbove v vonMangoldt) := by
    ext m
    by_cases hm : v < m <;> simp [arithAbove_apply, roughMangoldt, roughRestrict, hm]
  calc
    (arithAbove v (roughMangoldt z) * roughMask z) n =
        roughRestrict z (arithAbove v vonMangoldt * (zeta : ArithmeticFunction ℝ)) n := by
      rw [roughRestrict_mul, ← h, roughRestrict_zeta]
    _ = roughMask z n * largeMangoldtSum v n := by
      rw [roughRestrict, pmul_apply, coe_mul_zeta_apply, mul_comm]
      simp only [largeMangoldtSum, Finset.sum_filter, arithAbove_apply]

/-- The exact coefficient including the unit support modulo `N`. -/
noncomputable def roughTypeIIBeta (N z v n : ℕ) : ℝ :=
  if n.Coprime N then roughMask z n * largeMangoldtSum v n else 0

theorem roughTypeIIBeta_bounds (N z v n : ℕ) :
    0 ≤ roughTypeIIBeta N z v n ∧ roughTypeIIBeta N z v n ≤ Real.log (n : ℝ) := by
  have hsum := largeMangoldtSum_bounds v n
  have hsumLog := hsum.2.1.trans_eq hsum.2.2
  have hzero : 0 ≤ (0 : ℝ) ∧ 0 ≤ Real.log (n : ℝ) := ⟨le_rfl, hsum.1.trans hsumLog⟩
  unfold roughTypeIIBeta
  split
  · rw [roughMask_apply]
    split
    · simpa only [one_mul] using And.intro hsum.1 hsumLog
    · simpa only [zero_mul] using hzero
  · exact hzero

/-- A prime power with nontrivial gcd with `N` has its base prime dividing `N`. -/
theorem dvd_of_one_lt_gcd_prime_pow {p j N : ℕ} (hp : p.Prime)
    (hg : 1 < Nat.gcd (p ^ j) N) : p ∣ N := by
  obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
  have hqp : q ∣ p := hq.dvd_of_dvd_pow (hqg.trans (Nat.gcd_dvd_left _ _))
  have he : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
  rw [← he]
  exact hqg.trans (Nat.gcd_dvd_right _ _)


end ReflectedPrimeMoebius

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
open Finset

namespace ReflectedPrimeMoebius

/-- The parameter \(e\) used in the single-end window. -/
noncomputable def windowE (ε : ℝ) : ℝ := min (ε / 4) (1 / 10)

theorem single_end_parameter_budget {ε : ℝ} (hε : 0 < ε) (hεhalf : ε < 1 / 2) :
    let e := windowE ε
    let α := e / 4
    let ι := e / 4
    let β := 1 / 2 - e
    let ϱ := 1 / 2 - e / 2
    let ζ := (1 + β) / 2
    let ξ : ℝ := 1 / 10
    0 < α ∧ 0 < ι ∧ α < β ∧ β < ζ ∧ ζ < 1 ∧
      β - α = 1 / 2 - 5 * e / 4 ∧ 1 / 2 - ε < β - α ∧
      11 * ε / 16 ≤ (β - α) - (1 / 2 - ε) ∧
      β + ι < ϱ ∧ ϱ + β + ι < 1 ∧ 1 / 2 + 1 / 25 + ξ < 1 := by
  have he : 0 < windowE ε := lt_min (by linarith) (by norm_num)
  have heε : windowE ε ≤ ε / 4 := min_le_left _ _
  have he10 : windowE ε ≤ 1 / 10 := min_le_right _ _
  have he8 : windowE ε < 1 / 8 := heε.trans_lt (by linarith [hεhalf])
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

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

noncomputable def reflectedCoefficient (N a : ℕ) : ℂ :=
  (Λ a : ℂ) * ((μ (N - a) : ℤ) : ℂ)

/-- This sum includes the zero index for Abel summation. Its zero-index summand vanishes. -/
noncomputable def weightedReflectedSum (N : ℕ) (w : ℝ → ℂ) : ℂ :=
  ∑ a ∈ range N, reflectedCoefficient N a * w ((a : ℝ) / N)

theorem weightedReflectedSum_eq_Ico (N : ℕ) (w : ℝ → ℂ) :
    weightedReflectedSum N w =
      ∑ a ∈ Ico 1 N, (Λ a : ℂ) * ((μ (N - a) : ℤ) : ℂ) * w ((a : ℝ) / N) := by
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

/-- Analytic input for all prefixes, with constants fixed before the choice of \(N\) or the weight. -/
structure PrefixEstimates (P : PrefixPieces) (ε S : ℝ) (j : ℕ)
    (Kt Ke Kb Kg Kr : ℝ) : Prop where
  typical_nonneg : 0 ≤ Kt
  exceptional_nonneg : 0 ≤ Ke
  endpoint_nonneg : 0 ≤ Kb
  nonunit_nonneg : 0 ≤ Kg
  rough_nonneg : 0 ≤ Kr
  split : ∀ N ≥ 3, ∀ n ≤ N, (∑ a ∈ range n, reflectedCoefficient N a) =
    P.typical N n + P.exceptional N n + P.endpoint N n + P.nonunit N n + P.roughDeletion N n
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

noncomputable def assemblyConstant (ε : ℝ) (j : ℕ) (Kt Ke Kb Kg Kr : ℝ) : ℝ :=
  Kt + Ke * paddingConstant (ε - 5 * windowE ε / 4) j + Kb + 27 * Kg + Kr

theorem assemblyConstant_nonneg {P : PrefixPieces} {ε S : ℝ} {j : ℕ} {Kt Ke Kb Kg Kr : ℝ}
    (I : PrefixEstimates P ε S j Kt Ke Kb Kg Kr) :
    0 ≤ assemblyConstant ε j Kt Ke Kb Kg Kr := by
  unfold assemblyConstant
  positivity [I.typical_nonneg, I.exceptional_nonneg, I.endpoint_nonneg, I.nonunit_nonneg,
    I.rough_nonneg, paddingConstant_nonneg (ε - 5 * windowE ε / 4) j]

theorem assembled_reflected_prefix_bound {P : PrefixPieces} {ε S : ℝ} {j : ℕ}
    {Kt Ke Kb Kg Kr : ℝ} (I : PrefixEstimates P ε S j Kt Ke Kb Kg Kr)
    (hε : 0 < ε) (hεhalf : ε < 1 / 2) (hS : 1 ≤ S) {N n : ℕ} (hN : 3 ≤ N) (hn : n ≤ N) :
    ‖∑ a ∈ range n, reflectedCoefficient N a‖ ≤
      assemblyConstant ε j Kt Ke Kb Kg Kr * (N : ℝ) * Real.log N ^ (-(1 / 2 : ℝ) + ε) := by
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
  rw [I.split N hN n hn]
  calc
    _ ≤ ‖P.typical N n‖ + ‖P.exceptional N n‖ + ‖P.endpoint N n‖ + ‖P.nonunit N n‖ +
        ‖P.roughDeletion N n‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact norm_add_le _ _
    _ ≤ _ := (add_le_add (add_le_add (add_le_add (add_le_add ht he) hb) hg) hr).trans_eq
      (by change _ = assemblyConstant ε j Kt Ke Kb Kg Kr * (N : ℝ) * L ^ E
          unfold assemblyConstant
          dsimp only [γ]
          ring)

/-- From uniform prefix estimates to the claimed weighted sum. The two weight hypotheses
are the precise sampled consequences of a sup norm bound and a total variation bound. -/
theorem conditional_weighted_reflected_bound {P : PrefixPieces} {ε S : ℝ} {j : ℕ}
    {Kt Ke Kb Kg Kr : ℝ} (I : PrefixEstimates P ε S j Kt Ke Kb Kg Kr)
    (hε : 0 < ε) (hεhalf : ε < 1 / 2) (hS : 1 ≤ S) {N : ℕ} (hN : 3 ≤ N)
    (w : ℝ → ℂ) {A V : ℝ}
    (hA : ‖w (((N - 1 : ℕ) : ℝ) / N)‖ ≤ A)
    (hV : ∑ a ∈ range (N - 1),
      ‖w (((a + 1 : ℕ) : ℝ) / N) - w ((a : ℝ) / N)‖ ≤ V) :
    ‖weightedReflectedSum N w‖ ≤
      assemblyConstant ε j Kt Ke Kb Kg Kr * (A + V) * (N : ℝ) *
        Real.log N ^ (-(1 / 2 : ℝ) + ε) := by
  have hB : 0 ≤ assemblyConstant ε j Kt Ke Kb Kg Kr * (N : ℝ) *
      Real.log N ^ (-(1 / 2 : ℝ) + ε) := by
    have hlog : 0 ≤ Real.log (N : ℝ) := zero_le_one.trans (log_N_ge_one hN)
    positivity [assemblyConstant_nonneg I]
  exact (discrete_abel_norm_bound (reflectedCoefficient N) (fun a => w ((a : ℝ) / N))
    N hB (fun _ hn => assembled_reflected_prefix_bound I hε hεhalf hS hN hn) hA hV).trans_eq
      (by ring)


/-- Prime sum over \(p<N\), regarded as a complex number to match the weighted sum. -/
noncomputable def reflectedPrimeSum (N : ℕ) : ℂ :=
  ∑ p ∈ (range N).filter Nat.Prime, ((μ (N - p) : ℤ) : ℂ)

noncomputable def primeLogCorrection (N : ℕ) : ℝ :=
  ∑ p ∈ (range N).filter Nat.Prime, (Real.log N - Real.log p)

noncomputable def nonprimeMangoldtMass (N : ℕ) : ℝ :=
  ∑ a ∈ (range N).filter (fun a => ¬ a.Prime), Λ a

private theorem norm_moebius_cast_le_one (n : ℕ) : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

/-- Remove the factors \(\log p\) and all higher prime powers with explicit scalar errors. -/
theorem reflected_log_removal (N : ℕ) :
    ‖weightedReflectedSum N (fun _ => 1) - (Real.log N : ℂ) * reflectedPrimeSum N‖ ≤
      primeLogCorrection N + nonprimeMangoldtMass N := by
  let P := (range N).filter Nat.Prime
  let Q := (range N).filter (fun a => ¬ a.Prime)
  let L := Real.log (N : ℝ)
  have hsplit : (∑ a ∈ range N, reflectedCoefficient N a) =
      (∑ a ∈ P, reflectedCoefficient N a) + ∑ a ∈ Q, reflectedCoefficient N a :=
    (sum_filter_add_sum_filter_not (range N) Nat.Prime (reflectedCoefficient N)).symm
  have hweighted : weightedReflectedSum N (fun _ => 1) =
      ∑ a ∈ range N, reflectedCoefficient N a := by simp [weightedReflectedSum]
  have hP : (∑ a ∈ P, reflectedCoefficient N a) -
      (L : ℂ) * reflectedPrimeSum N =
      ∑ a ∈ P, ((Real.log a - L : ℝ) : ℂ) * ((μ (N - a) : ℤ) : ℂ) := by
    change _ - _ * (∑ a ∈ P, ((μ (N - a) : ℤ) : ℂ)) = _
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
    exact mul_le_of_le_one_right (sub_nonneg.mpr hlog) (norm_moebius_cast_le_one _)
  · apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro a _
    rw [reflectedCoefficient, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (norm_moebius_cast_le_one _)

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
theorem conditional_unweighted_reflected_prime_bound {P : PrefixPieces} {ε S : ℝ} {j : ℕ}
    {Kt Ke Kb Kg Kr Klog : ℝ} (I : PrefixEstimates P ε S j Kt Ke Kb Kg Kr)
    (hε : 0 < ε) (hεhalf : ε < 1 / 2) (hS : 1 ≤ S)
    (hKlog : 0 ≤ Klog)
    (hlogCorrection : ∀ N ≥ 3, primeLogCorrection N ≤ Klog * ((N : ℝ) / Real.log N))
    {N : ℕ} (hN : 3 ≤ N) :
    ‖reflectedPrimeSum N‖ ≤
      3 * (assemblyConstant ε j Kt Ke Kb Kg Kr + Klog + 32) *
        (Nat.primeCounting N : ℝ) * Real.log N ^ (-(1 / 2 : ℝ) + ε) := by
  let L := Real.log (N : ℝ)
  let E : ℝ := -(1 / 2 : ℝ) + ε
  let C := assemblyConstant ε j Kt Ke Kb Kg Kr
  let K := Klog + 32
  have hL : 1 ≤ L := log_N_ge_one hN
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hC : 0 ≤ C := assemblyConstant_nonneg I
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hweighted : ‖weightedReflectedSum N (fun _ => 1)‖ ≤ C * (N : ℝ) * L ^ E := by
    simpa [weightedReflectedSum, C, L, E] using assembled_reflected_prefix_bound I hε hεhalf hS hN
      (show N ≤ N from le_rfl)
  have hremove : ‖weightedReflectedSum N (fun _ => 1) - (L : ℂ) * reflectedPrimeSum N‖
      ≤ K * ((N : ℝ) / L) := by
    refine (reflected_log_removal N).trans ?_
    calc
      _ ≤ Klog * ((N : ℝ) / L) + 32 * ((N : ℝ) / L) :=
        add_le_add (hlogCorrection N hN) (nonprimeMangoldtMass_le hN)
      _ = _ := by dsimp [K]; ring
  have hconvert : L * ‖reflectedPrimeSum N‖ ≤
      C * (N : ℝ) * L ^ E + K * ((N : ℝ) / L) := by
    have heq :
        (L : ℂ) * reflectedPrimeSum N =
          weightedReflectedSum N (fun _ => 1) -
            (weightedReflectedSum N (fun _ => 1) - (L : ℂ) * reflectedPrimeSum N) := by ring
    calc
      _ = ‖(L : ℂ) * reflectedPrimeSum N‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hLpos.le]
      _ ≤ _ := by rw [heq]; exact (norm_sub_le _ _).trans (add_le_add hweighted hremove)
  have hfast : L ^ (-1 : ℝ) ≤ L ^ E :=
    Real.rpow_le_rpow_of_exponent_le hL (by dsimp [E]; linarith)
  have hmass : (N : ℝ) / L ≤ (N : ℝ) * L ^ E := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left hfast (Nat.cast_nonneg _)
  have hcount := primeCounting_normalization hN
  have hstep : L * ‖reflectedPrimeSum N‖ ≤ (C + K) * (N : ℝ) * L ^ E := by
    calc
      _ ≤ _ := hconvert
      _ ≤ C * (N : ℝ) * L ^ E + K * ((N : ℝ) * L ^ E) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hmass hK)
      _ = _ := by ring
  have hscale : 0 ≤ (C + K) * L ^ E := mul_nonneg (add_nonneg hC hK) (Real.rpow_nonneg hLpos.le _)
  calc
    _ ≤ ((C + K) * (N : ℝ) * L ^ E) / L := (le_div_iff₀ hLpos).mpr (by
      simpa only [mul_comm (‖reflectedPrimeSum N‖) L] using hstep)
    _ = ((C + K) * L ^ E) * ((N : ℝ) / L) := by ring
    _ ≤ ((C + K) * L ^ E) * (3 * (Nat.primeCounting N : ℝ)) :=
      mul_le_mul_of_nonneg_left hcount hscale
    _ = _ := by dsimp [C, K, L, E]; ring


end ReflectedPrimeMoebius

namespace ReflectedPrimeMoebius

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
theorem conditional_BV_reflected_bound {P : PrefixPieces} {ε S : ℝ} {j : ℕ}
    {Kt Ke Kb Kg Kr : ℝ} (I : PrefixEstimates P ε S j Kt Ke Kb Kg Kr)
    (hε : 0 < ε) (hεhalf : ε < 1 / 2) (hS : 1 ≤ S) {N : ℕ} (hN : 3 ≤ N)
    {w : ℝ → ℂ} (hw : BoundedVariationOn w (Set.Icc (0 : ℝ) 1)) :
    ‖weightedReflectedSum N w‖ ≤ assemblyConstant ε j Kt Ke Kb Kg Kr *
      (bvSupNorm w + (eVariationOn w (Set.Icc (0 : ℝ) 1)).toReal) *
      (N : ℝ) * Real.log N ^ (-(1 / 2 : ℝ) + ε) :=
  conditional_weighted_reflected_bound I hε hεhalf hS hN w
    (norm_le_bvSupNorm hw (gridPoint_mem_unit_interval (by omega) (Nat.sub_le _ _)))
    (gridVariation_le hw (by omega))


end ReflectedPrimeMoebius

namespace ReflectedPrimeMoebius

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
    {P : PrefixPieces} {ε S : ℝ} {j : ℕ} {Kt Ke Kb Kg Kr : ℝ}
    (I : PrefixEstimates P ε S j Kt Ke Kb Kg Kr)
    (hε : 0 < ε) (hεhalf : ε < 1 / 2) (hS : 1 ≤ S) {N : ℕ} (hN : 3 ≤ N) :
    ‖reflectedPrimeSum N‖ ≤
      3 * (assemblyConstant ε j Kt Ke Kb Kg Kr + (6 + 4 * Real.log 4) + 32) *
        (Nat.primeCounting N : ℝ) * Real.log N ^ (-(1 / 2 : ℝ) + ε) := by
  have hK : 0 ≤ 6 + 4 * Real.log (4 : ℝ) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  exact conditional_unweighted_reflected_prime_bound I hε hεhalf hS hK
    (fun _ h => primeLogCorrection_le h) hN


end ReflectedPrimeMoebius
