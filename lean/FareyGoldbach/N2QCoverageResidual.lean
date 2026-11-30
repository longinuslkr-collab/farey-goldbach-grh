module

public import Mathlib
public import FareyGoldbach.DirichletRatios
public import FareyGoldbach.Spectral3422

@[expose] public section

/-!
# Paper 19 finite certificate

The arithmetic, coverage and exponent statements below are kernel-checked.
Analytic estimates for the detector, reciprocal sums and Goldbach transfer
are named proposition-valued inputs to the corresponding theorems.
-/

section

set_option autoImplicit false

open Filter
open scoped BigOperators Topology

namespace FareyGoldbach.N2QCoverageResidual.Detector

noncomputable section

open FareyGoldbach.DirichletRatios

/-! The finite conductor projector and the normalization of the detector. -/

/-- The signed primitive-character kernel, on a pair of integer representatives. -/
noncomputable def parityKernel (q A B : ℕ) : ℝ :=
  (((q : ℝ) - 1) * (if q ∣ A + B then 1 else 0) - 1) / ((q : ℝ) - 2)

theorem residue_neg_iff_dvd (q A B : ℕ) :
    (A : ZMod q) = -(B : ZMod q) ↔ q ∣ A + B := by
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]

theorem parity_denominator_ne_zero (q : ℕ) (hq : q.Prime) (ho : Odd q) :
    (q : ℂ) - 2 ≠ 0 := by
  have hq2 := hq.two_le
  have hmod := Nat.odd_iff.mp ho
  have hne : (q : ℂ) ≠ (2 : ℕ) := by exact_mod_cast (show q ≠ 2 by omega)
  exact sub_ne_zero.mpr hne

/-- Unrestricted parity-twisted orthogonality at a prime conductor. -/
theorem full_parity_orthogonality {q : ℕ} (hq : q.Prime) (u v : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, χ (-1) * χ (u : ZMod q) * star (χ (v : ZMod q))) =
      if (u : ZMod q) = -(v : ZMod q) then ((q - 1 : ℕ) : ℂ) else 0 := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, χ (v : ZMod q)⁻¹ * χ (-(u : ZMod q)) := by
      apply Finset.sum_congr rfl
      intro χ _
      have hneg : χ (-(u : ZMod q)) = χ (-1) * χ (u : ZMod q) := by
        rw [← neg_one_mul (u : ZMod q), map_mul]
      rw [hneg, MulChar.star_apply', MulChar.inv_apply', mul_comm]
    _ = _ := by
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ v.isUnit, Nat.totient_prime hq]
      have he : ((v : ZMod q) = -(u : ZMod q)) ↔ (u : ZMod q) = -(v : ZMod q) := by
        constructor <;> intro h <;> rw [h, neg_neg]
      simp only [he]

theorem principal_parity_summand (q : ℕ) (u v : (ZMod q)ˣ) :
    (1 : DirichletCharacter ℂ q) (-1) * (1 : DirichletCharacter ℂ q) (u : ZMod q) *
      star ((1 : DirichletCharacter ℂ q) (v : ZMod q)) = 1 := by
  have hneg : (1 : DirichletCharacter ℂ q) (-1 : ZMod q) = 1 :=
    DirichletCharacter.even_one
  simp [hneg, MulChar.one_apply_coe]

theorem primitive_iff_remove_principal {q : ℕ} (hq : q.Prime)
    (χ : DirichletCharacter ℂ q) : χ.IsPrimitive ↔ χ ≠ 1 := by
  let : NeZero q := ⟨hq.ne_zero⟩
  by_cases h : χ = 1
  · have hc := (χ.eq_one_iff_conductor_eq_one).mp h
    rw [χ.isPrimitive_def, hc]
    simp [h, hq.ne_one.symm]
  · have hc : χ.conductor = q :=
      ((Nat.dvd_prime hq).mp χ.conductor_dvd_level).resolve_left
        (fun he => h ((χ.eq_one_iff_conductor_eq_one).mpr he))
    simp [χ.isPrimitive_def, hc, h]

noncomputable def nonPrincipal (q : ℕ) : Finset (DirichletCharacter ℂ q) := by
  classical
  exact Finset.univ.erase 1

theorem mem_nonPrincipal_iff {q : ℕ} (hq : q.Prime) (χ : DirichletCharacter ℂ q) :
    χ ∈ nonPrincipal q ↔ χ.IsPrimitive := by
  classical
  simp [nonPrincipal, primitive_iff_remove_principal hq]

theorem remove_principal_parity {q : ℕ} (hq : q.Prime) (u v : (ZMod q)ˣ) :
    (∑ χ ∈ nonPrincipal q,
        χ (-1) * χ (u : ZMod q) * star (χ (v : ZMod q))) =
      (if (u : ZMod q) = -(v : ZMod q) then ((q - 1 : ℕ) : ℂ) else 0) - 1 := by
  classical
  unfold nonPrincipal
  apply eq_sub_of_add_eq
  rw [← principal_parity_summand q u v]
  rw [Finset.sum_erase_add _ _ (Finset.mem_univ _), full_parity_orthogonality hq]

theorem parity_difference_on_units {q : ℕ} (hq : q.Prime) (ho : Odd q)
    (u v : (ZMod q)ˣ) :
    (∑ χ ∈ primitiveParity q 0, χ (u : ZMod q) * star (χ (v : ZMod q))) -
      (∑ χ ∈ primitiveParity q 1, χ (u : ZMod q) * star (χ (v : ZMod q))) =
        (if (u : ZMod q) = -(v : ZMod q) then ((q - 1 : ℕ) : ℂ) else 0) - 1 := by
  rw [parity_orthogonality q hq ho 0 u v, parity_orthogonality q hq ho 1 u v]
  norm_num
  split_ifs <;> ring

theorem unit_residue_of_not_dvd {q n : ℕ} (hq : q.Prime) (h : ¬q ∣ n) :
    IsUnit (n : ZMod q) := by
  let : Fact q.Prime := ⟨hq⟩
  exact isUnit_iff_ne_zero.mpr (fun hzero => h ((ZMod.natCast_eq_zero_iff n q).mp hzero))

/-- Formula (2.5) with integer representatives and the principal summand removed. -/
theorem signed_primitive_parity_kernel {q A B : ℕ} (hq : q.Prime)
    (hAB : ¬q ∣ A * B) :
    let u := (unit_residue_of_not_dvd hq (fun h => hAB (dvd_mul_of_dvd_left h B))).unit
    let v := (unit_residue_of_not_dvd hq (fun h => hAB (dvd_mul_of_dvd_right h A))).unit
    ((∑ χ ∈ nonPrincipal q,
      χ (-1) * χ (u : ZMod q) * star (χ (v : ZMod q))) / ((q : ℂ) - 2)) =
      (parityKernel q A B : ℂ) := by
  classical
  dsimp only
  rw [remove_principal_parity hq]
  simp only [IsUnit.unit_spec, residue_neg_iff_dvd, parityKernel, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_one]
  have hq1 : 1 ≤ q := by have := hq.two_le; omega
  rw [Nat.cast_sub hq1]
  by_cases h : q ∣ A + B <;> simp [h]

theorem parity_kernel_on_congruence {q A B : ℕ} (hq : 2 < q) (h : q ∣ A + B) :
    parityKernel q A B = 1 := by
  have hn : (q : ℝ) - 2 ≠ 0 := by
    have h' : (2 : ℝ) < q := by exact_mod_cast hq
    exact ne_of_gt (sub_pos.mpr h')
  rw [parityKernel, ite_eq_left h]
  rw [mul_one, show (q : ℝ) - 1 - 1 = (q : ℝ) - 2 by ring, div_self hn]

theorem parity_kernel_off_congruence {q A B : ℕ} (h : ¬q ∣ A + B) :
    parityKernel q A B = -1 / ((q : ℝ) - 2) := by simp [parityKernel, h]

theorem line_product_identity {q A B : ℤ} (h : A + B = 2 * q) :
    q ^ 2 - A * B = (A - q) ^ 2 := by
  linear_combination (norm := ring) -A * h

theorem line_product_le {q A B : ℕ} (h : A + B = 2 * q) :
    A * B ≤ q ^ 2 := by
  have h' : (A : ℤ) + B = 2 * q := by exact_mod_cast h
  have hsq := line_product_identity h'
  have hle : (A : ℤ) * B ≤ (q : ℤ) ^ 2 := by nlinarith
  exact_mod_cast hle

theorem line_product_eq {q A B : ℕ} (h : A + B = 2 * q) :
    A * B = q ^ 2 ↔ A = q ∧ B = q := by
  constructor
  · intro he
    have h' : (A : ℤ) + B = 2 * q := by exact_mod_cast h
    have he' : (A : ℤ) * B = (q : ℤ) ^ 2 := by exact_mod_cast he
    have hz : ((A : ℤ) - q) ^ 2 = 0 := by rw [← line_product_identity h', he', sub_self]
    have ha : (A : ℤ) = q := by nlinarith
    exact ⟨by exact_mod_cast ha, by omega⟩
  · rintro ⟨ha, hb⟩
    rw [ha, hb, pow_two]

theorem cutoff_preserves_line {q A B : ℕ} {X : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : A + B = 2 * q) (hX : (q : ℝ) ^ 2 ≤ X) (W : ℝ → ℝ)
    (hW : ∀ y : ℝ, 0 < y → y ≤ 1 → W y = 1) :
    W ((A : ℝ) * B / X) = 1 := by
  have hAB : (0 : ℝ) < (A : ℝ) * B := by positivity
  have hp : (A : ℝ) * B ≤ (q : ℝ) ^ 2 := by exact_mod_cast line_product_le h
  have hXpos : 0 < X := hAB.trans_le (hp.trans hX)
  exact hW _ (div_pos hAB hXpos) ((div_le_one hXpos).mpr (hp.trans hX))

theorem line_tail_vanishes {q A B : ℕ} {X : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : A + B = 2 * q) (hX : (q : ℝ) ^ 2 ≤ X) (W : ℝ → ℝ)
    (hW : ∀ y : ℝ, 0 < y → y ≤ 1 → W y = 1) (weight : ℝ) :
    weight * (1 - W ((A : ℝ) * B / X)) = 0 := by
  simp [cutoff_preserves_line hA hB h hX W hW]

/-- The congruence part and the principal subtraction of each finite detector sum. -/
theorem finite_principal_split {ι : Type} (S : Finset ι) (q : ℕ)
    (A B : ι → ℕ) (w : ι → ℝ) :
    (∑ i ∈ S, w i * parityKernel q (A i) (B i)) =
      ((q : ℝ) - 1) / ((q : ℝ) - 2) *
        (∑ i ∈ S, if q ∣ A i + B i then w i else 0) -
      (∑ i ∈ S, w i) / ((q : ℝ) - 2) := by
  classical
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold parityKernel
  split_ifs <;> ring

theorem odd_line_prime_power_two {p r i j : ℕ} (hp : p.Prime) (hr : r.Prime)
    (ho : Odd (p ^ i + r ^ j)) : p = 2 ∨ r = 2 := by
  by_contra! h
  have hpe := (hp.odd_of_ne_two h.1).pow (n := i)
  have hre := (hr.odd_of_ne_two h.2).pow (n := j)
  have he := hpe.add_odd hre
  exact (Nat.not_even_iff_odd.mpr ho) he

noncomputable def sigma (eta : ℝ) : ℝ := 1 / 2 + eta

/-- The physical-space inversion is an explicit analytic input. -/
structure ScalarDetectorInputs (error : ℝ → ℕ → ℝ) (detector model : ℕ → ℝ) : Prop where
  inversion : ∀ eta : ℝ, 0 < eta → eta < 1 / 16 →
    ∀ q : ℕ, q.Prime → Odd q →
      (2 * (q : ℝ)) ^ (2 * sigma eta) * error eta q = detector q - model q

/-- The detector model has a second, signed principal-character main term. -/
noncomputable def modelMain (q : ℝ) (singular mellin : ℝ) : ℝ :=
  (q - 1) / (q - 2) * (2 * q) * singular - (2 * q) ^ 2 / (q - 2) * mellin

def ScalarModelSpec (model singular : ℕ → ℝ) (mellin : ℝ) : Prop :=
  ∀ eta : ℝ, 0 < eta → eta < 1 / 16 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime → Odd q →
      |model q - modelMain q (singular (2*q)) mellin| ≤
        C * ((q : ℝ) ^ (1 / 4 : ℝ) + (q : ℝ) ^ (2 * eta))

theorem unnormalized_scalar_eta_independent {error : ℝ → ℕ → ℝ} {detector model : ℕ → ℝ}
    (input : ScalarDetectorInputs error detector model) (q : ℕ) (hq : q.Prime) (ho : Odd q)
    (eta zeta : ℝ) (he : 0 < eta) (he' : eta < 1 / 16)
    (hz : 0 < zeta) (hz' : zeta < 1 / 16) :
    (2 * (q : ℝ)) ^ (2 * sigma eta) * error eta q =
      (2 * (q : ℝ)) ^ (2 * sigma zeta) * error zeta q :=
  (input.inversion eta he he' q hq ho).trans (input.inversion zeta hz hz' q hq ho).symm

theorem normalization_exponent {q eta alpha eps : ℝ} (hq : 0 < q) :
    q ^ (1 - alpha + eps) / q ^ (2 * sigma eta) =
      q ^ (-2 * eta - alpha + eps) := by
  rw [← Real.rpow_sub hq]
  congr 1
  unfold sigma
  ring

theorem normalized_tail_ratio {q eta T : ℝ} (hq : 0 < q) :
    (T / (2 * q) ^ (2 * sigma eta)) / q ^ (-2 * eta) =
      2 ^ (-(2 * sigma eta)) * (T / q) := by
  have hp : (0 : ℝ) ≤ 2 := by norm_num
  rw [Real.mul_rpow hp hq.le]
  have he : 2 * sigma eta + (-2 * eta) = 1 := by unfold sigma; ring
  rw [div_div, mul_assoc, ← Real.rpow_add hq, he, Real.rpow_one, Real.rpow_neg hp]
  ring

theorem square_principal_tail_ratio {q eta Ic : ℝ} (hq : 2 < q) :
    ((-((2 * q) ^ 2 / (q - 2)) * Ic) / (2 * q) ^ (2 * sigma eta)) / q ^ (-2 * eta) =
      -(4 * 2 ^ (-(2 * sigma eta)) * Ic) * (q / (q - 2)) := by
  have hp : 0 < q := by linarith
  rw [normalized_tail_ratio hp]
  field_simp [ne_of_gt hp, sub_ne_zero.mpr (ne_of_gt hq)]
  ring

theorem normalized_tail_small_iff (T : ℝ → ℝ) (eta : ℝ) :
    Tendsto (fun q : ℝ => (T q / (2*q) ^ (2*sigma eta)) / q ^ (-2*eta)) atTop (𝓝 0) ↔
      Tendsto (fun q : ℝ => T q / q) atTop (𝓝 0) := by
  let c : ℝ := 2 ^ (-(2 * sigma eta))
  have hc : 0 < c := by positivity
  have he : (fun q : ℝ => (T q / (2*q) ^ (2*sigma eta)) / q ^ (-2*eta)) =ᶠ[atTop]
      (fun q : ℝ => c * (T q / q)) :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hq => normalized_tail_ratio hq
  constructor
  · intro ht
    have hh := (ht.congr' he).const_mul c⁻¹
    simpa only [mul_zero, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using hh
  · intro ht
    have hh := ht.const_mul c
    simpa only [mul_zero] using hh.congr' he.symm

theorem product_tail_support {q A B R : ℝ} (hq : 0 < q) (hR : 0 ≤ R)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hprod : q ^ 2 * R ^ 2 < A * B) :
    R < (A + B) / (2 * q) := by
  rw [lt_div_iff₀ (by positivity : 0 < 2 * q)]
  by_contra! h
  have hnon : 0 ≤ R * (2 * q) := by positivity
  have hsum : 0 ≤ A + B := by positivity
  have hc : (A + B) ^ 2 ≤ (R * (2 * q)) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (A - B)]

theorem log_cutoff_tail_support {q A B power : ℝ} (hq : 1 < q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hprod : q ^ 2 * (Real.log q) ^ power < A * B) :
    (Real.log q) ^ (power / 2) < (A + B) / (2 * q) := by
  have hl := Real.log_pos hq
  have hp : ((Real.log q) ^ (power / 2)) ^ (2 : ℕ) = (Real.log q) ^ power := by
    rw [pow_two, ← Real.rpow_add hl]
    congr 1
    ring
  exact product_tail_support (by linarith) (by positivity) hA hB (by rwa [hp])

theorem log_cutoff_decay {power c : ℝ} (hB : 0 < power) (hc : 0 < c) :
    Tendsto (fun q : ℝ => Real.exp (-c * (Real.log q) ^ (power/2))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (((tendsto_rpow_atTop (show 0 < power/2 by positivity)).comp
      Real.tendsto_log_atTop).const_mul_atTop_of_neg (neg_lt_zero.mpr hc))

/-- A supplied principal-tail envelope after the product cutoff yields the scalar little-o. -/
theorem log_cutoff_normalized_tail_small (T : ℝ → ℝ) (eta : ℝ)
    {power c C : ℝ} (hB : 0 < power) (hc : 0 < c)
    (bound : ∀ᶠ q : ℝ in atTop, |T q / q| ≤ C * Real.exp (-c * (Real.log q) ^ (power/2))) :
    Tendsto (fun q : ℝ => (T q / (2*q) ^ (2*sigma eta)) / q ^ (-2*eta)) atTop (𝓝 0) := by
  apply (normalized_tail_small_iff T eta).2
  have hlim := (log_cutoff_decay hB hc).const_mul C
  rw [mul_zero] at hlim
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [bound, Metric.tendsto_nhds.mp hlim ε hε] with q hq hq'
  rw [Real.dist_0_eq_abs] at hq' ⊢
  exact hq.trans_lt ((le_abs_self _).trans_lt hq')

theorem imbalance_count_bound {q P Q C alpha : ℝ} (hq : 0 < q)
    (hP : 0 ≤ P) (hQ : 0 < Q) (hC : 0 ≤ C) (hsize : P ≤ C * q)
    (hgap : q ^ alpha ≤ P / Q) :
    P * Q / q ≤ C ^ 2 * q ^ (1 - alpha) := by
  have hpow : 0 < q ^ alpha := Real.rpow_pos_of_pos hq _
  have hmul : q ^ alpha * Q ≤ P := (le_div_iff₀ hQ).mp hgap
  have hQ' : Q ≤ P / q ^ alpha := (le_div_iff₀ hpow).mpr (by simpa [mul_comm] using hmul)
  have hP' : P * P ≤ (C * q) * (C * q) :=
    mul_le_mul hsize hsize hP (by positivity)
  calc
    P * Q / q ≤ (P * (P / q ^ alpha)) / q :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ' hP) hq.le
    _ = (P * P) / (q ^ alpha * q) := by ring
    _ ≤ ((C * q) * (C * q)) / (q ^ alpha * q) :=
      div_le_div_of_nonneg_right hP' (by positivity)
    _ = C ^ 2 * q ^ (1 - alpha) := by
      rw [Real.rpow_sub hq, Real.rpow_one]
      field_simp [ne_of_gt hq, ne_of_gt hpow]

theorem imbalance_normalized {q P Q C eta alpha : ℝ} (hq : 0 < q)
    (hP : 0 ≤ P) (hQ : 0 < Q) (hC : 0 ≤ C) (hsize : P ≤ C * q)
    (hgap : q ^ alpha ≤ P / Q) :
    (P * Q / q) / q ^ (2 * sigma eta) ≤ C ^ 2 * q ^ (-2 * eta - alpha) := by
  calc
    _ ≤ (C ^ 2 * q ^ (1 - alpha)) / q ^ (2 * sigma eta) :=
      div_le_div_of_nonneg_right (imbalance_count_bound hq hP hQ hC hsize hgap) (by positivity)
    _ = _ := by
      rw [mul_div_assoc]
      simpa only [add_zero] using
        congrArg (fun t : ℝ => C ^ 2 * t) (normalization_exponent (eta := eta) (alpha := alpha)
          (eps := 0) hq)

theorem quadratic_exponential_envelope {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    t ^ 2 * Real.exp (-c * t) ≤ 2 / c ^ 2 := by
  have h : (c * t) ^ 2 / 2 ≤ Real.exp (c*t) := by
    have h₀ := Real.pow_div_factorial_le_exp (c*t) (mul_nonneg hc.le ht) 2
    norm_num [Nat.factorial] at h₀
    exact h₀
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-c*t)).le
  rw [← Real.exp_add, show c*t + -c*t = 0 by ring, Real.exp_zero] at h'
  apply (le_div_iff₀ (by positivity : 0 < c ^ 2)).2
  nlinarith only [h']

/-- Exponential detector decay absorbs the complete range of large product scales. -/
theorem imbalance_detector_decay {q P Q c eta alpha : ℝ} (hq : 0 < q)
    (hP : 0 ≤ P) (hQ : 0 < Q) (hc : 0 < c) (hgap : q ^ alpha ≤ P / Q) :
    ((P * Q / q) / q ^ (2 * sigma eta)) * Real.exp (-c * (P/q)) ≤
      (2 / c ^ 2) * q ^ (-2 * eta - alpha) := by
  have hsize : P ≤ (P / q) * q := by rw [div_mul_cancel₀ P hq.ne']
  have ht : 0 ≤ P / q := div_nonneg hP hq.le
  calc
    _ ≤ (P/q)^2 * q ^ (-2 * eta - alpha) * Real.exp (-c * (P/q)) :=
      mul_le_mul_of_nonneg_right (imbalance_normalized hq hP hQ ht hsize hgap)
        (Real.exp_pos _).le
    _ = ((P/q)^2 * Real.exp (-c * (P/q))) * q ^ (-2 * eta - alpha) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (quadratic_exponential_envelope hc ht) (by positivity)

end

end FareyGoldbach.N2QCoverageResidual.Detector

end

section

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction

namespace FareyGoldbach.N2QCoverageResidual.Arithmetic

noncomputable section

open ArithmeticFunction
open scoped Classical

local notation "μ" => ArithmeticFunction.moebius

/-! Finite coprimality, progressions, and the zero-frequency Euler coefficients. -/

theorem coprime_mask (a b : ℕ) :
    (∑ d ∈ (a.gcd b).divisors, μ d) = if a.Coprime b then 1 else 0 := by
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

theorem squarefree_gcd_masks (g a b : ℕ) :
    μ (g * a) * μ (g * b) =
      if Squarefree g ∧ g.Coprime a ∧ g.Coprime b then μ a * μ b else 0 := by
  classical
  by_cases h : Squarefree g ∧ g.Coprime a ∧ g.Coprime b
  · rw [ite_eq_left h, isMultiplicative_moebius.map_mul_of_coprime h.2.1,
      isMultiplicative_moebius.map_mul_of_coprime h.2.2]
    calc
      μ g * μ a * (μ g * μ b) = μ g ^ 2 * (μ a * μ b) := by ring
      _ = _ := by rw [moebius_sq_eq_one_of_squarefree h.1, one_mul]
  · rw [ite_eq_right h]
    by_contra hn
    have ha := moebius_ne_zero_iff_squarefree.mp (left_ne_zero_of_mul hn)
    have hb := moebius_ne_zero_iff_squarefree.mp (right_ne_zero_of_mul hn)
    exact h ⟨ha.squarefree_of_dvd (dvd_mul_right g a), Nat.coprime_of_squarefree_mul ha,
      Nat.coprime_of_squarefree_mul hb⟩

theorem gcd_compatible {d e m n H : ℕ} (h : d * m + e * n = H) :
    d.gcd e ∣ H := by
  rw [← h]
  exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left d e) _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right d e) _)

theorem divisor_of_twice_prime_below {q d : ℕ} (hq : q.Prime) (hd : d < q)
    (h : d ∣ 2 * q) : d = 1 ∨ d = 2 := by
  have hqnd : ¬ q ∣ d := by
    have hdpos : 0 < d := by
      by_contra! hd0
      have hz : q = 0 := by simpa [Nat.eq_zero_of_le_zero hd0] using h
      exact hq.ne_zero hz
    intro hdiv
    exact (not_le_of_gt hd) (Nat.le_of_dvd hdpos hdiv)
  have hcop : q.Coprime d := (hq.coprime_iff_not_dvd).mpr hqnd
  apply (Nat.dvd_prime Nat.prime_two).1
  exact hcop.symm.dvd_of_dvd_mul_right h

theorem small_strip_gcds {q d e : ℕ} (hq : q.Prime) (he : e < q)
    (hg : d.gcd e ∣ 2 * q) (hepos : 0 < e) :
    (d.gcd e = 1 ∨ d.gcd e = 2) ∧
      (Nat.gcd (2 * q / d.gcd e) (e / d.gcd e) = 1 ∨
        Nat.gcd (2 * q / d.gcd e) (e / d.gcd e) = 2) := by
  let g := d.gcd e
  let c := (2 * q / g).gcd (e / g)
  have hg_le : g ≤ e := Nat.le_of_dvd hepos (Nat.gcd_dvd_right d e)
  have hc_le : c ≤ e := by
    have hdiv : c ∣ e / g := Nat.gcd_dvd_right _ _
    have hquot := Nat.div_pos hg_le (Nat.gcd_pos_of_pos_right d hepos)
    exact (Nat.le_of_dvd hquot hdiv).trans (Nat.div_le_self _ _)
  have hc_dvd : c ∣ 2 * q :=
    dvd_trans (Nat.gcd_dvd_left (2*q/g) (e/g)) (Nat.div_dvd_of_dvd hg)
  exact ⟨divisor_of_twice_prime_below hq (hg_le.trans_lt he) hg,
    divisor_of_twice_prime_below hq (hc_le.trans_lt he) hc_dvd⟩

/-- The two factors removed in the strip exhaust the common factor with 2. -/
theorem small_strip_factorization {q d e : ℕ} (hq : q.Prime) (he : e < q)
    (hepos : 0 < e) (hg : d.gcd e ∣ 2*q) :
    d.gcd e * (2*q / d.gcd e).gcd (e / d.gcd e) = Nat.gcd 2 e := by
  let g := d.gcd e
  have h₁ : g * (2*q / g) = 2*q := Nat.mul_div_cancel' hg
  have h₂ : g * (e / g) = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
  change g * (2*q/g).gcd (e/g) = Nat.gcd 2 e
  rw [← Nat.gcd_mul_left, h₁, h₂]
  apply Nat.dvd_antisymm
  · have hlt : (2*q).gcd e < q :=
      (Nat.le_of_dvd hepos (Nat.gcd_dvd_right (2*q) e)).trans_lt he
    have hd : (2*q).gcd e ∣ 2 := by
      rcases divisor_of_twice_prime_below hq hlt (Nat.gcd_dvd_left (2*q) e) with h | h
      · exact h.symm ▸ one_dvd 2
      · exact h.symm ▸ (dvd_rfl : (2 : ℕ) ∣ 2)
    exact Nat.dvd_gcd hd (Nat.gcd_dvd_right (2*q) e)
  · exact Nat.dvd_gcd ((Nat.gcd_dvd_left 2 e).trans (dvd_mul_right 2 q))
      (Nat.gcd_dvd_right 2 e)

/-- Passing from the possibly nonunit right-hand side to its unit progression. -/
theorem nonunit_strip_reduction {a b C m : ℕ} (hb : 0 < b) (hab : a.Coprime b) :
    let c := C.gcd b
    (a * m ≡ C [MOD b]) ↔ ∃ k : ℕ, m = c * k ∧ a * k ≡ C / c [MOD b / c] := by
  dsimp only
  let c := C.gcd b
  have hcb : c ∣ b := Nat.gcd_dvd_right _ _
  have hcC : c ∣ C := Nat.gcd_dvd_left _ _
  have hc : 0 < c := Nat.gcd_pos_of_pos_right C hb
  have hcop : c.Coprime a := (hab.coprime_dvd_right hcb).symm
  have hbe : c * (b / c) = b := Nat.mul_div_cancel' hcb
  have hCe : c * (C / c) = C := Nat.mul_div_cancel' hcC
  constructor
  · intro h
    have hzero : C ≡ 0 [MOD c] := Nat.modEq_zero_iff_dvd.mpr hcC
    have ham : c ∣ a * m := Nat.modEq_zero_iff_dvd.mp ((h.of_dvd hcb).trans hzero)
    obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_left ham
    refine ⟨k, hk, Nat.ModEq.mul_left_cancel' hc.ne' ?_⟩
    rw [hbe, hCe, mul_left_comm, ← hk]
    exact h
  · rintro ⟨k, rfl, hk⟩
    have h := hk.mul_left' c
    rwa [hbe, hCe, ← mul_left_comm] at h

theorem reduced_rhs_coprime {C b : ℕ} (hb : 0 < b) :
    (C / C.gcd b).Coprime (b / C.gcd b) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right C hb)

theorem exceptional_conductor_gcd {b v C k q : ℕ} (hv : 0 < v)
    (hk : 0 < k) (hq : q.Prime) (hn : ¬q ∣ b) (hC : C ∣ k * q) :
    b.gcd (v * C) ≤ k * v := by
  have hcop := ((hq.coprime_iff_not_dvd).mpr hn).symm
  have hd : b.gcd C ∣ k :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_left b C)).dvd_of_dvd_mul_right
      ((Nat.gcd_dvd_right b C).trans hC)
  have hprod : b.gcd (v*C) ∣ v*k :=
    (gcd_mul_dvd_mul_gcd b v C).trans (Nat.mul_dvd_mul (Nat.gcd_dvd_right b v) hd)
  simpa only [mul_comm v k] using Nat.le_of_dvd (Nat.mul_pos hv hk) hprod

theorem nonunit_character_projector (b : ℕ) [NeZero b] (u v w : (ZMod b)ˣ) :
    (∑ χ : DirichletCharacter ℂ b,
      χ (u : ZMod b) * χ (v : ZMod b) * star (χ (w : ZMod b))) =
      if (u : ZMod b) * (v : ZMod b) = (w : ZMod b) then (b.totient : ℂ) else 0 := by
  classical
  calc
    _ = ∑ χ : DirichletCharacter ℂ b, χ (w : ZMod b)⁻¹ * χ ((u : ZMod b) * (v : ZMod b)) := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [map_mul, MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
      exact mul_comm _ _
    _ = _ := by
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ w.isUnit]
      simp only [eq_comm (a := (w : ZMod b))]

theorem inverse_reciprocity_divisibility {a b : ℕ} (hab : a.Coprime b) (x y : ℤ)
    (hx : (b : ℤ) ∣ (a : ℤ) * x - 1) (hy : (a : ℤ) ∣ (b : ℤ) * y - 1) :
    (a : ℤ) * (b : ℤ) ∣ (a : ℤ) * x + (b : ℤ) * y - 1 := by
  have h₁ : (a : ℤ) ∣ (a : ℤ) * x + (b : ℤ) * y - 1 := by
    convert Int.dvd_add (Int.dvd_mul_right (a : ℤ) x) hy using 1
    ring
  have h₂ : (b : ℤ) ∣ (a : ℤ) * x + (b : ℤ) * y - 1 := by
    convert Int.dvd_add hx (Int.dvd_mul_right (b : ℤ) y) using 1
    ring
  have hl : ((a : ℤ).lcm (b : ℤ) : ℤ) = (a : ℤ) * (b : ℤ) := by
    rw [Int.lcm]
    exact_mod_cast hab.lcm_eq_mul
  rw [← hl]
  exact Int.coe_lcm_dvd h₁ h₂

theorem inverse_reciprocity_phase {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (x y v : ℤ)
    (hx : (b : ℤ) ∣ (a : ℤ) * x - 1) (hy : (a : ℤ) ∣ (b : ℤ) * y - 1) :
    ∃ k : ℤ, (v : ℚ) * x / b =
      -(v : ℚ) * y / a + (v : ℚ) / ((a : ℚ) * b) + k := by
  obtain ⟨j, hj⟩ := inverse_reciprocity_divisibility hab x y hx hy
  refine ⟨v * j, ?_⟩
  have he : (a : ℚ) * x + (b : ℚ) * y - 1 = (a : ℚ) * b * j := by exact_mod_cast hj
  have ha' : (a : ℚ) ≠ 0 := by positivity
  have hb' : (b : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp [ha', hb']
  linear_combination (v : ℚ) * he

noncomputable def additivePhase (t : ℚ) : ℂ := Complex.exp ((t : ℂ) * (2 * Real.pi * Complex.I))

theorem inverse_reciprocity_exp {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (x y v : ℤ)
    (hx : (b : ℤ) ∣ (a : ℤ) * x - 1) (hy : (a : ℤ) ∣ (b : ℤ) * y - 1) :
    additivePhase ((v : ℚ) * x / b) =
      additivePhase (-(v : ℚ) * y / a) * additivePhase ((v : ℚ) / ((a : ℚ) * b)) := by
  obtain ⟨k, hk⟩ := inverse_reciprocity_phase ha hb hab x y v hx hy
  rw [hk]
  unfold additivePhase
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
    add_mul, Complex.exp_add]

theorem progression_inverse {a b C m x : ℤ} (hx : a * x ≡ 1 [ZMOD b]) :
    (a * m ≡ C [ZMOD b]) ↔ m ≡ C * x [ZMOD b] := by
  constructor
  · intro h
    calc
      m ≡ a * x * m [ZMOD b] := by simpa only [one_mul] using hx.symm.mul_right m
      _ ≡ C * x [ZMOD b] := by simpa only [mul_right_comm a x m] using h.mul_right x
  · intro h
    calc
      a * m ≡ a * (C * x) [ZMOD b] := h.mul_left a
      _ ≡ C [ZMOD b] := by
        rw [mul_left_comm a C x]
        simpa only [mul_one] using hx.mul_left C

theorem progression_iff {a b C m x : ℤ} (hb : 0 < b) (hinside : a * m < C)
    (hx : a * x ≡ 1 [ZMOD b]) :
    (m ≡ C * x [ZMOD b]) ↔ ∃! n : ℤ, 0 < n ∧ a * m + b * n = C := by
  rw [← progression_inverse hx]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.dvd
    have hpos : 0 < n := by
      have : 0 < b * n := by linarith
      exact pos_of_mul_pos_right this hb.le
    refine ⟨n, ⟨hpos, by linarith⟩, ?_⟩
    intro n' hn'
    have heq : b * n' = b * n := by linarith [hn'.2]
    exact mul_left_cancel₀ hb.ne' heq
  · rintro ⟨n, hn, _⟩
    apply Int.modEq_iff_dvd.mpr
    exact ⟨n, by linarith [hn.2]⟩

theorem reflected_slope_param {a b C d e d₀ e₀ : ℤ} (hb : 0 < b)
    (hab : b.gcd a = 1) (h₀ : a * d₀ + b * e₀ = C) :
    a * d + b * e = C ↔ ∃! j : ℤ, d = d₀ + b * j ∧ e = e₀ - a * j := by
  constructor
  · intro h
    have hd : b ∣ a * (d - d₀) := ⟨e₀ - e, by linarith only [h, h₀, mul_sub a d d₀, mul_sub b e₀ e]⟩
    obtain ⟨j, hj⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one hd hab
    have hd' : d = d₀ + b * j := by linarith
    have he' : e = e₀ - a * j := by
      apply mul_left_cancel₀ hb.ne'
      calc
        b * e = C - a * d := by linarith
        _ = b * (e₀ - a * j) := by rw [hd', ← h₀]; ring
    refine ⟨j, ⟨hd', he'⟩, ?_⟩
    intro j' hj'
    exact mul_left_cancel₀ hb.ne' (by linarith [hj'.1])
  · rintro ⟨j, ⟨rfl, rfl⟩, _⟩
    linear_combination h₀

/-- The reduced progression has integer step e/g; this is its rational reciprocal density. -/
def fibreDensityQ (H d e : ℕ) : ℚ := (H : ℚ) * (d.gcd e : ℚ) / ((d : ℚ) * e)

noncomputable def fibreDensityR (H d e : ℕ) : ℝ :=
  (H : ℝ) * (d.gcd e : ℝ) / ((d : ℝ) * e)

theorem fibre_density_coe (H d e : ℕ) :
    (fibreDensityQ H d e : ℝ) = fibreDensityR H d e := by
  simp [fibreDensityQ, fibreDensityR]

theorem fibre_spacing_mul_density {H d e : ℕ} (hH : 0 < H) (hd : 0 < d) (he : 0 < e) :
    ((d : ℚ) * (e / d.gcd e : ℕ) / H) * fibreDensityQ H d e = 1 := by
  have hg := Nat.gcd_pos_of_pos_right d he
  have hge : ((d.gcd e : ℕ) : ℚ) * ((e / d.gcd e : ℕ) : ℚ) = e := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
  have hH' : (H : ℚ) ≠ 0 := by positivity
  have hd' : (d : ℚ) ≠ 0 := by positivity
  have he' : (e : ℚ) ≠ 0 := by positivity
  unfold fibreDensityQ
  field_simp
  linear_combination hge

/-! The two-variable Euler coefficient calculation is performed over rational numbers. -/

def localAlpha (z : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => -z
  | _ + 2 => 0

def localBeta (z t : ℚ) : ℕ → ℕ → ℚ
  | 0, 0 => 1
  | i + 1, j + 1 => t * z ^ (i + 1) * z ^ (j + 1)
  | _, _ => 0

def localNumerator (z t : ℚ) : ℕ → ℕ → ℚ
  | 0, 0 => 1
  | 1, 0 => -z
  | 0, 1 => -z
  | 1, 1 => (t + 1) * z ^ 2
  | _, _ => 0

private theorem localAlpha_sum (z : ℚ) (f : ℕ → ℚ) (i : ℕ) :
    (∑ a ∈ Finset.range (i + 1), localAlpha z a * f (i - a)) =
      f i - (if i = 0 then 0 else z * f (i - 1)) := by
  cases i with
  | zero => simp [localAlpha]
  | succ i =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp [localAlpha, Nat.add_assoc]
    ring

theorem zero_local_coefficients (z t : ℚ) (i j : ℕ) :
    (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
      localAlpha z a * (localAlpha z b * localBeta z t (i - a) (j - b))) =
      localNumerator z t i j := by
  calc
    _ = ∑ a ∈ Finset.range (i + 1), localAlpha z a *
        (localBeta z t (i - a) j -
          (if j = 0 then 0 else z * localBeta z t (i - a) (j - 1))) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.mul_sum, localAlpha_sum z (localBeta z t (i - a)) j]
    _ = _ := by
      rw [localAlpha_sum z (fun k => localBeta z t k j -
        (if j = 0 then 0 else z * localBeta z t k (j - 1))) i]
      rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
        simp [localBeta, localNumerator, pow_succ] <;> ring

theorem zero_local_mixed_prime (p : ℕ) (hp : p.Prime) (H : ℕ) :
    localNumerator ((p : ℚ)⁻¹) ((p : ℚ) * (if p ∣ H then 1 else 0) - 1) 1 1 =
      (if p ∣ H then 1 else 0) / (p : ℚ) := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases h : p ∣ H
  · simp [localNumerator, h, div_eq_mul_inv]
    field_simp
  · simp [localNumerator, h]

/-- Multiplying the local convolutions gives the finite Euler product on prime exponents. -/
theorem zero_coefficient_convolution {ι : Type} [Fintype ι] [DecidableEq ι]
    (z t : ι → ℚ) (i j : ι → ℕ) :
    (∏ p, localNumerator (z p) (t p) (i p) (j p)) =
      ∑ ab : ∀ p, Fin (i p + 1) × Fin (j p + 1),
        ∏ p, localAlpha (z p) (ab p).1.val *
          (localAlpha (z p) (ab p).2.val *
            localBeta (z p) (t p) (i p - (ab p).1.val) (j p - (ab p).2.val)) := by
  classical
  rw [← Fintype.prod_sum (fun (p : ι) (ab : Fin (i p + 1) × Fin (j p + 1)) =>
    localAlpha (z p) ab.1.val *
      (localAlpha (z p) ab.2.val *
        localBeta (z p) (t p) (i p - ab.1.val) (j p - ab.2.val)))]
  apply Finset.prod_congr rfl
  intro p _
  rw [← zero_local_coefficients, Fintype.sum_prod_type]
  simp_rw [Finset.sum_range]

set_option maxHeartbeats 1500000 in
/-- Actual divisor indices are the bounded prime-exponent indices in the Euler expansion. -/
theorem divisor_factorization_reindex {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0)
    (f : ℕ → ℕ → ℚ) :
    (∑ a ∈ d.divisors, ∑ b ∈ e.divisors, f a b) =
      ∑ s ∈ Finset.Iic d.factorization, ∑ t ∈ Finset.Iic e.factorization,
        f (s.prod (· ^ ·)) (t.prod (· ^ ·)) := by
  rw [Nat.divisors_eq_map_attach_Iic_factorization_prod_pow hd,
    Nat.divisors_eq_map_attach_Iic_factorization_prod_pow he]
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
  calc
    _ = ∑ a ∈ (Finset.Iic d.factorization).attach, ∑ t ∈ Finset.Iic e.factorization,
      f (a.val.prod (· ^ ·)) (t.prod (· ^ ·)) := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_attach (Finset.Iic e.factorization)
          (fun t => f (a.val.prod (· ^ ·)) (t.prod (· ^ ·)))
    _ = _ := Finset.sum_attach (Finset.Iic d.factorization) (fun s =>
      ∑ t ∈ Finset.Iic e.factorization, f (s.prod (· ^ ·)) (t.prod (· ^ ·)))

/-- Logarithmic weights after the finite change of variables d=i*m. -/
noncomputable def zeroCutoffWeight (Y i : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (Y / i), (μ m : ℝ) * Real.log (i * m : ℕ) / (m : ℝ)

theorem zero_cutoff_convolution (Y Z : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 Y, ∑ j ∈ Finset.Icc 1 Z,
      g i j * zeroCutoffWeight Y i * zeroCutoffWeight Z j) =
    ∑ i ∈ Finset.Icc 1 Y, ∑ j ∈ Finset.Icc 1 Z,
      ∑ m ∈ Finset.Icc 1 (Y / i), ∑ n ∈ Finset.Icc 1 (Z / j),
        (g i j * ((μ m : ℝ) * Real.log (i*m : ℕ) / (m : ℝ))) *
          ((μ n : ℝ) * Real.log (j*n : ℕ) / (n : ℝ)) := by
  unfold zeroCutoffWeight
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_comm

end

end FareyGoldbach.N2QCoverageResidual.Arithmetic

end

section

namespace FareyGoldbach.N2QCoverageResidual.Arithmetic

noncomputable section

open ArithmeticFunction
open scoped BigOperators ArithmeticFunction Classical

local notation "μ" => ArithmeticFunction.moebius
local notation "ζ" => ArithmeticFunction.zeta

private theorem moebius_high_prime_power {p : ℕ} (hp : p.Prime) (i : ℕ) :
    μ (p ^ (i + 2)) = 0 := by
  rw [moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]

/-- The local numerator is the Möbius-weighted, compatible gcd term of the zero mode. -/
theorem zero_local_numerator_actual {p : ℕ} (hp : p.Prime) (H i j : ℕ) :
    localNumerator ((p : ℚ)⁻¹) ((p : ℚ) * (if p ∣ H then 1 else 0) - 1) i j =
      if p ^ min i j ∣ H then
        (μ (p ^ i) : ℚ) * (μ (p ^ j) : ℚ) * (p : ℚ) ^ min i j /
          ((p : ℚ) ^ i * (p : ℚ) ^ j)
      else 0 := by
  rcases i with _ | _ | i <;> rcases j with _ | _ | j
  · simp [localNumerator]
  · simp [localNumerator, moebius_apply_prime hp, div_eq_mul_inv]
  · simp [localNumerator, moebius_high_prime_power hp]
  · simp [localNumerator, moebius_apply_prime hp, div_eq_mul_inv]
  · rw [zero_local_mixed_prime p hp H]
    by_cases h : p ∣ H
    · simp [h, moebius_apply_prime hp]
    · simp [h]
  · simp [localNumerator, moebius_high_prime_power hp]
  · simp [localNumerator, moebius_high_prime_power hp]
  · simp [localNumerator, moebius_high_prime_power hp]
  · simp [localNumerator, moebius_high_prime_power hp]

/-- The numerator of the exact unrestricted rational zero-density coefficient. -/
def rawZeroKernel (H d e : ℕ) : ℚ :=
  if d.gcd e ∣ H then (μ d : ℚ) * (μ e : ℚ) * (d.gcd e : ℚ) else 0

/-- The logarithm-free rational coefficient in the paper's zero mode. -/
def zeroKernelQ (H d e : ℕ) : ℚ := rawZeroKernel H d e / ((d : ℚ) * (e : ℚ))

def zeroKernelLeft (H e : ℕ) : ArithmeticFunction ℚ :=
  ⟨fun d => rawZeroKernel H d e, by simp [rawZeroKernel]⟩

def zeroKernelRightSum (H d : ℕ) : ArithmeticFunction ℚ :=
  ⟨fun e => (zeroKernelLeft H e * (ζ : ArithmeticFunction ℚ)) d, by
    rw [coe_mul_zeta_apply]
    have hz (a : ℕ) : zeroKernelLeft H 0 a = 0 := by simp [zeroKernelLeft, rawZeroKernel]
    simp [hz]⟩

/-- The concrete Euler coefficient, obtained by finite divisor summation in both axes. -/
def rawEulerCoefficient (H d e : ℕ) : ℚ :=
  (zeroKernelRightSum H d * (ζ : ArithmeticFunction ℚ)) e

def eulerCoefficientQ (H d e : ℕ) : ℚ :=
  rawEulerCoefficient H d e / ((d : ℚ) * (e : ℚ))

theorem rawEulerCoefficient_divisors (H d e : ℕ) :
    rawEulerCoefficient H d e = ∑ a ∈ d.divisors, ∑ b ∈ e.divisors, rawZeroKernel H a b := by
  unfold rawEulerCoefficient
  rw [coe_mul_zeta_apply]
  change (∑ b ∈ e.divisors, (zeroKernelLeft H b * (ζ : ArithmeticFunction ℚ)) d) = _
  simp_rw [coe_mul_zeta_apply]
  exact Finset.sum_comm

private def rawPrimeNumerator (t : ℚ) : ℕ → ℕ → ℚ
  | 0, 0 => 1
  | 0, 1 | 1, 0 => -1
  | 1, 1 => t
  | _, _ => 0

private theorem rawZeroKernel_prime_power {p : ℕ} (hp : p.Prime) (H i j : ℕ) :
    rawZeroKernel H (p ^ i) (p ^ j) =
      rawPrimeNumerator ((p : ℚ) * (if p ∣ H then 1 else 0)) i j := by
  rcases i with _ | _ | i <;> rcases j with _ | _ | j
  all_goals
    simp [rawZeroKernel, rawPrimeNumerator, moebius_apply_prime hp, moebius_high_prime_power hp]

private theorem sum_range_two_active (f : ℕ → ℚ) (hf : ∀ i, f (i + 2) = 0) (n : ℕ) :
    (∑ a ∈ Finset.range (n + 1), f a) = f 0 + (if n = 0 then 0 else f 1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hz : (∑ a ∈ Finset.range n, f (1 + (a + 1))) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      rw [show 1 + (a + 1) = a + 2 by omega, hf]
    simp [hz, add_comm]

private theorem rawEulerCoefficient_prime_power {p : ℕ} (hp : p.Prime) (H i j : ℕ) :
    rawEulerCoefficient H (p ^ i) (p ^ j) =
      if i = 0 then (if j = 0 then 1 else 0)
      else if j = 0 then 0 else (p : ℚ) * (if p ∣ H then 1 else 0) - 1 := by
  rw [rawEulerCoefficient_divisors, Nat.sum_divisors_prime_pow hp]
  simp_rw [Nat.sum_divisors_prime_pow hp, rawZeroKernel_prime_power hp]
  let t : ℚ := (p : ℚ) * (if p ∣ H then 1 else 0)
  change (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
    rawPrimeNumerator t a b) = _
  have hs (a : ℕ) :
      (∑ b ∈ Finset.range (j + 1), rawPrimeNumerator t a b) =
        rawPrimeNumerator t a 0 + (if j = 0 then 0 else rawPrimeNumerator t a 1) :=
    sum_range_two_active _ (fun b => by rcases a with _ | _ | a <;> rfl) j
  simp_rw [hs]
  have hstep (a : ℕ) : rawPrimeNumerator t (a + 2) 0 +
      (if j = 0 then 0 else rawPrimeNumerator t (a + 2) 1) = 0 := by
    simp [rawPrimeNumerator]
  rw [sum_range_two_active _ hstep i]
  cases i <;> cases j <;> simp [rawPrimeNumerator, t]
  ring

/-- This concrete coefficient has the Euler factor stated in Appendix A at every prime. -/
theorem eulerCoefficientQ_prime_power {p : ℕ} (hp : p.Prime) (H i j : ℕ) :
    eulerCoefficientQ H (p ^ i) (p ^ j) =
      localBeta ((p : ℚ)⁻¹) ((p : ℚ) * (if p ∣ H then 1 else 0) - 1) i j := by
  unfold eulerCoefficientQ
  rw [rawEulerCoefficient_prime_power hp]
  simp only [Nat.cast_pow]
  rcases i with _ | i <;> rcases j with _ | j <;>
    simp [localBeta, div_eq_mul_inv, inv_pow, mul_assoc, mul_left_comm, mul_comm]

private theorem zeta_mu_cancel (F : ArithmeticFunction ℚ) (n : ℕ) :
    (∑ a ∈ n.divisors, (F * (ζ : ArithmeticFunction ℚ)) a * (μ (n/a) : ℚ)) = F n := by
  rw [← Nat.sum_divisorsAntidiagonal (fun a b =>
    (F * (ζ : ArithmeticFunction ℚ)) a * (μ b : ℚ))]
  change (((F * (ζ : ArithmeticFunction ℚ)) * (μ : ArithmeticFunction ℚ)) n) = F n
  rw [mul_assoc, coe_zeta_mul_coe_moebius, mul_one]

private theorem raw_zero_convolution (H d e : ℕ) :
    (∑ a ∈ d.divisors, ∑ b ∈ e.divisors,
      rawEulerCoefficient H a b * (μ (d/a) : ℚ) * (μ (e/b) : ℚ)) = rawZeroKernel H d e := by
  simp_rw [mul_right_comm (rawEulerCoefficient H _ _) (μ (d / _) : ℚ), ← Finset.sum_mul]
  simp_rw [rawEulerCoefficient, zeta_mu_cancel]
  change (∑ a ∈ d.divisors,
    (zeroKernelLeft H e * (ζ : ArithmeticFunction ℚ)) a * (μ (d/a) : ℚ)) = _
  rw [zeta_mu_cancel]
  rfl

/-- The concrete two-divisor convolution of (3.2), before insertion of logarithmic weights. -/
theorem actual_zero_coefficient_convolution (H d e : ℕ) :
    zeroKernelQ H d e = ∑ a ∈ d.divisors, ∑ b ∈ e.divisors,
      eulerCoefficientQ H a b * ((μ (d/a) : ℚ) / ((d/a : ℕ) : ℚ)) *
        ((μ (e/b) : ℚ) / ((e/b : ℕ) : ℚ)) := by
  unfold zeroKernelQ eulerCoefficientQ
  rw [← raw_zero_convolution H d e]
  simp only [div_eq_mul_inv]
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨had, hd⟩ := Nat.mem_divisors.mp ha
  obtain ⟨hbe, he⟩ := Nat.mem_divisors.mp hb
  have hda : (a : ℚ) * ((d/a : ℕ) : ℚ) = (d : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' had
  have heb : (b : ℚ) * ((e/b : ℕ) : ℚ) = (e : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' hbe
  rw [← hda, ← heb]
  simp [mul_assoc, mul_left_comm, mul_comm]

end

end FareyGoldbach.N2QCoverageResidual.Arithmetic

end

section

set_option autoImplicit false

namespace FareyGoldbach.N2QCoverageResidual.Geometry

noncomputable section

open Set Filter Spectral3422 SpectralNineEighths
open scoped Topology

/-! ## The ordered frontier and strict cutoff parents -/

/-- The ordered frontier of the downward completion in (4.2). -/
def F (r : ℝ) : ℝ :=
  if r ≤ 2 / 5 then 3 / 5
  else if r ≤ 5 / 9 then (5 - 2 * r) / 7
  else if r ≤ 25 / 44 then (5 - 4 * r) / 5
  else if r ≤ 421 / 726 then 6 / 11
  else if r ≤ 1768 / 3037 then (542 - 264 * r) / 713
  else (4 - 5 * r) / 2

def unitSquare : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1).prod (Icc 0 1)

def spectralCovered : Set (ℝ × ℝ) :=
  {p ∈ unitSquare | max p.1 p.2 < 2 / 3 ∧ min p.1 p.2 < F (max p.1 p.2)}

def spectralClosed : Set (ℝ × ℝ) :=
  {p ∈ unitSquare | max p.1 p.2 ≤ 2 / 3 ∧ min p.1 p.2 ≤ F (max p.1 p.2)}

def grhCovered : Set (ℝ × ℝ) := {p ∈ unitSquare | min p.1 p.2 < 1 / 2}

def residualRegion : Set (ℝ × ℝ) :=
  {p ∈ unitSquare |
    (5 / 9 ≤ max p.1 p.2 ∧ max p.1 p.2 < 3 / 5 ∧ F (max p.1 p.2) ≤ min p.1 p.2) ∨
    (3 / 5 ≤ max p.1 p.2 ∧ max p.1 p.2 ≤ 1 ∧ 1 / 2 ≤ min p.1 p.2)}

theorem frontier_joins :
    F (2 / 5) = 3 / 5 ∧ F (5 / 9) = 5 / 9 ∧ F (25 / 44) = 6 / 11 ∧
    F (421 / 726) = 6 / 11 ∧ F (1768 / 3037) = 1654 / 3037 := by
  norm_num [F]

theorem adjacent_affine_values :
    (3 / 5 : ℝ) = (5 - 2 * (2 / 5)) / 7 ∧
    (5 - 2 * (5 / 9 : ℝ)) / 7 = (5 - 4 * (5 / 9)) / 5 ∧
    (5 - 4 * (25 / 44 : ℝ)) / 5 = 6 / 11 ∧
    (6 / 11 : ℝ) = (542 - 264 * (421 / 726)) / 713 ∧
    (542 - 264 * (1768 / 3037 : ℝ)) / 713 = (4 - 5 * (1768 / 3037)) / 2 := by
  norm_num

theorem directed_envelope {r : ℝ} (hr : 2 / 5 ≤ r) :
    F r = directedUnionUpper3422 r := by
  rw [directedUnionUpper3422_eq_pieces]
  rcases eq_or_lt_of_le hr with rfl | hr
  · norm_num [F, directedUnionUpperPieces3422]
  · simp only [F, ite_eq_right hr.not_ge, directedUnionUpperPieces3422, upper3422Pieces]

private theorem frontier_eq_min (r : ℝ) : F r = min (3 / 5) (directedUnionUpper3422 r) := by
  rw [directedUnionUpper3422_eq_pieces]
  unfold F directedUnionUpperPieces3422 upper3422Pieces
  split_ifs <;> first
    | exact (min_eq_left (by linarith)).symm
    | exact (min_eq_right (by linarith)).symm

theorem continuous_F : Continuous F := by
  have he : F = fun r => min (3 / 5) (directedUnionUpper3422 r) :=
    funext frontier_eq_min
  rw [he]
  unfold directedUnionUpper3422 totalDirectedUpper oldUpper newUpper upper3422
  fun_prop

theorem continuousOn_F : ContinuousOn F (Icc 0 (2 / 3)) := continuous_F.continuousOn

theorem antitone_F : Antitone F := by
  intro x y h
  rw [frontier_eq_min y, frontier_eq_min x]
  unfold directedUnionUpper3422 totalDirectedUpper oldUpper newUpper upper3422
  repeat' first | apply min_le_min | apply max_le_max
  all_goals linarith

theorem antitoneOn_F : AntitoneOn F (Icc 0 (2 / 3)) := antitone_F.antitoneOn _

theorem frontier_boundaries :
    F (5 / 9) = 5 / 9 ∧ F (3 / 5) = 1 / 2 ∧ F (2 / 3) = 1 / 3 := by
  norm_num [F]

theorem lower_edge_lt_frontier {r : ℝ} (hl : 2 / 5 < r) (hr : r < 2 / 3) :
    1 - r < F r := by
  unfold F
  split_ifs <;> linarith

theorem below_frontier_of_lt_diagonal {r : ℝ} (hr : r < 5 / 9) : r < F r := by
  unfold F
  split_ifs <;> linarith

private theorem directed_bounds {a b : ℝ} (h : directedUnion3422 a b) :
    2 / 5 < a ∧ a < 2 / 3 ∧ b < 3 / 5 ∧ 1 < a + b := by
  unfold directedUnion3422 directedTotal directedOld at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨h₀, h₁, h₂⟩ := h
    exact ⟨by linarith, by linarith, by linarith, h₀⟩
  · obtain ⟨h₀, h₁, h₂, h₃⟩ := h
    exact ⟨by linarith, by linarith, by linarith, h₀⟩
  · obtain ⟨h₀, _, h₂, h₃⟩ := h
    exact ⟨by linarith, by linarith, by linarith, h₀⟩
  · obtain ⟨h₀, h₁, h₂, _⟩ := h
    exact ⟨by linarith, by linarith, by linarith, h₀⟩

theorem directed_below_envelope {r l : ℝ} (h : directedUnion3422 r l) :
    r < 2 / 3 ∧ l < F r := by
  obtain ⟨hlo, hhi, _, _⟩ := directed_bounds h
  rw [directed_envelope hlo.le]
  exact ⟨hhi, ((directedUnion3422_iff_upper r l).mp h).2⟩

theorem reflected_below_envelope {r l : ℝ} (hlr : l ≤ r)
    (h : directedUnion3422 l r) : r < 2 / 3 ∧ l < F r := by
  have hr := (directed_bounds h).2.2.1
  refine ⟨by linarith, ?_⟩
  by_cases hrs : r < 5 / 9
  · exact hlr.trans_lt (below_frontier_of_lt_diagonal hrs)
  have hrlo := le_of_not_gt hrs
  have hline : (5 - 7 * r) / 2 ≤ F r := by
    unfold F
    split_ifs <;> linarith
  apply lt_of_lt_of_le _ hline
  unfold directedUnion3422 directedTotal directedOld at h
  rcases h with ((h | h) | h) | h
  · linarith only [h.2.2, hrlo]
  · linarith only [h.2.2.1]
  · linarith only [h.2.2.1, hrlo]
  · linarith only [h.2.1, hrlo]

theorem directed_swap_iff (p : ℝ × ℝ) (hp : p ∈ unitSquare) :
    symmetric3422 p.1 p.2 ↔ p ∈ spectralCovered ∧ 1 < p.1 + p.2 := by
  obtain ⟨u, v⟩ := p
  change symmetric3422 u v ↔
    (((u, v) ∈ unitSquare ∧ max u v < 2 / 3 ∧ min u v < F (max u v)) ∧ 1 < u + v)
  unfold symmetric3422
  rcases le_total u v with h | h
  · rw [max_eq_right h, min_eq_left h]
    constructor
    · rintro (hd | hd)
      · exact ⟨⟨hp, reflected_below_envelope h hd⟩, (directed_bounds hd).2.2.2⟩
      · exact ⟨⟨hp, directed_below_envelope hd⟩, by
          simpa only [add_comm] using (directed_bounds hd).2.2.2⟩
    · rintro ⟨⟨_, _, hl⟩, hsum⟩
      have hleft : 2 / 5 ≤ v := by linarith
      apply Or.inr
      apply (directedUnion3422_iff_upper v u).mpr
      exact ⟨by linarith, directed_envelope hleft ▸ hl⟩
  · rw [max_eq_left h, min_eq_right h]
    constructor
    · rintro (hd | hd)
      · exact ⟨⟨hp, directed_below_envelope hd⟩, (directed_bounds hd).2.2.2⟩
      · exact ⟨⟨hp, reflected_below_envelope h hd⟩, by
          simpa only [add_comm] using (directed_bounds hd).2.2.2⟩
    · rintro ⟨⟨_, _, hl⟩, hsum⟩
      have hleft : 2 / 5 ≤ u := by linarith
      apply Or.inl
      apply (directedUnion3422_iff_upper u v).mpr
      exact ⟨by linarith, directed_envelope hleft ▸ hl⟩

theorem directed_swap_region :
    {p ∈ unitSquare | symmetric3422 p.1 p.2} =
      {p ∈ spectralCovered | 1 < p.1 + p.2} := by
  ext p
  change (p ∈ unitSquare ∧ symmetric3422 p.1 p.2) ↔
    (p ∈ spectralCovered ∧ 1 < p.1 + p.2)
  constructor
  · exact fun h => (directed_swap_iff p h.1).mp h.2
  · exact fun h => ⟨h.1.1, (directed_swap_iff p h.1.1).mpr h⟩

private theorem ordered_parent {r l : ℝ} (hr : r < 2 / 3) (hl : l < F r) (hl₀ : 0 ≤ l) :
    ∃ a b : ℝ, (a, b) ∈ unitSquare ∧ r < a ∧ l < b ∧ directedUnion3422 a b := by
  let m := max r (2 / 5)
  have hm : m < 2 / 3 := max_lt hr (by norm_num)
  have hml : l < F m := by
    rcases le_total r (2 / 5) with h | h
    · have he : F m = F r := by
        simp [m, max_eq_right h, F, ite_eq_left h]
      exact he.symm ▸ hl
    · simpa only [m, max_eq_left h] using hl
  have ho : IsOpen {a : ℝ | a < 2 / 3 ∧ l < F a} :=
    (isOpen_lt continuous_id continuous_const).inter (isOpen_lt continuous_const continuous_F)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ⟨hm, hml⟩)
  let a := m + ε / 2
  have ham : m < a := by dsimp [a]; linarith
  have hdist : dist a m < ε := by
    rw [Real.dist_eq, show a - m = ε / 2 by dsimp [a]; ring, abs_of_pos (by positivity)]
    linarith
  obtain ⟨ha, hla⟩ := hball hdist
  have hleft : 2 / 5 < a := (le_max_right _ _).trans_lt ham
  have hmax : max l (1 - a) < F a := max_lt hla (lower_edge_lt_frontier hleft ha)
  let b := (max l (1 - a) + F a) / 2
  have hlo : max l (1 - a) < b := by dsimp [b]; linarith
  have hhi : b < F a := by dsimp [b]; linarith
  have hb : l < b := (le_max_left _ _).trans_lt hlo
  have hFa : F a ≤ 3 / 5 := by rw [frontier_eq_min]; exact min_le_left _ _
  refine ⟨a, b, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    (le_max_left _ _).trans_lt ham, hb, (directedUnion3422_iff_upper a b).mpr ⟨?_, ?_⟩⟩
  · exact (le_max_right _ _).trans_lt hlo
  · exact directed_envelope hleft.le ▸ hhi

theorem spectralCovered_iff_dominated (p : ℝ × ℝ) (hp : p ∈ unitSquare) :
    p ∈ spectralCovered ↔ ∃ a b : ℝ, (a, b) ∈ unitSquare ∧
      p.1 < a ∧ p.2 < b ∧ symmetric3422 a b := by
  obtain ⟨u, v⟩ := p
  constructor
  · rintro ⟨_, hr, hl⟩
    have hl₀ : 0 ≤ min u v := le_min hp.1.1 hp.2.1
    obtain ⟨a, b, hab, hra, hlb, hd⟩ := ordered_parent hr hl hl₀
    rcases le_total u v with huv | hvu
    · exact ⟨b, a, ⟨hab.2, hab.1⟩, by simpa [min_eq_left huv] using hlb,
        by simpa [max_eq_right huv] using hra, Or.inr hd⟩
    · exact ⟨a, b, hab, by simpa [max_eq_left hvu] using hra,
        by simpa [min_eq_right hvu] using hlb, Or.inl hd⟩
  · rintro ⟨a, b, hab, hua, hvb, hd⟩
    have hparent := ((directed_swap_iff (a, b) hab).mp hd).1
    have hmax : max u v < max a b := max_lt
      (hua.trans_le (le_max_left _ _)) (hvb.trans_le (le_max_right _ _))
    have hmin : min u v < min a b := lt_min
      ((min_le_left _ _).trans_lt hua) ((min_le_right _ _).trans_lt hvb)
    exact ⟨hp, hmax.trans hparent.2.1,
      (hmin.trans hparent.2.2).trans_le (antitone_F hmax.le)⟩

/-- A strict directed cutoff parent with positive coordinate clearance. -/
def ParentWithMargin := {i : (ℝ × ℝ) × ℝ //
  i.1 ∈ unitSquare ∧ symmetric3422 i.1.1 i.1.2 ∧ 0 < i.2}

def parentNeighborhood (i : ParentWithMargin) : Set (ℝ × ℝ) :=
  {p | p.1 + i.1.2 < i.1.1.1 ∧ p.2 + i.1.2 < i.1.1.2}

private theorem finite_positive_lower_bound {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : ∃ δ > 0, ∀ i ∈ s, δ ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, zero_lt_one, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨δ, hδ, hle⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min (f a) δ, lt_min (hf a (Finset.mem_insert_self a s)) hδ, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle i hi)

/-- Finitely many strict parents suffice on a compact spectral subset, with a single
positive lower bound on the coordinate clearance. -/
theorem compact_strict_parents {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKS : K ⊆ spectralCovered) :
    ∃ parents : Finset ParentWithMargin, ∃ ρ > 0, ∀ p ∈ K,
      ∃ i ∈ parents, p.1 + ρ < i.1.1.1 ∧ p.2 + ρ < i.1.1.2 := by
  have hOpen (i : ParentWithMargin) : IsOpen (parentNeighborhood i) :=
    (isOpen_lt (continuous_fst.add continuous_const) continuous_const).inter
      (isOpen_lt (continuous_snd.add continuous_const) continuous_const)
  have hcover : K ⊆ ⋃ i, parentNeighborhood i := by
    intro p hp
    have hS := hKS hp
    obtain ⟨a, b, hab, ha, hb, hd⟩ := (spectralCovered_iff_dominated p hS.1).mp hS
    let δ := min (a - p.1) (b - p.2) / 2
    have hδ : 0 < δ := by dsimp [δ]; exact half_pos (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb))
    have hmin₁ := min_le_left (a - p.1) (b - p.2)
    have hmin₂ := min_le_right (a - p.1) (b - p.2)
    refine mem_iUnion.mpr ⟨⟨((a, b), δ), hab, hd, hδ⟩, ?_⟩
    change p.1 + δ < a ∧ p.2 + δ < b
    dsimp [δ] at hδ ⊢
    exact ⟨by linarith, by linarith⟩
  obtain ⟨parents, hparents⟩ := hK.elim_finite_subcover parentNeighborhood hOpen hcover
  obtain ⟨ρ, hρ, hle⟩ := finite_positive_lower_bound parents (fun i => i.1.2)
    (fun i _ => i.2.2.2)
  refine ⟨parents, ρ, hρ, ?_⟩
  intro p hp
  obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp (hparents hp)
  have hδ := hle i hi
  exact ⟨i, hi, (add_le_add_right hδ p.1).trans_lt hpi.1,
    (add_le_add_right hδ p.2).trans_lt hpi.2⟩

/-! ## Closure and the unique ordered maximizer -/

private def shrink (p : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((1 - t) * p.1, (1 - t) * p.2)

private theorem shrink_mem {p : ℝ × ℝ} (hp : p ∈ spectralClosed)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) : shrink p t ∈ spectralCovered := by
  obtain ⟨hQ, hr, hl⟩ := hp
  obtain ⟨⟨hu, hu'⟩, ⟨hv, hv'⟩⟩ := hQ
  obtain ⟨u, v⟩ := p
  have hscale : 0 ≤ 1 - t := by linarith
  have hmul (x : ℝ) (hx : 0 ≤ x) : (1 - t) * x ≤ x := by
    nlinarith only [mul_nonneg hx ht.le]
  have hQ' : shrink (u, v) t ∈ unitSquare :=
    ⟨⟨mul_nonneg hscale hu, (hmul _ hu).trans hu'⟩,
      ⟨mul_nonneg hscale hv, (hmul _ hv).trans hv'⟩⟩
  have hs : (1 - t) * (2 / 3 : ℝ) < 2 / 3 := by linarith
  have hF {r l : ℝ} (hr : r ≤ 2 / 3) (hl : l ≤ F r) (hr₀ : 0 ≤ r) :
      (1 - t) * r < 2 / 3 ∧ (1 - t) * l < F ((1 - t) * r) := by
    refine ⟨(mul_le_mul_of_nonneg_left hr hscale).trans_lt hs, ?_⟩
    have hFlo : 1 / 3 ≤ F r := by
      simpa only [frontier_boundaries.2.2] using antitone_F hr
    have hFpos : 0 < F r := by linarith
    have hmulF : (1 - t) * F r < F r := by
      nlinarith only [mul_pos ht hFpos]
    exact (((mul_le_mul_of_nonneg_left hl hscale).trans_lt hmulF).trans_le
      (antitone_F (hmul r hr₀)))
  refine ⟨hQ', ?_⟩
  change max ((1 - t) * u) ((1 - t) * v) < 2 / 3 ∧
    min ((1 - t) * u) ((1 - t) * v) < F (max ((1 - t) * u) ((1 - t) * v))
  change max u v ≤ 2 / 3 at hr
  change min u v ≤ F (max u v) at hl
  rcases le_total u v with h | h
  · simp only [max_eq_right h, min_eq_left h] at hr hl
    rw [max_eq_right (mul_le_mul_of_nonneg_left h hscale),
      min_eq_left (mul_le_mul_of_nonneg_left h hscale)]
    exact hF hr hl hv
  · simp only [max_eq_left h, min_eq_right h] at hr hl
    rw [max_eq_left (mul_le_mul_of_nonneg_left h hscale),
      min_eq_right (mul_le_mul_of_nonneg_left h hscale)]
    exact hF hr hl hu

private theorem tendsto_shrink (p : ℝ × ℝ) :
    Tendsto (shrink p) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
  have hc : Continuous (shrink p) := by unfold shrink; fun_prop
  have ht : Tendsto (shrink p) (𝓝[>] (0 : ℝ)) (𝓝 (shrink p 0)) :=
    (hc.continuousAt (x := (0 : ℝ))).continuousWithinAt
  simpa [shrink] using ht

theorem closure_spectralCovered_eq : closure spectralCovered = spectralClosed := by
  apply Subset.antisymm
  · have hsub : spectralCovered ⊆ spectralClosed := fun _ h => ⟨h.1, h.2.1.le, h.2.2.le⟩
    apply closure_minimal hsub
    have hQ : IsClosed unitSquare := isClosed_Icc.prod isClosed_Icc
    have hmax : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
    have hmin : Continuous (fun p : ℝ × ℝ => min p.1 p.2) := continuous_fst.min continuous_snd
    exact hQ.inter ((isClosed_le hmax continuous_const).inter
      (isClosed_le hmin (continuous_F.comp hmax)))
  · intro p h
    refine mem_closure_of_tendsto (tendsto_shrink p) ?_
    have hi : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT_of_mem ⟨le_rfl, by norm_num⟩
    exact Filter.mem_of_superset hi fun t ht => shrink_mem h ht.1 ht.2

theorem product_lp_identity (a b : ℝ) :
    a + b = (449 / 3037) * (5 * a + 2 * b) + (3 / 3037) * (264 * a + 713 * b) :=
  Spectral3422.product_lp_identity a b

private theorem sum_on_frontier (r : ℝ) :
    r + F r ≤ 3422 / 3037 ∧ (r + F r = 3422 / 3037 ↔ r = 1768 / 3037) := by
  unfold F
  split_ifs <;> (refine ⟨by linarith, ?_⟩; constructor <;> intro h <;> linarith)

theorem ordered_closed_max {r l : ℝ} (hl : l ≤ F r) :
    r + l ≤ 3422 / 3037 ∧
      (r + l = 3422 / 3037 ↔ r = 1768 / 3037 ∧ l = 1654 / 3037) := by
  have h := sum_on_frontier r
  refine ⟨by linarith [h.1], ?_⟩
  constructor
  · intro he
    have hr := h.2.mp (by linarith [h.1])
    exact ⟨hr, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

theorem closed_max_iff {p : ℝ × ℝ} (hp : p ∈ spectralClosed) :
    p.1 + p.2 ≤ 3422 / 3037 ∧
      (p.1 + p.2 = 3422 / 3037 ↔
        p = (1768 / 3037, 1654 / 3037) ∨ p = (1654 / 3037, 1768 / 3037)) := by
  obtain ⟨u, v⟩ := p
  have h := hp.2.2
  change min u v ≤ F (max u v) at h
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv, max_eq_right huv] at h
    obtain ⟨hle, he⟩ := ordered_closed_max h
    refine ⟨by linarith, ?_⟩
    constructor
    · intro hs
      obtain ⟨hv, hu⟩ := he.mp (by linarith)
      exact Or.inr (Prod.ext hu hv)
    · rintro (h | h) <;> rw [h] <;> norm_num
  · rw [min_eq_right hvu, max_eq_left hvu] at h
    obtain ⟨hle, he⟩ := ordered_closed_max h
    refine ⟨hle, ?_⟩
    constructor
    · intro hs
      obtain ⟨hu, hv⟩ := he.mp hs
      exact Or.inl (Prod.ext hu hv)
    · rintro (h | h) <;> rw [h] <;> norm_num

theorem ordered_extremizer_mem : ((1768 / 3037 : ℝ), (1654 / 3037 : ℝ)) ∈ spectralClosed := by
  change ((1768 / 3037 : ℝ), (1654 / 3037 : ℝ)) ∈ unitSquare ∧
    max (1768 / 3037 : ℝ) (1654 / 3037) ≤ 2 / 3 ∧
      min (1768 / 3037 : ℝ) (1654 / 3037) ≤ F (max (1768 / 3037 : ℝ) (1654 / 3037))
  rw [max_eq_left (by norm_num), min_eq_right (by norm_num)]
  exact ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
    by norm_num, frontier_joins.2.2.2.2.ge⟩

theorem spectralClosed_swap (u v : ℝ) : (u, v) ∈ spectralClosed ↔ (v, u) ∈ spectralClosed := by
  have hQ : (u, v) ∈ unitSquare ↔ (v, u) ∈ unitSquare :=
    ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  simp only [spectralClosed, Set.mem_ofPred_eq]
  rw [hQ, max_comm u v, min_comm u v]

theorem reflected_extremizer_mem :
    ((1654 / 3037 : ℝ), (1768 / 3037 : ℝ)) ∈ closure spectralCovered := by
  rw [closure_spectralCovered_eq]
  exact (spectralClosed_swap _ _).mp ordered_extremizer_mem

theorem strict_sum_bound {p : ℝ × ℝ} (hp : p ∈ spectralCovered) :
    p.1 + p.2 < 3422 / 3037 := by
  have h := sum_on_frontier (max p.1 p.2)
  linarith only [h.1, hp.2.2, max_add_min p.1 p.2]

theorem strict_supremum :
    IsLUB ((fun p : ℝ × ℝ => p.1 + p.2) '' spectralCovered) (3422 / 3037) := by
  constructor
  · rintro _ ⟨p, hp, rfl⟩
    exact (strict_sum_bound hp).le
  · intro B hB
    let p : ℝ × ℝ := (1768 / 3037, 1654 / 3037)
    have ht : Tendsto (fun t => (shrink p t).1 + (shrink p t).2)
        (𝓝[>] (0 : ℝ)) (𝓝 (p.1 + p.2)) :=
      (continuous_fst.add continuous_snd).continuousAt.tendsto.comp (tendsto_shrink p)
    have hi : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT_of_mem ⟨le_rfl, by norm_num⟩
    have hle : p.1 + p.2 ≤ B := le_of_tendsto ht (Filter.mem_of_superset hi fun t h =>
      hB ⟨shrink p t, shrink_mem ordered_extremizer_mem h.1 h.2, rfl⟩)
    norm_num [p] at hle ⊢
    linarith

/-! ## The GRH strips and their exact residual -/

theorem grh_strips_iff (p : ℝ × ℝ) :
    p ∈ grhCovered ↔ p ∈ unitSquare ∧ (p.1 < 1 / 2 ∨ p.2 < 1 / 2) := by
  change (p ∈ unitSquare ∧ min p.1 p.2 < 1 / 2) ↔ _
  rw [min_lt_iff]

theorem covered_or_residual : unitSquare \ (spectralCovered ∪ grhCovered) = residualRegion := by
  ext p
  change (p ∈ unitSquare ∧
    ¬ ((p ∈ unitSquare ∧ max p.1 p.2 < 2 / 3 ∧ min p.1 p.2 < F (max p.1 p.2)) ∨
       (p ∈ unitSquare ∧ min p.1 p.2 < 1 / 2))) ↔ _
  by_cases hp : p ∈ unitSquare
  · simp only [hp, true_and, residualRegion, Set.mem_ofPred_eq, not_or, not_lt]
    let r := max p.1 p.2
    let l := min p.1 p.2
    have hlr : l ≤ r := (min_le_left _ _).trans (le_max_left _ _)
    have hr₁ : r ≤ 1 := max_le hp.1.2 hp.2.2
    have hf : F (3 / 5) = 1 / 2 := frontier_boundaries.2.1
    change (¬ (r < 2 / 3 ∧ l < F r) ∧ 1 / 2 ≤ l) ↔
      (5 / 9 ≤ r ∧ r < 3 / 5 ∧ F r ≤ l) ∨ (3 / 5 ≤ r ∧ r ≤ 1 ∧ 1 / 2 ≤ l)
    rcases lt_or_ge r (5 / 9) with h₁ | h₁
    · have hs : r < 2 / 3 ∧ l < F r := ⟨by linarith, hlr.trans_lt
        (below_frontier_of_lt_diagonal h₁)⟩
      exact ⟨fun h => (h.1 hs).elim, fun h => by rcases h with h | h <;> linarith [h.1]⟩
    · rcases lt_or_ge r (3 / 5) with h₂ | h₂
      · have hlt : r < 2 / 3 := by linarith
        have hFlo : 1 / 2 ≤ F r := by rw [← hf]; exact antitone_F h₂.le
        constructor
        · intro h
          exact Or.inl ⟨h₁, h₂, le_of_not_gt fun hl => h.1 ⟨hlt, hl⟩⟩
        · rintro (h | h)
          · exact ⟨fun hs => (not_lt_of_ge h.2.2) hs.2, hFlo.trans h.2.2⟩
          · exact (h₂.not_ge h.1).elim
      · have hFhi : F r ≤ 1 / 2 := by rw [← hf]; exact antitone_F h₂
        constructor
        · exact fun h => Or.inr ⟨h₂, hr₁, h.2⟩
        · rintro (h | h)
          · exact (h.2.1.not_ge h₂).elim
          · exact ⟨fun hs => (not_lt_of_ge (hFhi.trans h.2.2)) hs.2, h.2.2⟩
  · simp [residualRegion, hp]

theorem residualRegion_isClosed : IsClosed residualRegion := by
  let U : Set (ℝ × ℝ) := {p |
    (max p.1 p.2 < 2 / 3 ∧ min p.1 p.2 < F (max p.1 p.2)) ∨ min p.1 p.2 < 1 / 2}
  have hmax : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
  have hmin : Continuous (fun p : ℝ × ℝ => min p.1 p.2) := continuous_fst.min continuous_snd
  have hU : IsOpen U :=
    ((isOpen_lt hmax continuous_const).inter (isOpen_lt hmin (continuous_F.comp hmax))).union
      (isOpen_lt hmin continuous_const)
  have hQ : IsClosed unitSquare := isClosed_Icc.prod isClosed_Icc
  rw [← covered_or_residual]
  have heq : unitSquare \ (spectralCovered ∪ grhCovered) = unitSquare \ U := by
    ext p
    simp only [U, spectralCovered, grhCovered, Set.mem_sdiff, mem_union, mem_ofPred_eq]
    tauto
  rw [heq]
  exact hQ.inter hU.isClosed_compl

theorem residual_upper_square : residualRegion ⊆ (Icc (1 / 2 : ℝ) 1).prod (Icc (1 / 2) 1) := by
  intro p hp
  rw [← covered_or_residual] at hp
  have hl : 1 / 2 ≤ min p.1 p.2 := le_of_not_gt fun h => hp.2 (Or.inr ⟨hp.1, h⟩)
  exact ⟨⟨hl.trans (min_le_left _ _), hp.1.1.2⟩, ⟨hl.trans (min_le_right _ _), hp.1.2.2⟩⟩

theorem residual_swap (u v : ℝ) : (u, v) ∈ residualRegion ↔ (v, u) ∈ residualRegion := by
  have hQ : (u, v) ∈ unitSquare ↔ (v, u) ∈ unitSquare :=
    ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  simp only [residualRegion, Set.mem_ofPred_eq]
  rw [hQ, max_comm u v, min_comm u v]

theorem diagonal_critical {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (s, s) ∈ spectralCovered ∪ grhCovered ↔ s < 5 / 9 := by
  change (((s, s) ∈ unitSquare ∧ max s s < 2 / 3 ∧ min s s < F (max s s)) ∨
    ((s, s) ∈ unitSquare ∧ min s s < 1 / 2)) ↔ _
  simp only [show (s, s) ∈ unitSquare from ⟨hs, hs⟩, max_self, min_self, true_and]
  constructor
  · rintro (h | h)
    · by_contra! hge
      have hb : F s ≤ 5 / 9 := (antitone_F hge).trans_eq frontier_boundaries.1
      linarith [h.2]
    · linarith
  · intro h
    exact Or.inl ⟨by linarith, below_frontier_of_lt_diagonal h⟩

theorem balanced_improved_boundary :
    2 * (5 / 9 : ℝ) + 7 * (5 / 9) = 5 ∧
    4 * (5 / 9 : ℝ) + 5 * (5 / 9) = 5 ∧
    ¬ directedImproved (5 / 9) (5 / 9) ∧
    ((5 / 9 : ℝ), (5 / 9 : ℝ)) ∈ residualRegion := by
  refine ⟨by norm_num, by norm_num, by norm_num [directedImproved], ?_⟩
  rw [← covered_or_residual]
  exact ⟨⟨by norm_num, by norm_num⟩,
    fun h => (lt_irrefl _ ((diagonal_critical (by norm_num)).mp h))⟩

theorem endpoint_log_exponent {K : ℝ} (hK : 10 < K) : 5 - K / 2 < 0 := by linarith

/-- The pointwise prime-power inequality behind the divisor second-moment bound. -/
theorem divisor_prime_power_majorization (j : ℕ) : (j + 1)^2 ≤ (j + 3).choose 3 := by
  have h₁ := Nat.choose_succ_right_eq (j + 3) 2
  have h₂ := Nat.choose_succ_right_eq (j + 3) 1
  rw [show j + 3 - 2 = j + 1 by omega] at h₁
  rw [show j + 3 - 1 = j + 2 by omega, Nat.choose_one_right] at h₂
  have hN : 6 * (j + 3).choose 3 = (j + 1) * (j + 2) * (j + 3) := calc
    _ = 2 * ((j + 3).choose 3 * 3) := by ring
    _ = 2 * ((j + 3).choose 2 * (j + 1)) := by rw [h₁]
    _ = ((j + 3).choose 2 * 2) * (j + 1) := by ring
    _ = (j + 1) * (j + 2) * (j + 3) := by rw [h₂]; ring
  have hR : (6 : ℝ) * ((j + 3).choose 3 : ℕ) =
      ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3) := by exact_mod_cast hN
  have hP : (6 : ℝ) * ((j : ℝ) + 1)^2 ≤
      ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · norm_num
    · have hj₁ : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      nlinarith only [mul_nonneg
        (mul_nonneg (by positivity : 0 ≤ (j : ℝ) + 1) (Nat.cast_nonneg j))
        (sub_nonneg.mpr hj₁)]
  exact_mod_cast (show ((j : ℝ) + 1)^2 ≤ ((j + 3).choose 3 : ℕ) by linarith only [hR, hP])

end

end FareyGoldbach.N2QCoverageResidual.Geometry

end

section

namespace FareyGoldbach.N2QCoverageResidual.Exponents

noncomputable section

open scoped BigOperators ENNReal
open Filter MeasureTheory
open Asymptotics

/-- Saving in the squarefree fixed-modulus bound. -/
def bakerDelta : ℚ := (1 / 3) ^ 4 / 2100

theorem baker_fixed_saving : bakerDelta = 1 / 170100 ∧ 0 < bakerDelta := by
  norm_num [bakerDelta]

theorem baker_fixed_q_normalization :
    (1 - bakerDelta) / 2 + 1 / 2 = 1 - 1 / 340200 := by
  norm_num [bakerDelta]

/-- The interval and product thresholds after reducing the modulus. -/
theorem baker_reduced_modulus_thresholds (b' b : ℝ) (h1 : 1 ≤ b') (h2 : b' ≤ b) :
    b' ^ (1 / 3 : ℝ) ≤ b ^ (1 / 3 : ℝ) ∧ b' ^ (5 / 6 : ℝ) ≤ b := by
  constructor
  · exact Real.rpow_le_rpow (by linarith) h2 (by norm_num)
  · calc
      b' ^ (5 / 6 : ℝ) ≤ b' ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = b' := Real.rpow_one b'
      _ ≤ b := h2

theorem baker_average_rows :
    (9 / 8 + 3 / 4 : ℚ) = 15 / 8 ∧
    (1 + 3 / 4 + (2 / 3) / 4 : ℚ) = 23 / 12 ∧
    (5 / 6 + 1 : ℚ) / 2 = 11 / 12 ∧
    max (15 / 8 : ℚ) (23 / 12) / 2 = 1 - 1 / 24 := by
  norm_num [max_eq_right]

/-- The shorter Möbius factor cut off sharply at $T$. -/
def moebiusBelow (T : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≤ T then ArithmeticFunction.moebius n else 0, by simp⟩

def moebiusAbove (T : ℕ) : ArithmeticFunction ℤ :=
  ArithmeticFunction.moebius - moebiusBelow T

theorem moebius_above_apply (T n : ℕ) :
    moebiusAbove T n = if T < n then ArithmeticFunction.moebius n else 0 := by
  change ArithmeticFunction.moebius n -
    (if n ≤ T then ArithmeticFunction.moebius n else 0) = _
  by_cases h : n ≤ T
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), sub_self]
  · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h), sub_zero]

/-- Paper 19 equation (3.3) in the Dirichlet-convolution ring. -/
theorem moebius_truncation_convolution (T : ℕ) :
    let z : ArithmeticFunction ℤ := ArithmeticFunction.zeta
    ArithmeticFunction.moebius =
      2 * moebiusBelow T - moebiusBelow T * moebiusBelow T * z +
        moebiusAbove T * moebiusAbove T * z := by
  let z : ArithmeticFunction ℤ := ArithmeticFunction.zeta
  let μ : ArithmeticFunction ℤ := ArithmeticFunction.moebius
  let s := moebiusBelow T
  change μ = 2 * s - s * s * z + (μ - s) * (μ - s) * z
  have h : μ * z = 1 := ArithmeticFunction.moebius_mul_coe_zeta
  calc
    μ = 2 * s - s * s * z + (μ * (μ * z) - 2 * s * (μ * z) + s * s * z) := by
      rw [h]
      ring
    _ = _ := by ring

def cofactorExponent (β : ℝ) : ℝ := 1 - β
def frequencyCap (x : ℝ) : ℝ := 2 * x - 1
def shortCutoff (x c : ℝ) : ℝ := (x - c) / 3
def fourthCutoff (x c : ℝ) : ℝ := (x - c) / 2
def elementaryTarget (x c : ℝ) : ℝ := (7 * c - x) / 8
def elementaryDelta (β : ℝ) : ℝ := min ((11 * β - 5) / 12) ((13 * β - 6) / 8)

def typeIZero (x j : ℝ) : ℝ := j - x
def typeIWeil (x j s : ℝ) : ℝ := j + s - x / 2
def diagonalRow (j t : ℝ) : ℝ := (j - t) / 2
def ramanujanRow (x j t : ℝ) : ℝ := j - t / 2 - x / 2
def weilRow (x j t : ℝ) : ℝ := j + t / 4 - x / 4
def fourthRow (x j t : ℝ) : ℝ :=
  (3 * j - t + max 0 (j - t) + max 0 (2 * t - x)) / 4

/-- The exponent of the displayed fourth-moment product after division by $AB$. -/
theorem fourth_energy_product_exponent (x j t : ℝ) :
    3 * (j + x - t) / 4 + max x (j + x - t) / 4 + 3 * x / 4 +
      max (x + 2 * t) (4 * t) / 4 - 2 * x = fourthRow x j t := by
  have h₁ : max x (j + x - t) = x + max 0 (j - t) := by
    by_cases h : j ≤ t
    · rw [max_eq_left (by linarith : j + x - t ≤ x),
        max_eq_left (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_right (by linarith [lt_of_not_ge h] : x ≤ j + x - t),
        max_eq_right (by linarith [lt_of_not_ge h] : 0 ≤ j - t)]
      ring
  have h₂ : max (x + 2 * t) (4 * t) = x + 2 * t + max 0 (2 * t - x) := by
    by_cases h : 2 * t ≤ x
    · rw [max_eq_left (by linarith : 4 * t ≤ x + 2 * t),
        max_eq_left (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_right (by linarith [lt_of_not_ge h] : x + 2 * t ≤ 4 * t),
        max_eq_right (by linarith [lt_of_not_ge h] : 0 ≤ 2 * t - x)]
      ring
  rw [h₁, h₂]
  unfold fourthRow
  ring

theorem elementary_cutoff_guards (β : ℝ) (hlo : 6 / 13 ≤ β) (hhi : β ≤ 1 / 2) :
    let x := cofactorExponent β
    let c := frequencyCap x
    0 < x ∧ 0 ≤ c ∧ 7 * c ≤ x ∧
      c ≤ shortCutoff x c ∧ shortCutoff x c ≤ fourthCutoff x c ∧ fourthCutoff x c ≤ x / 2 := by
  dsimp [cofactorExponent, frequencyCap, shortCutoff, fourthCutoff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem elementary_typeI_rows {x c j : ℝ} (hc : 0 ≤ c) (hcx : 7 * c ≤ x) (hj : j ≤ c) :
    typeIZero x j ≤ elementaryTarget x c ∧
      typeIWeil x j (shortCutoff x c) ≤ elementaryTarget x c := by
  unfold typeIZero typeIWeil shortCutoff elementaryTarget
  constructor <;> linarith

theorem elementary_factored_rows {x c j t : ℝ} (hc : 0 ≤ c) (hcx : 7 * c ≤ x)
    (hj : j ≤ c) (htl : shortCutoff x c ≤ t) (htr : t ≤ fourthCutoff x c) :
    diagonalRow j t ≤ elementaryTarget x c ∧
      ramanujanRow x j t ≤ elementaryTarget x c ∧
      weilRow x j t ≤ elementaryTarget x c := by
  unfold shortCutoff at htl
  unfold fourthCutoff at htr
  unfold diagonalRow ramanujanRow weilRow elementaryTarget
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem fourth_row_on_guards {x j t : ℝ} (hjt : j ≤ t) (ht : t ≤ x / 2) :
    fourthRow x j t = (3 * j - t) / 4 := by
  have h1 : j - t ≤ 0 := by linarith
  have h2 : 2 * t - x ≤ 0 := by linarith
  simp [fourthRow, max_eq_left h1, max_eq_left h2]

theorem elementary_fourth_row {x c j t : ℝ} (hcx : 7 * c ≤ x) (hj : j ≤ c)
    (htl : fourthCutoff x c ≤ t) (htr : t ≤ x / 2) :
    fourthRow x j t ≤ elementaryTarget x c := by
  unfold fourthCutoff at htl
  rw [fourth_row_on_guards (by linarith : j ≤ t) htr]
  unfold elementaryTarget
  linarith

theorem elementary_switch (x c : ℝ) (hc : 0 ≤ c) (hcx : 7 * c ≤ x) :
    weilRow x c (fourthCutoff x c) = elementaryTarget x c ∧
      fourthRow x c (fourthCutoff x c) = elementaryTarget x c := by
  rw [fourth_row_on_guards (by unfold fourthCutoff; linarith :
    c ≤ fourthCutoff x c) (by unfold fourthCutoff; linarith :
    fourthCutoff x c ≤ x / 2)]
  unfold weilRow fourthCutoff elementaryTarget
  constructor <;> ring

theorem elementary_switch_normalized {x c : ℝ} (hx : 0 < x) :
    fourthCutoff x c / x = (1 - c / x) / 2 := by
  unfold fourthCutoff
  field_simp

theorem elementary_target_identity (β : ℝ) :
    elementaryTarget (cofactorExponent β) (frequencyCap (cofactorExponent β)) =
      (6 - 13 * β) / 8 := by
  unfold elementaryTarget cofactorExponent frequencyCap
  ring

/-- Both short Type I rows and the appropriate Type II rows are controlled by the
    common exponent, including the switching point. -/
theorem elementary_rows_real (β j t : ℝ) (hlo : 6 / 13 ≤ β) (hhi : β ≤ 1 / 2)
    (hj : j ≤ frequencyCap (cofactorExponent β))
    (htl : shortCutoff (cofactorExponent β) (frequencyCap (cofactorExponent β)) ≤ t)
    (htr : t ≤ cofactorExponent β / 2) :
    let x := cofactorExponent β
    let c := frequencyCap x
    (typeIZero x j ≤ (6 - 13 * β) / 8 ∧ typeIWeil x j (shortCutoff x c) ≤ (6 - 13 * β) / 8) ∧
      (if t ≤ fourthCutoff x c then
        diagonalRow j t ≤ (6 - 13 * β) / 8 ∧
          ramanujanRow x j t ≤ (6 - 13 * β) / 8 ∧ weilRow x j t ≤ (6 - 13 * β) / 8
       else fourthRow x j t ≤ (6 - 13 * β) / 8) := by
  dsimp
  rw [← elementary_target_identity]
  obtain ⟨_, hc, hcx, _, _, _⟩ := elementary_cutoff_guards β hlo hhi
  refine ⟨elementary_typeI_rows hc hcx hj, ?_⟩
  split_ifs with h
  · exact elementary_factored_rows hc hcx hj htl h
  · exact elementary_fourth_row hcx hj (le_of_not_ge h) htr

theorem typeI_secondary_report (β : ℝ) (hβ : 6 / 13 ≤ β) :
    typeIWeil (1 - β) (1 - 2 * β) ((1 - β - (1 - 2 * β)) / 3) =
      (3 - 7 * β) / 6 ∧ (3 - 7 * β) / 6 ≤ (5 - 11 * β) / 12 := by
  unfold typeIWeil
  constructor <;> linarith

theorem elementary_delta_positive_iff (β : ℝ) :
    0 < elementaryDelta β ↔ 6 / 13 < β := by
  rw [elementaryDelta, lt_min_iff]
  constructor
  · rintro ⟨_, hh⟩
    linarith
  · intro hh
    constructor <;> linarith

theorem elementary_delta_pieces (β : ℝ) :
    (11 * β - 5) / 12 - (13 * β - 6) / 8 = (8 - 17 * β) / 24 ∧
    (β ≤ 8 / 17 → elementaryDelta β = (13 * β - 6) / 8) ∧
    (8 / 17 ≤ β → elementaryDelta β = (11 * β - 5) / 12) := by
  refine ⟨by ring, ?_, ?_⟩
  · intro h
    exact min_eq_right (by linarith)
  · intro h
    exact min_eq_left (by linarith)

theorem elementary_critical_endpoint : elementaryDelta (6 / 13) = 0 := by
  norm_num [elementaryDelta, min_eq_right]

theorem elementary_report_dominated (β : ℝ) :
    elementaryDelta β ≤ (13 * β - 6) / 8 :=
  min_le_right _ _

theorem paper3_balance :
    fourthCutoff (cofactorExponent (1 / 2)) (frequencyCap (cofactorExponent (1 / 2))) =
      1 / 4 ∧
    elementaryTarget (cofactorExponent (1 / 2)) (frequencyCap (cofactorExponent (1 / 2))) =
      -(1 / 16) := by
  norm_num [fourthCutoff, elementaryTarget, cofactorExponent, frequencyCap]

def etaSix (β : ℝ) : ℝ := min (β - 4 / 9) (1 / 99)
def sixDelta (β : ℝ) : ℝ := 9 * etaSix β / 8
def sixParent (β : ℝ) : ℝ := 5 / 9 - etaSix β

def sixImprovedParent (a b : ℝ) : Prop :=
  1 < a + b ∧ 5 * a + 2 * b < 4 ∧ 2 * a + 7 * b < 5 ∧ 4 * a + 5 * b < 5

theorem delta_six_positive_iff (β : ℝ) : 0 < sixDelta β ↔ 4 / 9 < β := by
  unfold sixDelta etaSix
  have h : 0 < (1 / 99 : ℝ) := by norm_num
  constructor
  · intro hp
    have hm := min_le_left (β - 4 / 9) (1 / 99 : ℝ)
    linarith
  · intro hp
    have hm : 0 < min (β - 4 / 9) (1 / 99 : ℝ) := lt_min (by linarith) h
    linarith

theorem delta_six_limits : sixDelta (4 / 9) = 0 ∧
    ∀ β : ℝ, 5 / 11 ≤ β → sixDelta β = 1 / 88 := by
  constructor
  · norm_num [sixDelta, etaSix, min_eq_left]
  · intro β h
    unfold sixDelta etaSix
    rw [min_eq_right (by linarith : (1 / 99 : ℝ) ≤ β - 4 / 9)]
    norm_num

theorem delta_six_parent {β : ℝ} (hβ : 4 / 9 < β) :
    0 < etaSix β ∧ etaSix β ≤ 1 / 99 ∧ 1 - β ≤ sixParent β ∧
      sixImprovedParent (sixParent β) (sixParent β) := by
  have hp : 0 < etaSix β := lt_min (sub_pos.mpr hβ) (by norm_num)
  have hu : etaSix β ≤ 1 / 99 := min_le_right _ _
  have hl : etaSix β ≤ β - 4 / 9 := min_le_left _ _
  refine ⟨hp, hu, by unfold sixParent; linarith, ?_⟩
  unfold sixImprovedParent sixParent
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem delta_six_nominal_contraction {β : ℝ} (hβ : 4 / 9 < β) (δ : ℝ) :
    let reduction := sixParent β - (1 - β)
    0 ≤ reduction ∧ sixParent β - reduction - δ = 1 - β - δ ∧
      (1 - β - δ) + (1 - β - δ) - (1 - δ) = 1 - 2 * β - δ := by
  dsimp
  refine ⟨by linarith [(delta_six_parent hβ).2.2.1], ?_, ?_⟩ <;> ring

theorem delta_six_actual_scales (H g β : ℝ) (hH : 1 < H) (hg : 0 < g) :
    let δ := Real.log g / Real.log H
    H ^ (1 - β - δ) = H ^ (1 - β) / g ∧
      H ^ (1 - δ) = H / g := by
  let δ := Real.log g / Real.log H
  change H ^ (1 - β - δ) = H ^ (1 - β) / g ∧ H ^ (1 - δ) = H / g
  have hpos : 0 < H := by linarith
  have hl : Real.log H ≠ 0 := (Real.log_pos hH).ne'
  have hp : H ^ δ = g := by
    rw [Real.rpow_def_of_pos hpos, ← Real.exp_log hg]
    congr 1
    dsimp [δ]
    field_simp
  rw [Real.rpow_sub hpos (1 - β) δ, Real.rpow_sub hpos 1 δ, hp, Real.rpow_one]
  exact ⟨rfl, rfl⟩

theorem spectral_fourth_power_normalization (β row : ℝ)
    (hrow : row ≤ -(9 * etaSix β / 2)) :
    row / 4 ≤ -sixDelta β := by
  unfold sixDelta
  linarith

/-- Fixed small smoothing and inner padding precede selection of a tail order. -/
theorem sharp_budget_positive {s ζ₀ χ₀ ρ C ε : ℝ} (hζ : 0 < ζ₀)
    (hχ : 0 < χ₀) (hρ : 0 < ρ) (hC : 0 ≤ C) (hε : ε < s) :
    ∃ lam χ : ℝ, 0 < lam ∧ 0 < χ ∧ χ ≤ min lam χ₀ ∧ 2 * lam < ζ₀ ∧
      2 * lam + χ ≤ ρ / 2 ∧ 8 * lam + C * (2 * lam + χ) + ε < s := by
  have hD : 0 < 8 + 3 * C := by linarith
  let lam := min (ζ₀ / 4) (min (ρ / 8) ((s - ε) / (2 * (8 + 3 * C))))
  let χ := min lam χ₀
  have hl : 0 < lam := lt_min (by linarith)
    (lt_min (by linarith) (div_pos (sub_pos.mpr hε) (by positivity)))
  have hlζ : lam ≤ ζ₀ / 4 := min_le_left _ _
  have hlρ : lam ≤ ρ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hlD : lam ≤ (s - ε) / (2 * (8 + 3 * C)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hb := (le_div_iff₀ (show 0 < 2 * (8 + 3 * C) by positivity)).mp hlD
  have hc : χ ≤ lam := min_le_left _ _
  have hmc := mul_le_mul_of_nonneg_left hc hC
  refine ⟨lam, χ, hl, lt_min hl hχ, le_rfl, by linarith, by linarith, ?_⟩
  linarith only [hb, hmc, hε]

theorem lower_regime_tail_order {lam : ℝ} (hlam : 0 < lam) (Bct Ltail : ℝ) :
    ∃ M : ℕ, 2 < M ∧ Bct - ((M : ℝ) - 2) * lam < -Ltail := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max 2 ((Bct + Ltail) / lam + 2))
  have h2 : (2 : ℝ) < M := lt_of_le_of_lt (le_max_left _ _) hM
  have h3 : (Bct + Ltail) / lam + 2 < M := lt_of_le_of_lt (le_max_right _ _) hM
  have h4 : (Bct + Ltail) / lam < (M : ℝ) - 2 := by linarith
  have h5 := (div_lt_iff₀ hlam).mp h4
  exact ⟨M, by exact_mod_cast h2, by linarith⟩

theorem upper_regime_tail_order {γ lam : ℝ} (hlam : lam < γ) (Bct Ltail : ℝ) :
    ∃ M : ℕ, 2 < M ∧ γ + Bct + Ltail < (M : ℝ) * (γ - lam) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max 2 ((γ + Bct + Ltail) / (γ - lam)))
  have h2 : (2 : ℝ) < M := lt_of_le_of_lt (le_max_left _ _) hM
  exact ⟨M, by exact_mod_cast h2,
    (div_lt_iff₀ (sub_pos.mpr hlam)).mp (lt_of_le_of_lt (le_max_right _ _) hM)⟩

theorem upper_regime_tail_exponent (γ lam M Bct Ltail : ℝ)
    (h : γ + Bct + Ltail < M * (γ - lam)) :
    Bct + γ - M * (γ - lam) < -Ltail := by linarith

theorem fourth_derivative_budget (q lam : ℝ) (hq : 1 ≤ q) (hlam : 0 ≤ lam)
    (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ i) :
    q ^ ((j : ℝ) * lam + 2 * ((i : ℝ) - j) * lam) ≤ q ^ (8 * lam) := by
  apply Real.rpow_le_rpow_of_exponent_le hq
  have hi' : (i : ℝ) ≤ 4 := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ i := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  nlinarith only [mul_nonneg hlam (show 0 ≤ 8 - 2 * (i : ℝ) + j by linarith)]

theorem smoothing_exponents {β lam ε : ℝ} (hβ : ε < β) (hlam : ε < lam)
    (hε : 0 ≤ ε) : 1 - lam + ε < 1 ∧ 1 - β + ε < 1 ∧ 1 - lam < 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem rh_zero_mode_exponent {β ε : ℝ} (h : ε < 1 - β) : β + ε < 1 := by
  linarith

/-- The available parent conditions for the Paper 6 reciprocal estimate. -/
def paperSixParent (a b : ℝ) : Prop :=
  (1 < a + b ∧ 5 * a + 2 * b < 4 ∧ 2 * a + 9 * b < 6) ∨
    sixImprovedParent a b ∨ (a = 1 / 2 ∧ b = 1 / 2)

/-- Paper 13's new strict region. -/
def paperThirteenParent (a b : ℝ) : Prop :=
  1 < a + b ∧ b < 6 / 11 ∧ 5 * a + 2 * b < 4 ∧ 264 * a + 713 * b < 542

def reciprocalPhase (r : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ))

/-- The data of a signed reciprocal dyad, before applying analytic estimates. -/
structure ReciprocalBlock where
  N : ℕ
  d₀ : ℕ
  Pstar : ℕ
  A : ℝ
  B : ℝ
  J : ℝ
  left : Finset ℕ
  right : Finset ℕ
  frequencies : Finset ℤ
  sign : ℤ
  coefficient : ℕ → ℂ
  amplitude : ℝ → ℝ → ℝ → ℂ

/-- The exact finite reciprocal sum of the retained-block estimate, with the
    masks kept inside the two divisor sums. -/
def ReciprocalBlock.sum (data : ReciprocalBlock) : ℂ :=
  ∑ u ∈ data.left, ∑ v ∈ data.right,
    if Nat.Coprime u v ∧ Nat.Coprime u data.d₀ ∧ Nat.Coprime v data.d₀ then
      data.coefficient u * (ArithmeticFunction.moebius v : ℂ) *
        ∑ h ∈ data.frequencies,
          data.amplitude ((u : ℝ) / data.A) ((v : ℝ) / data.B) ((h : ℝ) / data.J) *
            reciprocalPhase ((data.Pstar : ℝ) * (h : ℝ) * (Nat.gcdA u v : ℝ) / v)
    else 0

theorem reciprocal_inverse_modEq {u v : ℕ} (h : u.Coprime v) :
    (u : ℤ) * Nat.gcdA u v ≡ 1 [ZMOD (v : ℤ)] := by
  simpa [Nat.Coprime, h] using Int.gcd_a_modEq u v

/-- Shape, fixed-ratio support and actual, rather than nominal, contractions. -/
def ReciprocalBlock.retained (data : ReciprocalBlock)
    (a₀ b₀ ζ lower upper : ℝ) : Prop :=
  2 ≤ data.N ∧ 0 < data.d₀ ∧ data.d₀ * data.Pstar = data.N ∧
  1 ≤ data.A ∧ 1 ≤ data.B ∧ 1 ≤ data.J ∧
  data.A ≤ upper * data.N ∧ data.B ≤ upper * data.N ∧
  data.J ≤ upper * (data.A * data.B / data.Pstar) * (data.N : ℝ) ^ ζ ∧
  (∃ ell mu : ℝ, 0 ≤ ell ∧ 0 ≤ mu ∧
    let δ := Real.log data.d₀ / Real.log data.N
    data.A = (data.N : ℝ) ^ (a₀ - ell - δ) ∧
    data.B = (data.N : ℝ) ^ (b₀ - mu - δ) ∧
    (data.Pstar : ℝ) = (data.N : ℝ) ^ (1 - δ)) ∧
  (∃ a b : ℕ, data.left = Finset.Icc a b) ∧
  (∃ a b : ℕ, data.right = Finset.Icc a b) ∧
  (∃ a b : ℤ, data.frequencies = Finset.Icc a b) ∧
  (data.sign = 1 ∨ data.sign = -1) ∧
  (∀ u ∈ data.left, lower * data.A ≤ (u : ℝ) ∧ (u : ℝ) ≤ upper * data.A) ∧
  (∀ v ∈ data.right, lower * data.B ≤ (v : ℝ) ∧ (v : ℝ) ≤ upper * data.B) ∧
  (∀ h ∈ data.frequencies, 0 < data.sign * h ∧
    lower * data.J ≤ |(h : ℝ)| ∧ |(h : ℝ)| ≤ upper * data.J) ∧
  ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ => data.amplitude p.1 p.2.1 p.2.2) ∧
  (∀ x y z : ℝ, data.amplitude x y z ≠ 0 →
    x ∈ Set.Icc lower upper ∧ y ∈ Set.Icc lower upper ∧
      (data.sign : ℝ) * z ∈ Set.Icc lower upper)

/-- The completed-variable amplitude used for Type I partial summation. -/
def ReciprocalBlock.completed (data : ReciprocalBlock) (x z y : ℝ) : ℂ :=
  data.amplitude x y z *
    reciprocalPhase ((data.Pstar : ℝ) * data.J * z / (data.A * data.B * x * y))

/-- Fourier separation of the three logged coordinates of a signed block. -/
def ReciprocalBlock.logFourier (data : ReciprocalBlock) (ξ : ℝ × ℝ × ℝ) : ℂ :=
  ∫ t : ℝ × ℝ × ℝ,
    data.amplitude (Real.exp t.1) (Real.exp t.2.1) ((data.sign : ℝ) * Real.exp t.2.2) *
      reciprocalPhase (-(ξ.1 * t.1 + ξ.2.1 * t.2.1 + ξ.2.2 * t.2.2))

/-- Bounds required of the outer weight before the Type I and Type II estimates.
    The inner smooth envelopes are fixed in the analytic input. -/
def ReciprocalBlock.normControls (data : ReciprocalBlock) (Bcoef NI NII : ℝ) : Prop :=
  0 ≤ Bcoef ∧ 0 ≤ NI ∧ 0 ≤ NII ∧
  (∀ u ∈ data.left, ‖data.coefficient u‖ ≤ Bcoef) ∧
  (∀ x z y : ℝ, ‖data.completed x z y‖ ≤ NI) ∧
  (∀ x z : ℝ, eVariationOn (data.completed x z) Set.univ ≤ ENNReal.ofReal NI) ∧
  (∫⁻ ξ : ℝ × ℝ × ℝ, ‖data.logFourier ξ‖ₑ) ≤ ENNReal.ofReal NII

/-- Full reciprocal subblock bound at a fixed parent and saving. The choices
    of the three padding allowances precede the large-target threshold. -/
def ReciprocalSubblockAt (a₀ b₀ saving lower upper : ℝ) : Prop :=
  ∃ Cpad : ℝ, 0 ≤ Cpad ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ ζ₀ χ₀ ρ : ℝ, 0 < ζ₀ ∧ 0 < χ₀ ∧ 0 < ρ ∧
        ∀ ζ χ : ℝ, 0 < ζ → ζ ≤ ζ₀ → 0 < χ → χ ≤ χ₀ → ζ + χ ≤ ρ / 2 →
          ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
            ∀ data : ReciprocalBlock, N₀ ≤ data.N →
              data.retained a₀ b₀ ζ lower upper →
              ∀ Bcoef NI NII : ℝ, data.normControls Bcoef NI NII →
                ‖data.sum‖ ≤
                  C * Bcoef * data.A * data.B *
                    (data.N : ℝ) ^ (-saving + ε + Cpad * (ζ + χ)) * max NI NII

/-- Analytic interfaces used for the older and the newest strict regions. -/
def ReciprocalSubblockSpec (Parent : ℝ → ℝ → Prop) : Prop :=
  ∀ a₀ b₀ lower upper : ℝ, Parent a₀ b₀ → 0 < lower → lower ≤ upper →
    ∃ saving : ℝ, 0 < saving ∧ ReciprocalSubblockAt a₀ b₀ saving lower upper

def PaperSixBalancedSpec : Prop :=
  ∀ η lower upper : ℝ, 0 < η → η ≤ 1 / 99 → 0 < lower → lower ≤ upper →
    ReciprocalSubblockAt (5 / 9 - η) (5 / 9 - η) (9 * η / 8) lower upper

theorem spectral_transfer_at_nominal_parent (hSix : PaperSixBalancedSpec)
    {β lower upper : ℝ} (hβ : 4 / 9 < β) (hlo : 0 < lower) (hup : lower ≤ upper) :
    ReciprocalSubblockAt (sixParent β) (sixParent β) (sixDelta β) lower upper :=
  hSix (etaSix β) lower upper (delta_six_parent hβ).1 (delta_six_parent hβ).2.1 hlo hup

/-- Analytic smooth outer tail in original physical normalization. -/
def OuterPoissonTailSpec (Profile : Type*) (smooth : Profile → Prop)
    (tail : Profile → ℝ → ℕ → ℝ) : Prop :=
  ∀ f : Profile, smooth f → ∀ ζ T : ℝ, 0 < ζ → 0 < T →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → |tail f ζ N| ≤ C * (N : ℝ) ^ (-T)

def outerFiberTail (L cap : ℝ) (profileFourier : ℝ → ℂ) : ℝ :=
  L * ∑' ν : ℤ, if cap < |(ν : ℝ)| * L then ‖profileFourier ((ν : ℝ) * L)‖ else 0

/-- Input for Fourier integration by parts on a family of smoothed intervals.
    Exact summability and the bound are supplied for each chosen derivative order. -/
def SharpFiberFourierSpec (q lam L : ℝ) (profileFourier : ℝ → ℂ) : Prop :=
  ∀ M : ℕ, 1 < M →
    Summable (fun ν : ℤ => ‖profileFourier ((ν : ℝ) * L)‖) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, ξ ≠ 0 →
      ‖profileFourier ξ‖ ≤ C * min 1 (q ^ ((M : ℝ) * lam) * |ξ| ^ (-(M : ℝ)))

theorem lower_tail_power_assembly (q lam M Bct Ltail : ℝ) (hq : 1 ≤ q)
    (h : Bct - (M - 2) * lam ≤ -Ltail) :
    q ^ Bct * q ^ (-(M - 2) * lam) ≤ q ^ (-Ltail) := by
  rw [← Real.rpow_add (by linarith : 0 < q)]
  exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)

theorem lower_fiber_tail_exponent (ell lam M : ℝ) :
    M * lam + (1 - M) * ell + (1 - M) * (-ell + 2 * lam) = -(M - 2) * lam := by
  ring

theorem upper_tail_power_assembly (q γ lam M Bct Ltail : ℝ) (hq : 1 ≤ q)
    (h : γ + Bct + Ltail < M * (γ - lam)) :
    q ^ Bct * q ^ (γ - M * (γ - lam)) ≤ q ^ (-Ltail) := by
  rw [← Real.rpow_add (by linarith : 0 < q)]
  exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)

theorem sharp_upper_smoothing_and_tail {β : ℝ} (hβ : 1 / 2 < β) (Bct Ltail : ℝ) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 2 * β - 1 ∧
      ∃ M : ℕ, 2 < M ∧ (2 * β - 1) + Bct + Ltail < (M : ℝ) * (2 * β - 1 - lam) := by
  have hlam : (2 * β - 1) / 2 < (2 * β - 1) := by linarith
  exact ⟨(2 * β - 1) / 2, by linarith, hlam, upper_regime_tail_order hlam Bct Ltail⟩

/-- The sharp lower-range budget leaves simultaneous room for the two physical
    smoothing errors and for an independently chosen outer tail order. -/
theorem sharp_lower_smoothing_and_tail {β s ζ₀ χ₀ ρ C : ℝ} (hβ : 0 < β) (hs : 0 < s)
    (hζ : 0 < ζ₀) (hχ₀ : 0 < χ₀) (hρ : 0 < ρ) (hC : 0 ≤ C) (Bct Ltail : ℝ) :
    ∃ lam χ ε : ℝ, 0 < lam ∧ 0 < χ ∧ χ ≤ min lam χ₀ ∧ 0 < ε ∧
      ε < min lam β ∧ 2 * lam < ζ₀ ∧ 2 * lam + χ ≤ ρ / 2 ∧
      8 * lam + C * (2 * lam + χ) + ε < s ∧
      ∃ M : ℕ, 2 < M ∧ Bct - ((M : ℝ) - 2) * lam < -Ltail := by
  obtain ⟨lam, χ, hl, hχ, hχmax, hz, hr, hbudget⟩ :=
    sharp_budget_positive hζ hχ₀ hρ hC (show s / 2 < s by linarith)
  let ε := min (min lam β / 2) (s / 2)
  have hmin : 0 < min lam β := lt_min hl hβ
  have hεp : 0 < ε := lt_min (by linarith) (by linarith)
  have hεmin : ε ≤ min lam β / 2 := min_le_left _ _
  have hεs : ε ≤ s / 2 := min_le_right _ _
  exact ⟨lam, χ, ε, hl, hχ, hχmax, hεp, by linarith, hz, hr, by linarith,
    lower_regime_tail_order hl Bct Ltail⟩

/-- The $AB$ in the reciprocal estimate cancels against its physical
    Poisson prefactor $P_*/(AB)$. -/
theorem poisson_prefactor_cancel (P A B bound : ℝ) (hA : 0 < A) (hB : 0 < B) :
    (P / (A * B)) * (A * B * bound) = P * bound := by
  field_simp

theorem power_scale_absorbs_logs (s A : ℝ) (hs : 0 < s) :
    (fun q : ℝ => q ^ (1 - s)) =O[atTop] fun q => q * Real.log q ^ (-A) := by
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (isLittleO_log_rpow_rpow_atTop A hs).def (show 0 < (1 : ℝ) by norm_num)]
    with q hq hlog
  have hq0 : 0 < q := by linarith
  have hlog0 : 0 < Real.log q := Real.log_pos hq
  have hb : Real.log q ^ A ≤ q ^ s := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hlog0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hq0.le _), one_mul] using hlog
  have hb' : q ^ (1 - s) ≤ q * Real.log q ^ (-A) := by
    rw [Real.rpow_sub hq0, Real.rpow_one, Real.rpow_neg hlog0.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hq0.le (Real.rpow_pos_of_pos hlog0 _) hb
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hq0.le _),
    Real.norm_of_nonneg (mul_nonneg hq0.le (Real.rpow_nonneg hlog0.le _))] using hb'

/-- The zero-frequency estimates and the nonzero bound are analytic input at
    fixed scales and profile. The two summands here are in physical units. -/
structure CancellationInputs (β : ℝ) (zero nonzero : ℝ → ℝ) : Prop where
  zero_vk : ∀ A : ℝ, 0 < A →
    zero =O[atTop] fun q => q * Real.log q ^ (-A)
  zero_rh : RiemannHypothesis → ∀ ε : ℝ, 0 < ε →
    zero =O[atTop] fun q => q ^ (β + ε)
  nonzero_power : ∃ s : ℝ, 0 < s ∧ nonzero =O[atTop] fun q => q ^ (1 - s)

theorem symmetric_block_arbitrary_log {β : ℝ} {zero nonzero : ℝ → ℝ}
    (h : CancellationInputs β zero nonzero) {A : ℝ} (hA : 0 < A) :
    (fun q => zero q + nonzero q) =O[atTop] fun q => q * Real.log q ^ (-A) := by
  obtain ⟨s, hs, hn⟩ := h.nonzero_power
  exact (h.zero_vk A hA).add (hn.trans (power_scale_absorbs_logs s A hs))

theorem symmetric_block_rh_power {β : ℝ} {zero nonzero : ℝ → ℝ}
    (h : CancellationInputs β zero nonzero) (hβ : β < 1) (hRH : RiemannHypothesis) :
    ∃ t : ℝ, 0 < t ∧ (fun q => zero q + nonzero q) =O[atTop] fun q => q ^ (1 - t) := by
  obtain ⟨s, hs, hn⟩ := h.nonzero_power
  let t := min s ((1 - β) / 2)
  have ht : 0 < t := lt_min hs (by linarith)
  have hts : t ≤ s := min_le_left _ _
  have htβ : t ≤ (1 - β) / 2 := min_le_right _ _
  have hflip : ∀ a b : ℝ, a ≤ b →
      (fun q : ℝ => q ^ a) =O[atTop] fun q => q ^ b := by
    intro a b hab
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
    have hq0 : 0 ≤ q := by linarith
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hq0 _)] using
      Real.rpow_le_rpow_of_exponent_le hq hab
  refine ⟨t, ht, ?_⟩
  exact ((h.zero_rh hRH ((1 - β) / 2) (by linarith)).trans
    (hflip _ _ (by linarith))).add (hn.trans (hflip _ _ (by linarith)))

theorem normalize_two_log_weights (q A : ℝ) (hq : 1 < q) :
    Real.log q ^ (2 : ℝ) * (q * Real.log q ^ (-(A + 2))) =
      q * Real.log q ^ (-A) := by
  rw [mul_left_comm, ← Real.rpow_add (Real.log_pos hq)]
  congr 2
  ring

end

end FareyGoldbach.N2QCoverageResidual.Exponents

end

section

/-! ## Paper 19. The finite divisor partition and its analytic transfer -/

open scoped BigOperators
open Finset

namespace FareyGoldbach.N2QCoverageResidual.Residual

noncomputable section

/-- The first coordinate of a positive ordered pair of sum H. -/
def lineIndex (H : ℕ) : Finset ℕ := Icc 1 (H - 1)

/-- Retain both end divisors for the zero term, even if their physical fibres are empty. -/
def divisorRange (H : ℕ) : Finset ℕ := Icc 1 H

def divisorSquare (H : ℕ) : Finset (ℕ × ℕ) :=
  (divisorRange H).product (divisorRange H)

def divisorWeight (d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)

def physicalFiber (H d e : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ a ∈ (lineIndex H).filter (fun a => d ∣ a ∧ e ∣ H - a), f ((a : ℝ) / H)

/-- The zero density is cast before division, so no natural-number rounding occurs. -/
def zeroDensity (H d e : ℕ) : ℝ :=
  if d.gcd e ∣ H then (H : ℝ) * (d.gcd e : ℝ) / ((d : ℝ) * (e : ℝ)) else 0

def centeredFiber (H d e : ℕ) (f : ℝ → ℝ) (I : ℝ) : ℝ :=
  physicalFiber H d e f - zeroDensity H d e * I

def vonMangoldtCorrelation (H : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ a ∈ lineIndex H, ArithmeticFunction.vonMangoldt a *
    ArithmeticFunction.vonMangoldt (H - a) * f ((a : ℝ) / H)

def fullZero (H : ℕ) (I : ℝ) : ℝ :=
  ∑ z ∈ divisorSquare H, divisorWeight z.1 * divisorWeight z.2 *
    (zeroDensity H z.1 z.2 * I)

def centeredContribution (H : ℕ) (T : Finset (ℕ × ℕ)) (f : ℝ → ℝ) (I : ℝ) : ℝ :=
  ∑ z ∈ T, divisorWeight z.1 * divisorWeight z.2 * centeredFiber H z.1 z.2 f I

def coveredContribution (H : ℕ) (K : Finset (ℕ × ℕ)) (f : ℝ → ℝ) (I : ℝ) : ℝ :=
  centeredContribution H (divisorSquare H ∩ K) f I

def residual (H : ℕ) (K : Finset (ℕ × ℕ)) (f : ℝ → ℝ) (I : ℝ) : ℝ :=
  centeredContribution H (divisorSquare H \ K) f I

theorem lineIndex_iff {H a : ℕ} : a ∈ lineIndex H ↔ 0 < a ∧ a < H := by
  simp only [lineIndex, mem_Icc]
  omega

theorem fiber_divisibility_iff {H d e a : ℕ} (ha : a ∈ lineIndex H) :
    d ∣ a ∧ e ∣ H - a ↔
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ d * m = a ∧ e * n = H - a := by
  have ha' := lineIndex_iff.mp ha
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    refine ⟨m, n, ?_, ?_, hm.symm, hn.symm⟩
    · by_contra h
      have : m = 0 := by omega
      simp [this] at hm
      omega
    · by_contra h
      have : n = 0 := by omega
      simp [this] at hn
      omega
  · rintro ⟨m, n, _, _, hm, hn⟩
    exact ⟨⟨m, hm.symm⟩, ⟨n, hn.symm⟩⟩

def factorIndex (H d e : ℕ) : Finset (ℕ × ℕ) :=
  ((lineIndex H).filter (fun a => d ∣ a ∧ e ∣ H - a)).image
    (fun a => (a / d, (H - a) / e))

theorem mem_factorIndex {H d e m n : ℕ} (hd : 0 < d) (he : 0 < e) :
    (m,n) ∈ factorIndex H d e ↔ 0 < m ∧ 0 < n ∧ d * m + e * n = H := by
  constructor
  · intro h
    obtain ⟨a,ha, hpair⟩ := mem_image.mp h
    obtain ⟨ha0,hda,hea⟩ := mem_filter.mp ha
    obtain ⟨k,l,hk,hl,hkm,hln⟩ := (fiber_divisibility_iff ha0).mp ⟨hda,hea⟩
    have hk' : a / d = k := by rw [← hkm, Nat.mul_div_cancel_left k hd]
    have hl' : (H - a) / e = l := by rw [← hln, Nat.mul_div_cancel_left l he]
    rw [hk', hl'] at hpair
    have hsum : d * k + e * l = H := by
      rw [hkm,hln]
      have := lineIndex_iff.mp ha0
      omega
    cases hpair
    exact ⟨hk,hl,hsum⟩
  · rintro ⟨hm,hn,hsum⟩
    have hm' := Nat.mul_pos hd hm
    have hn' := Nat.mul_pos he hn
    have ha : d * m ∈ lineIndex H := lineIndex_iff.mpr ⟨hm', by omega⟩
    have hrem : H - d * m = e * n := by omega
    apply mem_image.mpr
    refine ⟨d * m, mem_filter.mpr ⟨ha, ⟨m,rfl⟩, ⟨n,hrem⟩⟩, ?_⟩
    rw [hrem, Nat.mul_div_cancel_left m hd, Nat.mul_div_cancel_left n he]

theorem physicalFiber_eq_factorSum {H d e : ℕ} (f : ℝ → ℝ) :
    physicalFiber H d e f =
      ∑ mn ∈ factorIndex H d e, f (((d * mn.1 : ℕ) : ℝ) / H) := by
  unfold physicalFiber factorIndex
  rw [sum_image]
  · refine sum_congr rfl fun a ha => ?_
    have hda := (mem_filter.mp ha).2.1
    have hrecon : d * (a / d) = a := by rw [Nat.mul_comm, Nat.div_mul_cancel hda]
    rw [hrecon]
  · intro a ha b hb hab
    have haa : d * (a / d) = a := by
      rw [Nat.mul_comm, Nat.div_mul_cancel (mem_filter.mp ha).2.1]
    have hbb : d * (b / d) = b := by
      rw [Nat.mul_comm, Nat.div_mul_cancel (mem_filter.mp hb).2.1]
    have heq := congrArg Prod.fst hab
    change a / d = b / d at heq
    exact haa.symm.trans ((congrArg (fun k => d * k) heq).trans hbb)

theorem incompatible_centeredFiber {H d e : ℕ} (h : ¬ d.gcd e ∣ H)
    (f : ℝ → ℝ) (I : ℝ) : centeredFiber H d e f I = 0 := by
  have hempty : (lineIndex H).filter (fun a => d ∣ a ∧ e ∣ H - a) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨hm, hd, he⟩ := mem_filter.mp ha
    have hsum : d.gcd e ∣ a + (H - a) :=
      dvd_add (dvd_trans (Nat.gcd_dvd_left _ _) hd) (dvd_trans (Nat.gcd_dvd_right _ _) he)
    have heq : a + (H - a) = H := by have := lineIndex_iff.mp hm; omega
    exact h (heq ▸ hsum)
  simp [centeredFiber, physicalFiber, zeroDensity, hempty, h]

private theorem divisorWeight_sum {H a : ℕ} (ha : 0 < a) (haH : a ≤ H) :
    (∑ d ∈ divisorRange H, if d ∣ a then divisorWeight d else 0) =
      -ArithmeticFunction.vonMangoldt a := by
  rw [← sum_filter]
  have heq : (divisorRange H).filter (fun d => d ∣ a) = a.divisors := by
    ext d
    simp only [mem_filter, divisorRange, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hd⟩
      exact ⟨hd, Nat.ne_of_gt ha⟩
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd ha, (Nat.le_of_dvd ha hd).trans haH⟩, hd⟩
  rw [heq]
  simpa [divisorWeight, ArithmeticFunction.log_apply] using
    (ArithmeticFunction.sum_moebius_mul_log_eq (n := a))

theorem line_divisor_assembly (H : ℕ) (f : ℝ → ℝ) :
    vonMangoldtCorrelation H f = ∑ z ∈ divisorSquare H,
      divisorWeight z.1 * divisorWeight z.2 * physicalFiber H z.1 z.2 f := by
  let w := fun d e a : ℕ => divisorWeight d * divisorWeight e *
    (if d ∣ a ∧ e ∣ H - a then f ((a : ℝ) / H) else 0)
  have hreindex :
      (∑ a ∈ lineIndex H, ∑ d ∈ divisorRange H, ∑ e ∈ divisorRange H, w d e a) =
        ∑ d ∈ divisorRange H, ∑ e ∈ divisorRange H, ∑ a ∈ lineIndex H, w d e a := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  calc
    vonMangoldtCorrelation H f =
        ∑ a ∈ lineIndex H, ∑ d ∈ divisorRange H, ∑ e ∈ divisorRange H, w d e a := by
      unfold vonMangoldtCorrelation
      refine sum_congr rfl fun a ha => ?_
      have ha' := lineIndex_iff.mp ha
      have hleft := divisorWeight_sum (H := H) ha'.1 ha'.2.le
      have hright := divisorWeight_sum (H := H) (a := H - a) (by omega) (by omega)
      rw [← neg_neg (ArithmeticFunction.vonMangoldt a), ← hleft,
        ← neg_neg (ArithmeticFunction.vonMangoldt (H - a)), ← hright, neg_mul_neg]
      simp only [sum_mul]
      simp only [mul_sum]
      simp only [sum_mul]
      refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
      by_cases hd : d ∣ a <;> by_cases he : e ∣ H - a <;> simp [w, hd, he]
    _ = ∑ d ∈ divisorRange H, ∑ e ∈ divisorRange H, ∑ a ∈ lineIndex H, w d e a := hreindex
    _ = _ := by
      change _ = ∑ z ∈ (divisorRange H ×ˢ divisorRange H),
        divisorWeight z.1 * divisorWeight z.2 * physicalFiber H z.1 z.2 f
      rw [sum_product]
      simp only [physicalFiber, sum_filter, mul_sum, w]

theorem fullZero_eq_mass_mul (H : ℕ) (I : ℝ) :
    fullZero H I = (∑ z ∈ divisorSquare H,
      divisorWeight z.1 * divisorWeight z.2 * zeroDensity H z.1 z.2) * I := by
  simp only [fullZero, sum_mul, mul_assoc]

theorem centered_partition (H : ℕ) (K : Finset (ℕ × ℕ)) (f : ℝ → ℝ) (I : ℝ) :
    vonMangoldtCorrelation H f =
      fullZero H I + coveredContribution H K f I + residual H K f I := by
  rw [line_divisor_assembly]
  let w := fun z : ℕ × ℕ => divisorWeight z.1 * divisorWeight z.2 *
    centeredFiber H z.1 z.2 f I
  have hset : divisorSquare H \ (divisorSquare H ∩ K) = divisorSquare H \ K := by
    ext z
    simp only [mem_sdiff, mem_inter]
    tauto
  have hpart :
      (∑ z ∈ divisorSquare H ∩ K, w z) + (∑ z ∈ divisorSquare H \ K, w z) =
        ∑ z ∈ divisorSquare H, w z := by
    rw [← hset, add_comm]
    exact sum_sdiff inter_subset_left
  unfold coveredContribution residual centeredContribution
  change _ = fullZero H I + (∑ z ∈ divisorSquare H ∩ K, w z) +
    (∑ z ∈ divisorSquare H \ K, w z)
  rw [add_assoc, hpart]
  unfold fullZero
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  dsimp [w, centeredFiber]
  ring

theorem residual_difference (H : ℕ) (K₁ K₂ : Finset (ℕ × ℕ))
    (f : ℝ → ℝ) (I : ℝ) :
    residual H K₁ f I - residual H K₂ f I =
      coveredContribution H K₂ f I - coveredContribution H K₁ f I := by
  linarith [centered_partition H K₁ f I, centered_partition H K₂ f I]

def OddPrime (q : ℕ) : Prop := q.Prime ∧ q ≠ 2

def primeScale (q : ℕ) : ℝ := q

/-- Eventual bounds along the odd primes, with the scale kept explicit. -/
def EventuallyBelow (R scale : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∃ Q : ℕ, ∀ q ≥ Q, OddPrime q → |R q| < ε * scale q

def SmallOrder (R scale : ℕ → ℝ) : Prop :=
  ∀ ε > 0, EventuallyBelow R scale ε

def AdmissibleDelta (δ : ℝ) : Prop := 0 < δ ∧ δ < 1 / 2

/-- The eventual-inequality form of the outer δ-limit of the inner prime limsup. -/
def IteratedResidualZero (R : ℝ → ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ₀ > 0, ∀ δ, AdmissibleDelta δ → δ < δ₀ →
    EventuallyBelow (R δ) primeScale ε

theorem smallOrder_add {A B scale : ℕ → ℝ} (hA : SmallOrder A scale)
    (hB : SmallOrder B scale) : SmallOrder (fun q => A q + B q) scale := by
  intro ε hε
  obtain ⟨Q₁, h₁⟩ := hA (ε / 2) (by positivity)
  obtain ⟨Q₂, h₂⟩ := hB (ε / 2) (by positivity)
  refine ⟨max Q₁ Q₂, fun q hq hp => ?_⟩
  have ha := h₁ q (le_trans (le_max_left _ _) hq) hp
  have hb := h₂ q (le_trans (le_max_right _ _) hq) hp
  exact (abs_add_le _ _).trans_lt (by linarith)

theorem smallOrder_neg {A scale : ℕ → ℝ} (hA : SmallOrder A scale) :
    SmallOrder (fun q => -A q) scale := by
  intro ε hε
  obtain ⟨Q,h⟩ := hA ε hε
  exact ⟨Q, fun q hq hp => by simpa only [abs_neg] using h q hq hp⟩

theorem smallOrder_sub {A B scale : ℕ → ℝ} (hA : SmallOrder A scale)
    (hB : SmallOrder B scale) : SmallOrder (fun q => A q - B q) scale := by
  simpa only [sub_eq_add_neg] using smallOrder_add hA (smallOrder_neg hB)

/-- A fixed admissible inward margin determines a family of covered finite cells. -/
def coveredCells (label : (ℕ × ℕ) → (ℕ × ℕ)) (H : ℕ)
    (distance : (ℕ × ℕ) → ℝ) (ρ : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact (divisorSquare H).filter (fun z => ρ ≤ distance (label z))

theorem mem_coveredCells {label : (ℕ × ℕ) → (ℕ × ℕ)} {H : ℕ}
    {distance : (ℕ × ℕ) → ℝ} {ρ : ℝ} {z : ℕ × ℕ} :
    z ∈ coveredCells label H distance ρ ↔ z ∈ divisorSquare H ∧ ρ ≤ distance (label z) := by
  classical
  exact mem_filter

def dyadicLower (n : ℕ) : ℕ := 2 ^ Nat.log 2 n

theorem dyadicLower_bounds {n : ℕ} (hn : n ≠ 0) :
    dyadicLower n ≤ n ∧ n < 2 * dyadicLower n := by
  refine ⟨Nat.pow_log_le_self 2 hn, ?_⟩
  simpa only [dyadicLower, pow_succ, mul_comm] using
    (Nat.lt_pow_succ_log_self (b := 2) (by decide) n)

def divisorScale (q D : ℕ) : ℝ := min 1 (Real.log (D : ℝ) / Real.log (q : ℝ))

/-- Distance is measured in the product metric, which is the sup metric on the square. -/
def coveredByRegion (q : ℕ) (U : Set (ℝ × ℝ)) (ρ : ℝ) : Finset (ℕ × ℕ) :=
  coveredCells (fun z => (dyadicLower z.1, dyadicLower z.2)) (2 * q)
    (fun z => Metric.infDist (divisorScale q z.1, divisorScale q z.2) U) ρ

def cutoffIntegral (f : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, f x

def goldbachLocalFactor (H p : ℕ) : ℝ :=
  if p.Prime then
    if p ∣ H then (1 - (p : ℝ)⁻¹)⁻¹ else 1 - ((p : ℝ) - 1)⁻¹ ^ 2
  else 1

/-- The Euler product of the paper; analytic control of it enters through the inputs. -/
def goldbachSingularSeries (H : ℕ) : ℝ := ∏' p : ℕ, goldbachLocalFactor H p

def mainTerm (singular : ℕ → ℝ) (q : ℕ) : ℝ :=
  ((2 * q : ℕ) : ℝ) * singular (2 * q)

def goldbachError (singular : ℕ → ℝ) (q : ℕ) : ℝ :=
  vonMangoldtCorrelation (2 * q) (fun _ => 1) - mainTerm singular q

/-- Covered-cell, full-zero, and endpoint arguments enter as separate propositions. -/
structure CoverageInputs (singular : ℕ → ℝ) (f : ℝ → ℝ → ℝ) (I : ℝ → ℝ)
    (K : ℕ → Finset (ℕ × ℕ)) : Prop where
  covered_small : ∀ δ, AdmissibleDelta δ →
    SmallOrder (fun q => coveredContribution (2 * q) (K q) (f δ) (I δ)) primeScale
  full_zero : ∀ δ, AdmissibleDelta δ →
    SmallOrder (fun q => fullZero (2 * q) (I δ) - mainTerm singular q * I δ) primeScale
  selberg_endpoint : ∃ C ≥ 0, ∃ error : ℕ → ℝ, SmallOrder error primeScale ∧
    ∀ δ, AdmissibleDelta δ → ∀ q, OddPrime q →
      |vonMangoldtCorrelation (2 * q) (fun _ => 1) - vonMangoldtCorrelation (2 * q) (f δ)| ≤
        C * δ * primeScale q + |error q|
  cutoff_mass : ∀ δ, AdmissibleDelta δ → |I δ - 1| ≤ 2 * δ
  singular_bound : ∃ S ≥ 0, ∀ q, OddPrime q → |singular (2 * q)| ≤ S

theorem covered_margin_comparison (K₁ K₂ : ℕ → Finset (ℕ × ℕ)) (f : ℝ → ℝ) (I : ℝ)
    (h₁ : SmallOrder (fun q => coveredContribution (2 * q) (K₁ q) f I) primeScale)
    (h₂ : SmallOrder (fun q => coveredContribution (2 * q) (K₂ q) f I) primeScale) :
    SmallOrder (fun q => residual (2 * q) (K₁ q) f I - residual (2 * q) (K₂ q) f I)
      primeScale := by
  simpa only [residual_difference] using smallOrder_sub h₂ h₁

theorem centered_endpoint_bridge {singular : ℕ → ℝ} {f : ℝ → ℝ → ℝ} {I : ℝ → ℝ}
    {K : ℕ → Finset (ℕ × ℕ)} (inputs : CoverageInputs singular f I K) :
    ∃ C ≥ 0, ∀ δ, AdmissibleDelta δ → ∀ η > 0, ∃ Q : ℕ, ∀ q ≥ Q, OddPrime q →
      |goldbachError singular q - residual (2 * q) (K q) (f δ) (I δ)| ≤
        (C * δ + η) * primeScale q := by
  obtain ⟨C, hC, err, herr, hendpoint⟩ := inputs.selberg_endpoint
  obtain ⟨S, hS, hsingular⟩ := inputs.singular_bound
  refine ⟨C + 4 * S, by positivity, ?_⟩
  intro δ hδ η hη
  obtain ⟨Qe, he⟩ := herr (η / 3) (by positivity)
  obtain ⟨Qz, hz⟩ := inputs.full_zero δ hδ (η / 3) (by positivity)
  obtain ⟨Qc, hc⟩ := inputs.covered_small δ hδ (η / 3) (by positivity)
  refine ⟨max (max Qe Qz) Qc, fun q hq hp => ?_⟩
  have he' := he q (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq) hp
  have hz' := hz q (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hq) hp
  have hc' := hc q (le_trans (le_max_right _ _) hq) hp
  have hm : |mainTerm singular q * (I δ - 1)| ≤ (4 * S * δ) * primeScale q := by
    rw [mainTerm, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * q : ℕ) : ℝ))]
    have hpq : (0 : ℝ) ≤ (q : ℝ) := by positivity
    have h1 := mul_le_mul (hsingular q hp) (inputs.cutoff_mass δ hδ)
      (abs_nonneg _) hS
    calc
      (↑(2 * q) : ℝ) * |singular (2 * q)| * |I δ - 1|
          = (2 * (q : ℝ)) * (|singular (2 * q)| * |I δ - 1|) := by push_cast; ring
      _ ≤ (2 * (q : ℝ)) * (S * (2 * δ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by unfold primeScale; ring
  have hsplit :
      goldbachError singular q - residual (2 * q) (K q) (f δ) (I δ) =
        (vonMangoldtCorrelation (2 * q) (fun _ => 1) - vonMangoldtCorrelation (2 * q) (f δ)) +
        (fullZero (2 * q) (I δ) - mainTerm singular q * I δ) +
        coveredContribution (2 * q) (K q) (f δ) (I δ) +
        mainTerm singular q * (I δ - 1) := by
    have h := centered_partition (2 * q) (K q) (f δ) (I δ)
    rw [goldbachError]
    linear_combination h
  rw [hsplit]
  calc
    _ ≤ |vonMangoldtCorrelation (2 * q) (fun _ => 1) - vonMangoldtCorrelation (2 * q) (f δ)| +
        |fullZero (2 * q) (I δ) - mainTerm singular q * I δ| +
        |coveredContribution (2 * q) (K q) (f δ) (I δ)| +
        |mainTerm singular q * (I δ - 1)| := by
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by linarith [hendpoint δ hδ q hp]

private theorem abs_sub_shift (a b : ℝ) : |a| ≤ |b| + |a - b| := by
  have h := abs_add_le b (a - b)
  rwa [show b + (a - b) = a by ring] at h

theorem residual_iff_hardyLittlewood {singular : ℕ → ℝ} {f : ℝ → ℝ → ℝ} {I : ℝ → ℝ}
    {K : ℕ → Finset (ℕ × ℕ)} (inputs : CoverageInputs singular f I K) :
    IteratedResidualZero (fun δ q => residual (2 * q) (K q) (f δ) (I δ)) ↔
      SmallOrder (goldbachError singular) primeScale := by
  obtain ⟨C, hC, bridge⟩ := centered_endpoint_bridge inputs
  have hc1 : 0 < C + 1 := by linarith
  have hsmall : ∀ {ε δ : ℝ}, 0 ≤ δ → δ ≤ ε / (4 * (C + 1)) → C * δ ≤ ε / 4 := by
    intro ε δ hδ h
    have ht := (le_div_iff₀ (show 0 < 4 * (C + 1) by positivity)).mp h
    nlinarith
  constructor
  · intro h ε hε
    obtain ⟨δ₀, hδ₀, hres⟩ := h (ε / 4) (by positivity)
    let δ := min (δ₀ / 2) (min (1 / 4) (ε / (4 * (C + 1))))
    have hdpos : 0 < δ := by dsimp [δ]; positivity
    have hdlt : δ < δ₀ := (min_le_left _ _).trans_lt (by linarith)
    have hdhalf : δ < 1 / 2 := (min_le_right _ _).trans_lt
      ((min_le_left _ _).trans_lt (by norm_num))
    have hbudget : C * δ ≤ ε / 4 := hsmall hdpos.le
      ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨Q₁, h₁⟩ := hres δ ⟨hdpos, hdhalf⟩ hdlt
    obtain ⟨Q₂, h₂⟩ := bridge δ ⟨hdpos, hdhalf⟩ (ε / 4) (by positivity)
    refine ⟨max Q₁ Q₂, fun q hq hp => ?_⟩
    have hqpos : 0 < primeScale q := by unfold primeScale; exact_mod_cast hp.1.pos
    have h₂' := (h₂ q ((le_max_right _ _).trans hq) hp).trans
      (mul_le_mul_of_nonneg_right (show C * δ + ε / 4 ≤ ε / 2 by linarith) hqpos.le)
    exact (abs_sub_shift _ _).trans_lt (by
      have h₁' := h₁ q ((le_max_left _ _).trans hq) hp
      nlinarith [mul_pos hε hqpos])
  · intro h ε hε
    refine ⟨ε / (4 * (C + 1)), by positivity, ?_⟩
    intro δ hδ hδ'
    have hbudget := hsmall hδ.1.le hδ'.le
    obtain ⟨Q₁, h₁⟩ := h (ε / 4) (by positivity)
    obtain ⟨Q₂, h₂⟩ := bridge δ hδ (ε / 4) (by positivity)
    refine ⟨max Q₁ Q₂, fun q hq hp => ?_⟩
    have hqpos : 0 < primeScale q := by unfold primeScale; exact_mod_cast hp.1.pos
    have h₂' := (h₂ q ((le_max_right _ _).trans hq) hp).trans
      (mul_le_mul_of_nonneg_right (show C * δ + ε / 4 ≤ ε / 2 by linarith) hqpos.le)
    have h' := h₁ q ((le_max_left _ _).trans hq) hp
    exact (abs_sub_shift (residual (2 * q) (K q) (f δ) (I δ)) (goldbachError singular q)).trans_lt (by
      rw [abs_sub_comm (residual (2 * q) (K q) (f δ) (I δ)) (goldbachError singular q)]
      nlinarith [mul_pos hε hqpos])

theorem region_residual_iff_hardyLittlewood {singular : ℕ → ℝ} {f : ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {ρ : ℝ}
    (inputs : CoverageInputs singular f (fun δ => cutoffIntegral (f δ))
      (fun q => coveredByRegion q U ρ)) :
    IteratedResidualZero (fun δ q =>
      residual (2 * q) (coveredByRegion q U ρ) (f δ) (cutoffIntegral (f δ))) ↔
      SmallOrder (goldbachError singular) primeScale :=
  residual_iff_hardyLittlewood inputs

theorem paper19_region_residual_iff {f : ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {ρ : ℝ}
    (inputs : CoverageInputs goldbachSingularSeries f (fun δ => cutoffIntegral (f δ))
      (fun q => coveredByRegion q U ρ)) :
    IteratedResidualZero (fun δ q =>
      residual (2 * q) (coveredByRegion q U ρ) (f δ) (cutoffIntegral (f δ))) ↔
      SmallOrder (goldbachError goldbachSingularSeries) primeScale :=
  region_residual_iff_hardyLittlewood inputs

def primePairIndex (H : ℕ) : Finset ℕ :=
  (lineIndex H).filter (fun a => a.Prime ∧ (H - a).Prime)

def distinctPrimeIndex (H : ℕ) : Finset ℕ :=
  (primePairIndex H).filter (fun a => a ≠ H - a)

def orderedDistinctCount (q : ℕ) : ℕ := (distinctPrimeIndex (2 * q)).card

def smallerFirstPrimeIndex (H : ℕ) : Finset ℕ :=
  (distinctPrimeIndex H).filter (fun a => a < H - a)

def unorderedDistinctCount (q : ℕ) : ℕ := (smallerFirstPrimeIndex (2 * q)).card

def weightedPrimeSum (H : ℕ) (T : Finset ℕ) : ℝ :=
  ∑ a ∈ T, Real.log (a : ℝ) * Real.log ((H - a : ℕ) : ℝ)

def primeLogScale (q : ℕ) : ℝ := Real.log ((2 * q : ℕ) : ℝ) ^ 2

def properPowerScale (q : ℕ) : ℝ :=
  Real.sqrt ((2 * q : ℕ) : ℝ) * Real.log ((2 * q : ℕ) : ℝ) ^ 3

def primeInterior (H : ℕ) (δ : ℝ) : Finset ℕ := by
  classical
  exact (primePairIndex H).filter (fun a => δ ≤ (a : ℝ) / H ∧ (a : ℝ) / H ≤ 1 - δ)

def primeEndpoints (H : ℕ) (δ : ℝ) : Finset ℕ :=
  primePairIndex H \ primeInterior H δ

theorem equal_prime_pair_unique {q a : ℕ} (ha : a ∈ primePairIndex (2 * q)) :
    a = 2 * q - a ↔ a = q := by
  have h := lineIndex_iff.mp (mem_filter.mp ha).1
  omega

theorem ordered_count_eq_distinct_add_one {q : ℕ} (hp : q.Prime) :
    (primePairIndex (2 * q)).card = orderedDistinctCount q + 1 := by
  have hq : q ∈ primePairIndex (2 * q) := by
    refine mem_filter.mpr ⟨lineIndex_iff.mpr ⟨hp.pos, by have := hp.pos; omega⟩, hp, ?_⟩
    simpa only [show 2 * q - q = q by omega] using hp
  have hset : distinctPrimeIndex (2 * q) = (primePairIndex (2 * q)).erase q := by
    ext a
    simp only [distinctPrimeIndex, mem_filter, mem_erase]
    constructor
    · rintro ⟨ha, hne⟩
      exact ⟨fun heq => hne ((equal_prime_pair_unique ha).2 heq), ha⟩
    · rintro ⟨hne, ha⟩
      exact ⟨ha, fun heq => hne ((equal_prime_pair_unique ha).1 heq)⟩
  rw [orderedDistinctCount, hset, card_erase_of_mem hq]
  have : 0 < (primePairIndex (2 * q)).card := card_pos.mpr ⟨q, hq⟩
  omega

theorem distinct_prime_reflection {H a : ℕ} (ha : a ∈ distinctPrimeIndex H) :
    H - a ∈ distinctPrimeIndex H := by
  obtain ⟨haP, hne⟩ := mem_filter.mp ha
  obtain ⟨haH, hpa, hpb⟩ := mem_filter.mp haP
  have hline := lineIndex_iff.mp haH
  have href : H - (H - a) = a := by omega
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨lineIndex_iff.mpr ⟨by omega, by omega⟩, hpb, ?_⟩, ?_⟩
  · rw [href]
    exact hpa
  · rw [href]
    exact Ne.symm hne

theorem ordered_distinct_twice_unordered (q : ℕ) :
    orderedDistinctCount q = 2 * unorderedDistinctCount q := by
  let H := 2 * q
  have hreflect : ∀ {a}, a ∈ distinctPrimeIndex H → H - (H - a) = a := by
    intro a ha
    have h := lineIndex_iff.mp (mem_filter.mp (mem_filter.mp ha).1).1
    omega
  have hsame : (smallerFirstPrimeIndex H).card =
      ((distinctPrimeIndex H).filter (fun a => ¬ a < H - a)).card := by
    apply card_bij (fun a _ => H - a)
    · intro a ha
      obtain ⟨ha',halt⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨distinct_prime_reflection ha', by rw [hreflect ha']; omega⟩
    · intro a ha b hb he
      have ha' := hreflect (mem_filter.mp ha).1
      have hb' := hreflect (mem_filter.mp hb).1
      omega
    · intro b hb
      obtain ⟨hb', hble⟩ := mem_filter.mp hb
      refine ⟨H - b, mem_filter.mpr ⟨distinct_prime_reflection hb', ?_⟩, hreflect hb'⟩
      rw [hreflect hb']
      have := (mem_filter.mp hb').2
      omega
  have hp := card_filter_add_card_filter_not (s := distinctPrimeIndex H)
    (fun a => a < H - a)
  change (smallerFirstPrimeIndex H).card + _ = _ at hp
  rw [← hsame] at hp
  change (distinctPrimeIndex H).card = 2 * (smallerFirstPrimeIndex H).card
  omega

theorem prime_log_scale_pos {q : ℕ} (hq : q.Prime) : 0 < primeLogScale q := by
  unfold primeLogScale
  exact pow_pos (Real.log_pos (by exact_mod_cast (show 1 < 2 * q by have := hq.pos; omega))) _

private theorem norm_log_pow_small (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ x ≥ R, |Real.log x ^ n| ≤ ε * |x| := by
  obtain ⟨R,hR⟩ := Filter.eventually_atTop.mp
    ((Real.isLittleO_pow_log_id_atTop (n := n)).bound hε)
  exact ⟨R, fun x hx => by simpa only [Real.norm_eq_abs, id_eq] using hR x hx⟩

theorem square_log_small : SmallOrder primeLogScale primeScale := by
  intro ε hε
  obtain ⟨R,hR⟩ := norm_log_pow_small 2 (ε / 4) (by positivity)
  obtain ⟨Q,hQ⟩ := exists_nat_gt R
  refine ⟨Q, fun q hq hp => ?_⟩
  have hcast : (Q : ℝ) ≤ ((2 * q : ℕ) : ℝ) := by exact_mod_cast (show Q ≤ 2 * q by omega)
  have h := hR ((2 * q : ℕ) : ℝ) (hQ.le.trans hcast)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hp.1.pos
  rw [abs_of_nonneg (show 0 ≤ (((2 * q : ℕ) : ℝ)) by positivity)] at h
  change |Real.log ((2 * q : ℕ) : ℝ) ^ 2| < ε * (q : ℝ)
  push_cast at h ⊢
  nlinarith [mul_pos hε hqpos]

theorem prime_power_error_scale_small : SmallOrder properPowerScale primeScale := by
  intro ε hε
  obtain ⟨R,hR⟩ := norm_log_pow_small 3 (ε / 32) (by positivity)
  obtain ⟨Q,hQ⟩ := exists_nat_gt (R ^ 2)
  refine ⟨Q, fun q hq hp => ?_⟩
  let H : ℝ := ((2 * q : ℕ) : ℝ)
  have hH : 0 < H := by
    dsimp [H]
    exact_mod_cast (show 0 < 2 * q by have := hp.1.pos; omega)
  let x := Real.sqrt H
  have hx : 0 < x := Real.sqrt_pos.2 hH
  have hsq : x ^ 2 = H := Real.sq_sqrt hH.le
  have hcast : (Q : ℝ) ≤ H := by
    dsimp [H]
    exact_mod_cast (show Q ≤ 2 * q by omega)
  have hRx : R ≤ x := by
    by_cases hRneg : R ≤ 0
    · exact hRneg.trans hx.le
    · exact (Real.le_sqrt (by linarith) hH.le).2 (hQ.le.trans hcast)
  have hlog : Real.log H = 2 * Real.log x := by
    rw [← hsq, pow_two, Real.log_mul hx.ne' hx.ne']
    ring
  have hbound := hR x hRx
  rw [abs_of_nonneg hx.le] at hbound
  change |x * Real.log H ^ 3| < ε * (q : ℝ)
  rw [hlog, show x * (2 * Real.log x) ^ 3 = (8 * x) * (Real.log x ^ 3) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * x)]
  calc
    _ ≤ 8 * x * ((ε / 32) * x) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ε / 4 * H := by rw [← hsq]; ring
    _ < _ := by
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hp.1.pos
      dsimp [H]
      push_cast
      nlinarith [mul_pos hε hqpos]

theorem smallOrder_of_abs_bound {A B : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hB : SmallOrder B primeScale) (hbound : ∀ q, OddPrime q → |A q| ≤ C * |B q|) :
    SmallOrder A primeScale := by
  intro ε hε
  have hc1 : 0 < C + 1 := by linarith
  obtain ⟨Q,hQ⟩ := hB (ε / (C + 1)) (by positivity)
  refine ⟨Q, fun q hq hp => ?_⟩
  have hqpos : 0 < primeScale q := by unfold primeScale; exact_mod_cast hp.1.pos
  have hb := hQ q hq hp
  have heq : (C + 1) * (ε / (C + 1) * primeScale q) = ε * primeScale q := by
    field_simp
  calc
    |A q| ≤ C * |B q| := hbound q hp
    _ ≤ (C + 1) * |B q| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < ε * primeScale q := by rw [← heq]; exact mul_lt_mul_of_pos_left hb hc1

theorem weightedPrimeSum_bounds (H : ℕ) (T : Finset ℕ) (hT : T ⊆ primePairIndex H) :
    0 ≤ weightedPrimeSum H T ∧
      weightedPrimeSum H T ≤ Real.log (H : ℝ) ^ 2 * (T.card : ℝ) := by
  have hterm : ∀ a ∈ T, 0 ≤ Real.log (a : ℝ) * Real.log ((H - a : ℕ) : ℝ) ∧
      Real.log (a : ℝ) * Real.log ((H - a : ℕ) : ℝ) ≤ Real.log (H : ℝ) ^ 2 := by
    intro a ha
    have hm := lineIndex_iff.mp (mem_filter.mp (hT ha)).1
    have ha' : 0 < a := hm.1
    have hb' : 0 < H - a := by omega
    have ha0 : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha')
    have hb0 : 0 ≤ Real.log ((H - a : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hb')
    have hA := Real.log_le_log (show (0 : ℝ) < (a : ℝ) by exact_mod_cast ha')
      (show (a : ℝ) ≤ (H : ℝ) by exact_mod_cast hm.2.le)
    have hB := Real.log_le_log (show (0 : ℝ) < ((H - a : ℕ) : ℝ) by exact_mod_cast hb')
      (show ((H - a : ℕ) : ℝ) ≤ (H : ℝ) by exact_mod_cast Nat.sub_le H a)
    exact ⟨mul_nonneg ha0 hb0, by
      rw [pow_two]
      exact mul_le_mul hA hB hb0 (ha0.trans hA)⟩
  refine ⟨sum_nonneg fun a ha => (hterm a ha).1, ?_⟩
  unfold weightedPrimeSum
  calc
    _ ≤ ∑ _ ∈ T, Real.log (H : ℝ) ^ 2 := sum_le_sum fun a ha => (hterm a ha).2
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem weightedPrimeSum_eq_vonMangoldt (H : ℕ) (T : Finset ℕ)
    (hT : T ⊆ primePairIndex H) :
    weightedPrimeSum H T =
      ∑ a ∈ T, ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (H - a) := by
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨_, hpa, hpb⟩ := mem_filter.mp (hT ha)
  rw [ArithmeticFunction.vonMangoldt_apply_prime hpa,
    ArithmeticFunction.vonMangoldt_apply_prime hpb]

private theorem primeInterior_subset (H : ℕ) (δ : ℝ) :
    primeInterior H δ ⊆ primePairIndex H := by
  classical
  exact filter_subset _ _

theorem prime_intervals_partition (H : ℕ) (δ : ℝ) :
    weightedPrimeSum H (primePairIndex H) =
      weightedPrimeSum H (primeInterior H δ) + weightedPrimeSum H (primeEndpoints H δ) ∧
    (primePairIndex H).card = (primeInterior H δ).card + (primeEndpoints H δ).card := by
  constructor
  · unfold weightedPrimeSum primeEndpoints
    rw [add_comm, sum_sdiff (primeInterior_subset H δ)]
  · unfold primeEndpoints
    rw [add_comm, card_sdiff, inter_eq_left.mpr (primeInterior_subset H δ)]
    have : (primeInterior H δ).card ≤ (primePairIndex H).card :=
      card_le_card (primeInterior_subset H δ)
    omega

/-- The sieve and the removal of prime weights are inputs on concrete finite sums. -/
structure PrimePairInputs : Prop where
  proper_powers : ∃ C ≥ 0, ∀ q, OddPrime q →
    |vonMangoldtCorrelation (2 * q) (fun _ => 1) -
      weightedPrimeSum (2 * q) (primePairIndex (2 * q))| ≤ C * properPowerScale q
  endpoint_sieve : ∃ C ≥ 0, ∃ error : ℕ → ℝ, SmallOrder error primeScale ∧
    ∀ δ, AdmissibleDelta δ → ∀ q, OddPrime q →
      primeLogScale q * ((primeEndpoints (2 * q) δ).card : ℝ) ≤
        C * δ * primeScale q + |error q|
  interior_unweighting : ∀ δ, AdmissibleDelta δ →
    SmallOrder (fun q => weightedPrimeSum (2 * q) (primeInterior (2 * q) δ) -
      primeLogScale q * ((primeInterior (2 * q) δ).card : ℝ)) primeScale

theorem prime_unweighting (inputs : PrimePairInputs) :
    SmallOrder (fun q => weightedPrimeSum (2 * q) (primePairIndex (2 * q)) -
      primeLogScale q * ((primePairIndex (2 * q)).card : ℝ)) primeScale := by
  obtain ⟨C, hC, error, he, hend⟩ := inputs.endpoint_sieve
  intro ε hε
  let δ := min (1 / 4) (ε / (4 * (C + 1)))
  have hdpos : 0 < δ := by dsimp [δ]; positivity
  have hδ : AdmissibleDelta δ := ⟨hdpos, (min_le_left _ _).trans_lt (by norm_num)⟩
  have hBudget : C * δ ≤ ε / 4 := by
    have hh := (le_div_iff₀ (show 0 < 4 * (C + 1) by positivity)).mp
      (min_le_right (1 / 4 : ℝ) (ε / (4 * (C + 1))))
    change δ * (4 * (C + 1)) ≤ ε at hh
    nlinarith
  obtain ⟨Q₁,h₁⟩ := inputs.interior_unweighting δ hδ (ε / 4) (by positivity)
  obtain ⟨Q₂,h₂⟩ := he (ε / 4) (by positivity)
  refine ⟨max Q₁ Q₂, fun q hq hp => ?_⟩
  obtain ⟨hsum,hcard⟩ := prime_intervals_partition (2 * q) δ
  have hcardR := congrArg (fun n : ℕ => (n : ℝ)) hcard
  push_cast at hcardR
  have hpair := weightedPrimeSum_bounds (2 * q) (primeEndpoints (2 * q) δ) sdiff_subset
  have hpair' : |weightedPrimeSum (2 * q) (primeEndpoints (2 * q) δ) -
      primeLogScale q * ((primeEndpoints (2 * q) δ).card : ℝ)| ≤
      primeLogScale q * ((primeEndpoints (2 * q) δ).card : ℝ) := by
    unfold primeLogScale
    rw [abs_of_nonpos (sub_nonpos.mpr hpair.2)]
    linarith [hpair.1]
  change |weightedPrimeSum (2 * q) (primePairIndex (2 * q)) -
    primeLogScale q * ((primePairIndex (2 * q)).card : ℝ)| < _
  rw [hsum, hcardR, mul_add, add_sub_add_comm]
  apply (abs_add_le _ _).trans_lt
  have hi := h₁ q ((le_max_left _ _).trans hq) hp
  have he' := h₂ q ((le_max_right _ _).trans hq) hp
  have hbudget' := mul_le_mul_of_nonneg_right hBudget (by unfold primeScale; positivity : 0 ≤ primeScale q)
  have hqpos : 0 < primeScale q := by unfold primeScale; exact_mod_cast hp.1.pos
  linarith [hend δ hδ q hp, mul_pos hε hqpos]

def unweightedScale (q : ℕ) : ℝ := primeScale q / primeLogScale q

theorem distinct_prime_pair_asymptotic {singular : ℕ → ℝ} (inputs : PrimePairInputs)
    (hHL : SmallOrder (goldbachError singular) primeScale) :
    SmallOrder (fun q => (orderedDistinctCount q : ℝ) -
      mainTerm singular q / primeLogScale q) unweightedScale := by
  obtain ⟨C,hC,hCbound⟩ := inputs.proper_powers
  have hpow := smallOrder_of_abs_bound hC prime_power_error_scale_small
    (A := fun q => vonMangoldtCorrelation (2 * q) (fun _ => 1) -
      weightedPrimeSum (2 * q) (primePairIndex (2 * q)))
    (fun q hp => (hCbound q hp).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC))
  have hweighted := smallOrder_sub (smallOrder_sub (smallOrder_sub hHL hpow)
    (prime_unweighting inputs)) square_log_small
  intro ε hε
  obtain ⟨Q,hQ⟩ := hweighted ε hε
  refine ⟨Q, fun q hq hp => ?_⟩
  have h := hQ q hq hp
  have hc := congrArg (fun n : ℕ => (n : ℝ)) (ordered_count_eq_distinct_add_one hp.1)
  push_cast at hc
  simp only [hc] at h
  have hpos := prime_log_scale_pos hp.1
  have heq : (orderedDistinctCount q : ℝ) - mainTerm singular q / primeLogScale q =
      (primeLogScale q * (orderedDistinctCount q : ℝ) - mainTerm singular q) /
        primeLogScale q := by
    field_simp [hpos.ne']
  change |(orderedDistinctCount q : ℝ) - mainTerm singular q / primeLogScale q| < _
  rw [heq, abs_div, abs_of_pos hpos, unweightedScale, ← mul_div_assoc]
  apply div_lt_div_of_pos_right _ hpos
  convert h using 2
  unfold goldbachError
  ring

theorem residual_implies_distinct_prime_pair_asymptotic {singular : ℕ → ℝ}
    {f : ℝ → ℝ → ℝ} {I : ℝ → ℝ} {K : ℕ → Finset (ℕ × ℕ)}
    (coverage : CoverageInputs singular f I K) (primeInputs : PrimePairInputs)
    (hres : IteratedResidualZero (fun δ q => residual (2 * q) (K q) (f δ) (I δ))) :
    SmallOrder (fun q => (orderedDistinctCount q : ℝ) -
      mainTerm singular q / primeLogScale q) unweightedScale :=
  distinct_prime_pair_asymptotic primeInputs ((residual_iff_hardyLittlewood coverage).1 hres)

theorem unweighted_scale_le_log_q {q : ℕ} (hq : q.Prime) :
    unweightedScale q ≤ primeScale q / Real.log (q : ℝ) ^ 2 := by
  unfold unweightedScale
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hlog : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hle : Real.log (q : ℝ) ≤ Real.log ((2 * q : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast (show q ≤ 2 * q by omega))
  apply div_le_div_of_nonneg_left (show 0 ≤ primeScale q by unfold primeScale; positivity)
    (pow_pos hlog 2)
  unfold primeLogScale
  have h₁ := mul_le_mul hle hle hlog.le (hlog.le.trans hle)
  simpa only [pow_two] using h₁

theorem distinct_prime_pair_asymptotic_log_q {singular : ℕ → ℝ} (inputs : PrimePairInputs)
    (hHL : SmallOrder (goldbachError singular) primeScale) :
    SmallOrder (fun q => (orderedDistinctCount q : ℝ) -
      mainTerm singular q / primeLogScale q)
      (fun q => primeScale q / Real.log (q : ℝ) ^ 2) := by
  intro ε hε
  obtain ⟨Q,hQ⟩ := distinct_prime_pair_asymptotic inputs hHL ε hε
  exact ⟨Q, fun q hq hp => (hQ q hq hp).trans_le
    (mul_le_mul_of_nonneg_left (unweighted_scale_le_log_q hp.1) hε.le)⟩

end

end FareyGoldbach.N2QCoverageResidual.Residual

end

section

set_option autoImplicit false

namespace FareyGoldbach.N2QCoverageResidual

noncomputable section

open scoped BigOperators
open MeasureTheory

theorem zeroDensity_eq_coe_rational (H d e : ℕ) :
    Residual.zeroDensity H d e =
      if d.gcd e ∣ H then (Arithmetic.fibreDensityQ H d e : ℝ) else 0 := by
  simp only [Residual.zeroDensity, Arithmetic.fibre_density_coe, Arithmetic.fibreDensityR]

/-- A finite covered sum can be grouped by its dyadic labels without boundary loss. -/
theorem sum_over_labelled_cells {α β : Type} [DecidableEq β] (S : Finset α)
    (label : α → β) (term : α → ℝ) :
    (∑ x ∈ S, term x) =
      ∑ c ∈ S.image label, ∑ x ∈ S with label x = c, term x := by
  exact (Finset.sum_fiberwise_of_maps_to
    (fun x hx => Finset.mem_image_of_mem label hx) term).symm

theorem grh_strip_exponent {v ε : ℝ} (hε : ε < 1 / 2 - v) :
    1 / 2 + v + ε < 1 := by linarith

theorem grh_strip_power_saving {v : ℝ} (hv : v < 1 / 2) :
    ∃ ε : ℝ, 0 < ε ∧ 1 / 2 + v + ε < 1 :=
  ⟨(1 / 2 - v) / 2, by linarith, grh_strip_exponent (by linarith)⟩

theorem thin_endpoint_exponent (K : ℝ) : 5 - K / 2 < 0 ↔ 10 < K := by
  constructor <;> intro h <;> linarith

noncomputable def profileFourier (f : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, (f x : ℂ) * Complex.exp ((↑(-2 * Real.pi * ξ * x) : ℂ) * Complex.I)

noncomputable def fibrePoissonTerm (H d e : ℕ) (f : ℝ → ℝ) (m₀ k : ℤ) : ℂ :=
  profileFourier f ((k : ℝ) * Arithmetic.fibreDensityR H d e) *
    Arithmetic.additivePhase ((k : ℚ) * m₀ / (e / d.gcd e : ℕ))

/-- The analytic input for full progression Poisson, with a real profile and its Fourier integral. -/
structure FibrePoissonInput (H d e : ℕ) (f : ℝ → ℝ) (m₀ : ℤ) : Prop where
  compatible : d.gcd e ∣ H
  offset : ((d / d.gcd e : ℕ) : ℤ) * m₀ ≡ ((H / d.gcd e : ℕ) : ℤ)
    [ZMOD ((e / d.gcd e : ℕ) : ℤ)]
  absolute : Summable (fun k => ‖fibrePoissonTerm H d e f m₀ k‖)
  full :
    (Residual.physicalFiber H d e f : ℂ) =
      (Arithmetic.fibreDensityR H d e : ℂ) * ∑' k, fibrePoissonTerm H d e f m₀ k
  zero : fibrePoissonTerm H d e f m₀ 0 = (Residual.cutoffIntegral f : ℂ)

/-- Removing the zero term from the supplied Poisson formula gives the centered fibre. -/
theorem centered_fibre_poisson {H d e : ℕ} {f : ℝ → ℝ} {m₀ : ℤ}
    (input : FibrePoissonInput H d e f m₀) :
    (Residual.centeredFiber H d e f (Residual.cutoffIntegral f) : ℂ) =
      (Arithmetic.fibreDensityR H d e : ℂ) *
        ∑' k, if k = 0 then 0 else fibrePoissonTerm H d e f m₀ k := by
  rw [Residual.centeredFiber, Complex.ofReal_sub, Complex.ofReal_mul, input.full,
    input.absolute.of_norm.tsum_eq_add_tsum_ite 0, input.zero]
  simp only [Residual.zeroDensity, input.compatible, ite_true, Arithmetic.fibreDensityR]
  ring

/-- The finite summation of a uniform bound on centered cells. -/
theorem covered_cell_aggregation {ι : Type} (cells : ℕ → Finset ι)
    (contribution : ℕ → ι → ℝ) (bound : ℕ → ℝ)
    (uniform : ∀ q, Residual.OddPrime q → ∀ c ∈ cells q, |contribution q c| ≤ bound q)
    (small : Residual.SmallOrder (fun q => (cells q).card * bound q) Residual.primeScale) :
    Residual.SmallOrder (fun q => ∑ c ∈ cells q, contribution q c) Residual.primeScale := by
  intro ε hε
  obtain ⟨Q, hQ⟩ := small ε hε
  refine ⟨Q, fun q hq hp => ?_⟩
  have hsum : |∑ c ∈ cells q, contribution q c| ≤ (cells q).card * bound q := by
    calc
      _ ≤ ∑ c ∈ cells q, |contribution q c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c ∈ cells q, bound q := Finset.sum_le_sum (uniform q hp)
      _ = _ := by simp
  exact hsum.trans_lt (lt_of_le_of_lt (le_abs_self _) (hQ q hq hp))

/-- The inward set of dyadic cells for the exact complement in Theorem 3. -/
def paper19Covered (q : ℕ) (ρ : ℝ) : Finset (ℕ × ℕ) :=
  Residual.coveredByRegion q Geometry.residualRegion ρ

/-- The criterion for the paper's particular frontier and Euler product. -/
theorem paper19_residual_iff_hardyLittlewood {f : ℝ → ℝ → ℝ} {ρ : ℝ}
    (inputs : Residual.CoverageInputs Residual.goldbachSingularSeries f
      (fun δ => Residual.cutoffIntegral (f δ)) (fun q => paper19Covered q ρ)) :
    Residual.IteratedResidualZero (fun δ q =>
      Residual.residual (2*q) (paper19Covered q ρ) (f δ) (Residual.cutoffIntegral (f δ))) ↔
      Residual.SmallOrder (Residual.goldbachError Residual.goldbachSingularSeries)
        Residual.primeScale :=
  Residual.paper19_region_residual_iff inputs

theorem paper19_distinct_prime_asymptotic {f : ℝ → ℝ → ℝ} {ρ : ℝ}
    (coverage : Residual.CoverageInputs Residual.goldbachSingularSeries f
      (fun δ => Residual.cutoffIntegral (f δ)) (fun q => paper19Covered q ρ))
    (primeInputs : Residual.PrimePairInputs)
    (hres : Residual.IteratedResidualZero (fun δ q =>
      Residual.residual (2*q) (paper19Covered q ρ) (f δ) (Residual.cutoffIntegral (f δ)))) :
    Residual.SmallOrder (fun q => (Residual.orderedDistinctCount q : ℝ) -
      Residual.mainTerm Residual.goldbachSingularSeries q / Residual.primeLogScale q)
      (fun q => Residual.primeScale q / Real.log (q : ℝ) ^ 2) :=
  Residual.distinct_prime_pair_asymptotic_log_q primeInputs
    ((paper19_residual_iff_hardyLittlewood coverage).mp hres)

end

end FareyGoldbach.N2QCoverageResidual

end

section

namespace FareyGoldbach.N2QCoverageResidual

noncomputable section

open scoped BigOperators

theorem real_zero_weight_from_rational (H d e : ℕ) (I : ℝ) :
    Residual.divisorWeight d * Residual.divisorWeight e * (Residual.zeroDensity H d e * I) =
      (I * (H : ℝ)) *
        ((Arithmetic.zeroKernelQ H d e : ℝ) * Real.log d * Real.log e) := by
  unfold Residual.divisorWeight Residual.zeroDensity Arithmetic.zeroKernelQ Arithmetic.rawZeroKernel
  split_ifs <;> push_cast <;> ring

theorem fullZero_eq_rational_Euler_sum (H : ℕ) (I : ℝ) :
    Residual.fullZero H I =
      (I * (H : ℝ)) * ∑ z ∈ Residual.divisorSquare H,
        (Arithmetic.zeroKernelQ H z.1 z.2 : ℝ) * Real.log z.1 * Real.log z.2 := by
  unfold Residual.fullZero
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun z _ => real_zero_weight_from_rational H z.1 z.2 I)

end

end FareyGoldbach.N2QCoverageResidual

end
