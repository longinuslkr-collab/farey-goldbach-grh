module

public import Mathlib
public import FareyGoldbach.TwistedMoment1528

/-! # Paper 21 finite certificate and local-to-global height assembly

As in Papers 15–20, Lean 4.36.0 with `--trust=0` unconditionally checks
the finite arithmetic, exponent budgets, spectral splitting, and the
conditional assembly from explicit `Prop` analytic contracts.
The external analytic number theory results (AFE, Poisson, Weil/Estermann,
Kuznetsov, Deshouillers–Iwaniec, and Pascadi) are explicit `Prop` hypotheses.
-/

@[expose] public section

set_option autoImplicit false
open scoped BigOperators ContDiff Topology
open Filter MeasureTheory Finset

namespace FareyGoldbach.TwistedMomentSixElevenths

noncomputable section

/-! ## Exact sieve split and finite spectral layers -/

theorem constantOneSieveSplit {U D₁ D₂ : ℝ} (hu : 1 ≤ U) (h₁ : 0 ≤ D₁)
    (h₂ : 0 ≤ D₂) :
    Real.sqrt (U ^ 2 + D₁) * Real.sqrt (U ^ 2 + D₂) ≤
      Real.sqrt (1 + D₁) * (U ^ 2 + U * Real.sqrt D₂) := by
  have hU : 0 ≤ U := by linarith
  have hU₂ : 1 ≤ U ^ 2 := by nlinarith [sq_nonneg (U - 1)]
  have ha : Real.sqrt (U ^ 2 + D₁) ≤ U * Real.sqrt (1 + D₁) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hU₂) h₁]
  have hb : Real.sqrt (U ^ 2 + D₂) ≤ U + Real.sqrt D₂ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [Real.sq_sqrt h₂, mul_nonneg hU (Real.sqrt_nonneg D₂)]
  calc
    _ ≤ (U * Real.sqrt (1 + D₁)) * (U + Real.sqrt D₂) :=
      mul_le_mul ha hb (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

private theorem layerRatio {a : ℝ} (ha : a ≤ 3) (i : ℕ) :
    ((2 : ℝ) ^ i) ^ (a - 4) ≤ (1 / 2 : ℝ) ^ i := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  apply pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _)
  calc
    (2 : ℝ) ^ (a - 4) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by norm_num

/-- The merged low layer and the high dyadic layers, before the outer square root. -/
theorem dyadicLayerSummation {Z p ε : ℝ} (hZ : 0 < Z) (hp : p ≤ 2)
    (hε : ε ≤ 1) (n : ℕ) :
    (Z ^ (p + ε) + ∑ i ∈ range n,
        (Z * (2 : ℝ) ^ i) ^ (p + ε) *
          (Z / (Z * (2 : ℝ) ^ i)) ^ (4 : ℕ)) / Z ≤
      3 * Z ^ (p - 1 + ε) := by
  let a := p + ε
  have ht (i : ℕ) : (Z * (2 : ℝ) ^ i) ^ a * (Z / (Z * (2 : ℝ) ^ i)) ^ (4 : ℕ)
      = Z ^ a * ((2 : ℝ) ^ i) ^ (a - 4) := by
    have hi : 0 < (2 : ℝ) ^ i := by positivity
    have hc : Z / (Z * (2 : ℝ) ^ i) = ((2 : ℝ) ^ i)⁻¹ := by
      field_simp [hZ.ne', hi.ne']
    calc
      _ = Z ^ a * ((2 : ℝ) ^ i) ^ a * (((2 : ℝ) ^ i) ^ (4 : ℕ))⁻¹ := by
        rw [hc, Real.mul_rpow hZ.le hi.le, inv_pow]
      _ = Z ^ a * (((2 : ℝ) ^ i) ^ a / ((2 : ℝ) ^ i) ^ (4 : ℝ)) := by
        rw [Real.rpow_ofNat]
        ring
      _ = _ := by rw [Real.rpow_sub hi]
  have hs : (∑ i ∈ range n, ((2 : ℝ) ^ i) ^ (a - 4)) ≤ 2 := by
    refine (Finset.sum_le_sum fun i _ => layerRatio (by dsimp [a]; linarith) i).trans ?_
    exact sum_geometric_two_le n
  change (Z ^ a + ∑ i ∈ range n,
      (Z * (2 : ℝ) ^ i) ^ a * (Z / (Z * (2 : ℝ) ^ i)) ^ (4 : ℕ)) / Z ≤ _
  simp_rw [ht]
  rw [← Finset.mul_sum]
  have hm := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hZ.le a)
  calc
    _ ≤ (3 * Z ^ a) / Z := (div_le_div_iff_of_pos_right hZ).2 (by linarith)
    _ = 3 * Z ^ (p - 1 + ε) := by
      rw [mul_div_assoc, show Z ^ a / Z = Z ^ (a - 1) by
        calc
          Z ^ a / Z = Z ^ a / Z ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := (Real.rpow_sub hZ a 1).symm]
      rw [show a - 1 = p - 1 + ε by dsimp [a]; ring]

/-- A dyadic upper layer with the fourth-order Bessel cutoff. -/
def dyadicUpperLayer (Z a : ℝ) (i : ℕ) : ℝ :=
  (Z * (2 : ℝ) ^ i) ^ a * (Z / (Z * (2 : ℝ) ^ i)) ^ (4 : ℕ)

private theorem dyadicUpperLayer_eq {Z a : ℝ} (hZ : 0 < Z) (i : ℕ) :
    dyadicUpperLayer Z a i = Z ^ a * ((2 : ℝ) ^ i) ^ (a - 4) := by
  unfold dyadicUpperLayer
  have hi : 0 < (2 : ℝ) ^ i := by positivity
  have hc : Z / (Z * (2 : ℝ) ^ i) = ((2 : ℝ) ^ i)⁻¹ := by
    field_simp [hZ.ne', hi.ne']
  calc
    _ = Z ^ a * ((2 : ℝ) ^ i) ^ a * (((2 : ℝ) ^ i) ^ (4 : ℕ))⁻¹ := by
      rw [hc, Real.mul_rpow hZ.le hi.le, inv_pow]
    _ = Z ^ a * (((2 : ℝ) ^ i) ^ a / ((2 : ℝ) ^ i) ^ (4 : ℝ)) := by
      rw [Real.rpow_ofNat]
      ring
    _ = _ := by rw [Real.rpow_sub hi]

/-- Infinite form of the low layer plus high layers in (5.16).
Summability is part of the conclusion so that the bound cannot exploit a
default value for a divergent series. -/
theorem dyadicLayerSummationInfinite {Z p ε : ℝ} (hZ : 0 < Z) (hp : p ≤ 2)
    (hε : ε ≤ 1) :
    Summable (dyadicUpperLayer Z (p + ε)) ∧
      (Z ^ (p + ε) + ∑' i : ℕ, dyadicUpperLayer Z (p + ε) i) / Z ≤
        3 * Z ^ (p - 1 + ε) := by
  have hmaj : ∀ i : ℕ, dyadicUpperLayer Z (p + ε) i ≤
      Z ^ (p + ε) * (1 / 2 : ℝ) ^ i := by
    intro i
    rw [dyadicUpperLayer_eq hZ]
    exact mul_le_mul_of_nonneg_left (layerRatio (by linarith) i)
      (Real.rpow_nonneg hZ.le _)
  have hs : Summable (dyadicUpperLayer Z (p + ε)) :=
    Summable.of_nonneg_of_le (fun _ => by unfold dyadicUpperLayer; positivity)
      hmaj (summable_geometric_two.mul_left _)
  refine ⟨hs, ?_⟩
  have ht : Tendsto (fun n : ℕ => (Z ^ (p+ε) +
      ∑ i ∈ range n, dyadicUpperLayer Z (p+ε) i) / Z) atTop
      (𝓝 ((Z ^ (p+ε) + ∑' i : ℕ, dyadicUpperLayer Z (p+ε) i) / Z)) :=
    (tendsto_const_nhds.add hs.hasSum.tendsto_sum_nat).div_const Z
  exact le_of_tendsto' ht (fun n => dyadicLayerSummation hZ hp hε n)

theorem dyadicLayerExponents (h χ : ℝ) :
    ((1 : ℝ) - 1) * (h / 2 + χ) / 2 = 0 ∧
    ((2 : ℝ) - 1) * (h / 2 + χ) / 2 = h / 4 + χ / 2 := by
  constructor <;> ring

/-! ## Finite arithmetic and alias estimates -/

theorem finiteParityOrthogonality : FareyGoldbach.DirichletRatios.ParityOrthogonalitySpec :=
  FareyGoldbach.DirichletRatios.parity_orthogonality

theorem finiteParityFamilyCount : FareyGoldbach.DirichletRatios.ParityCountSpec :=
  FareyGoldbach.DirichletRatios.parity_count

theorem numeratorMoebiusSplit {Y n : ℕ} (hn : n ≤ Y * Y) :
    ArithmeticFunction.moebius n =
      2 * FareyGoldbach.N2QCoverageResidual.Exponents.moebiusBelow Y n -
      ((FareyGoldbach.N2QCoverageResidual.Exponents.moebiusBelow Y *
        FareyGoldbach.N2QCoverageResidual.Exponents.moebiusBelow Y) *
        (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n :=
  FareyGoldbach.TwistedMoment1528.centralVaughan hn

theorem denominatorMoebiusSplit (μs : ArithmeticFunction ℤ) :
    let μ := ArithmeticFunction.moebius
    let ζ : ArithmeticFunction ℤ := ↑ArithmeticFunction.zeta
    μ = (μ - μs) ^ 2 * ζ + 2 * μs - μs ^ 2 * ζ := by
  dsimp only
  let μ := ArithmeticFunction.moebius
  let ζ : ArithmeticFunction ℤ := ↑ArithmeticFunction.zeta
  change μ = (μ - μs) ^ 2 * ζ + 2 * μs - μs ^ 2 * ζ
  have h : μ * ζ = 1 := ArithmeticFunction.moebius_mul_coe_zeta
  calc
    μ = (μ - 2 * μs) * (μ * ζ) + 2 * μs := by rw [h]; ring
    _ = _ := by ring

/-- The sharp denominator cutoff in (4.3). -/
def denominatorShort (R : ℕ) : ArithmeticFunction ℤ :=
  FareyGoldbach.N2QCoverageResidual.Exponents.moebiusBelow R

/-- The grouped short-short factor before removing the gcd mask. The
remaining factor in a Type I term has coefficient one. -/
def denominatorTypeIShort (R f : ℕ) : ℤ :=
  if f ≤ R then -(denominatorShort R * denominatorShort R) f else 0

/-- Oriented Type II coefficient at a factorization `v = f*m`. In the
long-long term the first long Möbius factor is in the first slot. -/
def denominatorTypeIIOrdered (R f m : ℕ) : ℤ :=
  let μl := ArithmeticFunction.moebius - denominatorShort R
  let ζ : ArithmeticFunction ℤ := ↑ArithmeticFunction.zeta
  μl f * (μl * ζ) m -
    (if R < f then (denominatorShort R * denominatorShort R) f else 0)

/-- Put the shorter factor first, transferring the signed coefficients
under exchange. An equal factor pair is counted once. -/
def denominatorTypeIIWeight (R f m : ℕ) : ℤ :=
  (if f ≤ m then denominatorTypeIIOrdered R f m else 0) +
  (if f < m then denominatorTypeIIOrdered R m f else 0)

theorem denominatorTypeIISortedSum (R v : ℕ) :
    (∑ a ∈ v.divisorsAntidiagonal, denominatorTypeIIWeight R a.1 a.2) =
      ∑ a ∈ v.divisorsAntidiagonal, denominatorTypeIIOrdered R a.1 a.2 := by
  have hswap :
      (∑ a ∈ v.divisorsAntidiagonal,
        if a.1 < a.2 then denominatorTypeIIOrdered R a.2 a.1 else 0) =
        ∑ a ∈ v.divisorsAntidiagonal,
          if a.2 < a.1 then denominatorTypeIIOrdered R a.1 a.2 else 0 := by
    conv_lhs => rw [← Nat.map_swap_divisorsAntidiagonal (n := v), Finset.sum_map]
    rfl
  simp only [denominatorTypeIIWeight, Finset.sum_add_distrib, hswap]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : a.1 ≤ a.2
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_ge h]

/-- Finite coefficient identity (4.3) after grouping the short factors
and routing each factor pair to its Type I or Type II source. -/
theorem denominatorCoefficientSplit (R v : ℕ) :
    ArithmeticFunction.moebius v = 2 * denominatorShort R v +
      (∑ a ∈ v.divisorsAntidiagonal, denominatorTypeIShort R a.1) +
      ∑ a ∈ v.divisorsAntidiagonal, denominatorTypeIIWeight R a.1 a.2 := by
  let μs := denominatorShort R
  let μl := ArithmeticFunction.moebius - μs
  let ζ : ArithmeticFunction ℤ := ↑ArithmeticFunction.zeta
  have hμ : ArithmeticFunction.moebius v =
      (μl ^ 2 * ζ) v + 2 * μs v - (μs ^ 2 * ζ) v := by
    have h := congrArg (fun F : ArithmeticFunction ℤ => F v) (denominatorMoebiusSplit μs)
    simpa only [sub_apply, add_apply, two_mul] using h
  have hl : (μl ^ 2 * ζ) v = ∑ a ∈ v.divisorsAntidiagonal, μl a.1 * (μl * ζ) a.2 := by
    rw [pow_two, mul_assoc, ArithmeticFunction.mul_apply]
  have hs : (μs ^ 2 * ζ) v = ∑ a ∈ v.divisorsAntidiagonal, (μs * μs) a.1 := by
    rw [pow_two, ArithmeticFunction.mul_apply]
    apply Finset.sum_congr rfl
    intro a ha
    have hm : a.2 ≠ 0 := by
      rcases Nat.mem_divisorsAntidiagonal.mp ha with ⟨hmul, hv⟩
      intro hz
      simp [hz] at hmul
      exact hv hmul.symm
    simp [ζ, ArithmeticFunction.zeta_apply_ne hm]
  calc
    _ = 2 * μs v + ∑ a ∈ v.divisorsAntidiagonal,
        (μl a.1 * (μl * ζ) a.2 - (μs * μs) a.1) := by
      rw [hμ, hl, hs, Finset.sum_sub_distrib]
      ring
    _ = _ := by
      rw [denominatorTypeIISortedSum, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      change μl a.1 * (μl * ζ) a.2 - (μs * μs) a.1 =
        (if a.1 ≤ R then -(μs * μs) a.1 else 0) +
          (μl a.1 * (μl * ζ) a.2 - (if R < a.1 then (μs * μs) a.1 else 0))
      by_cases h : a.1 ≤ R
      · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h)]
        ring
      · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h), zero_add]

theorem denominatorShort_vanishes {R v : ℕ} (h : R < v) : denominatorShort R v = 0 := by
  simp [denominatorShort, FareyGoldbach.N2QCoverageResidual.Exponents.moebiusBelow,
    not_le.mpr h]

theorem denominatorShortSquare_vanishes {R f : ℕ} (hf : R * R < f) :
    (denominatorShort R * denominatorShort R) f = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro a ha
  have hprod := (Nat.mem_divisorsAntidiagonal.mp ha).1
  by_cases h₁ : R < a.1
  · rw [denominatorShort_vanishes h₁, zero_mul]
  · have h₂ : R < a.2 := by
      by_contra! h₂
      have hle := Nat.mul_le_mul (Nat.le_of_not_gt h₁) h₂
      omega
    rw [denominatorShort_vanishes h₂, mul_zero]

private theorem denominatorLong_vanishes {R m : ℕ} (hm : m ≤ R) :
    (ArithmeticFunction.moebius - denominatorShort R) m = 0 := by
  change ArithmeticFunction.moebius m -
    (if m ≤ R then ArithmeticFunction.moebius m else 0) = 0
  simp [hm]

private theorem denominatorLongZeta_vanishes {R m : ℕ} (hm : m ≤ R) :
    ((ArithmeticFunction.moebius - denominatorShort R) *
      (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m = 0 := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  apply Finset.sum_eq_zero
  intro e he
  obtain ⟨hed, hm₀⟩ := Nat.mem_divisors.mp he
  exact denominatorLong_vanishes ((Nat.le_of_dvd (Nat.pos_of_ne_zero hm₀) hed).trans hm)

/-- A nonzero Type II coefficient lies past the short cutoff in both
slots when the denominator exceeds the cube of the cutoff. -/
theorem denominatorTypeIIOrdered_range {R f m : ℕ} (hprod : R * R * R < f * m)
    (hnz : denominatorTypeIIOrdered R f m ≠ 0) : R < f ∧ R < m := by
  constructor
  · by_contra! hf
    apply hnz
    simp [denominatorTypeIIOrdered, denominatorLong_vanishes hf, not_lt.mpr hf]
  · by_contra! hm
    have hf : R * R < f := by
      by_contra! hle
      exact (not_lt_of_ge (Nat.mul_le_mul hle hm)) hprod
    apply hnz
    simp [denominatorTypeIIOrdered, denominatorLongZeta_vanishes hm,
      denominatorShortSquare_vanishes hf]

theorem denominatorTypeIIWeight_range {R f m : ℕ} (hprod : R * R * R < f * m)
    (hnz : denominatorTypeIIWeight R f m ≠ 0) : f ≤ m ∧ R < f ∧ R < m := by
  have hfm : f ≤ m := by
    by_contra! h
    exact hnz (by simp [denominatorTypeIIWeight, not_le.mpr h, not_lt.mpr h.le])
  refine ⟨hfm, ?_⟩
  by_cases h : denominatorTypeIIOrdered R f m = 0
  · have hswap : denominatorTypeIIOrdered R m f ≠ 0 := by
      intro hz
      exact hnz (by simp [denominatorTypeIIWeight, h, hz])
    exact (denominatorTypeIIOrdered_range (by simpa only [mul_comm m f] using hprod)
      hswap).symm
  · exact denominatorTypeIIOrdered_range hprod h

/-- The exact gcd mask expanded by the divisors of the common gcd. -/
theorem denominatorDivisorMask (d m : ℕ) :
    (∑ e ∈ (Nat.gcd d m).divisors, ArithmeticFunction.moebius e) =
      if Nat.Coprime d m then 1 else 0 := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]
  simp [ArithmeticFunction.one_apply, Nat.Coprime]

theorem denominatorDivisorMask_expanded {d m : ℕ} (hd : 0 < d) :
    (∑ e ∈ d.divisors, if e ∣ m then ArithmeticFunction.moebius e else 0) =
      if Nat.Coprime d m then 1 else 0 := by
  classical
  rw [← Finset.sum_filter, ← denominatorDivisorMask]
  congr 1
  have hg : d.gcd m ≠ 0 := by
    intro h
    have hdiv := Nat.gcd_dvd_left d m
    simp [h, hd.ne'] at hdiv
  ext e
  simp [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hd.ne', hg]

/-- Once the short factor is coprime to the fixed gcd, the Type I
long-variable mask has the usual finite divisor expansion. -/
theorem denominatorTypeIMask (R d f m : ℕ) (hd : 0 < d) :
    (if Nat.Coprime d (f * m) then denominatorTypeIShort R f else 0) =
      ∑ e ∈ d.divisors, if Nat.Coprime d f ∧ e ∣ m then
        denominatorTypeIShort R f * ArithmeticFunction.moebius e else 0 := by
  classical
  by_cases hf : Nat.Coprime d f
  · have hprod : Nat.Coprime d (f * m) ↔ Nat.Coprime d m := by
      rw [Nat.coprime_mul_iff_right, and_iff_right hf]
    have hfactor (e : ℕ) : (Nat.Coprime d f ∧ e ∣ m) ↔ e ∣ m := and_iff_right hf
    simp only [hprod, hfactor]
    calc
      _ = denominatorTypeIShort R f * (if Nat.Coprime d m then 1 else 0) := by
        by_cases hm : Nat.Coprime d m <;> simp [hm]
      _ = _ := by
        rw [← denominatorDivisorMask_expanded hd, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : e ∣ m <;> simp [he]
  · simp [Nat.coprime_mul_iff_right, hf]

/-- The Type I short factor with a unit long coefficient survives at
`v=4`, even though the unsplit denominator coefficient vanishes. -/
theorem denominatorTypeIAtFour :
    ArithmeticFunction.moebius 4 = 0 ∧ denominatorTypeIShort 1 1 = -1 := by
  constructor
  · simpa using ArithmeticFunction.moebius_apply_prime_pow (p := 2) Nat.prime_two
      (k := 2) (by decide)
  · rw [denominatorTypeIShort, ite_eq_left (by decide), ArithmeticFunction.mul_apply_one]
    simp [denominatorShort,
      FareyGoldbach.N2QCoverageResidual.Exponents.moebiusBelow]

theorem moebiusDenominatorFactor (d v : ℕ) :
    ArithmeticFunction.moebius (d * v) =
      if Nat.Coprime d v then ArithmeticFunction.moebius d * ArithmeticFunction.moebius v else 0 := by
  by_cases h : Nat.Coprime d v
  · rw [ite_eq_left h, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h]
  · rw [ite_eq_right h]
    exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree
      (fun hs => h (Nat.coprime_of_squarefree_mul hs))

/-- The short arithmetic coefficient in the four separable Type II
channels: long-long, exchanged long-long, short-short, and exchanged
short-short. The exchanged channels have their own long coefficients. -/
def denominatorTypeIIChannelShort (R : ℕ) (i : Fin 4) (f : ℕ) : ℤ :=
  let μl := ArithmeticFunction.moebius - denominatorShort R
  let ζ : ArithmeticFunction ℤ := ↑ArithmeticFunction.zeta
  ![μl f, (μl * ζ) f,
    -(if R < f then (denominatorShort R * denominatorShort R) f else 0), 1] i

/-- The long arithmetic coefficient, separated before Cauchy–Schwarz. -/
def denominatorTypeIIChannelLong (R : ℕ) (i : Fin 4) (m : ℕ) : ℤ :=
  let μl := ArithmeticFunction.moebius - denominatorShort R
  let ζ : ArithmeticFunction ℤ := ↑ArithmeticFunction.zeta
  ![(μl * ζ) m, μl m, 1,
    -(if R < m then (denominatorShort R * denominatorShort R) m else 0)] i

def denominatorTypeIIChannelActive (i : Fin 4) (f m : ℕ) : Prop :=
  if i = 1 ∨ i = 3 then f < m else f ≤ m

instance denominatorTypeIIChannelActiveDecidable (i : Fin 4) (f m : ℕ) :
    Decidable (denominatorTypeIIChannelActive i f m) := by
  unfold denominatorTypeIIChannelActive
  split <;> infer_instance

/-- A sorted factor weight splits into four genuinely separable signed
products. The strict inequality on the exchange channels counts the
diagonal only once. -/
theorem denominatorTypeIIWeight_eq_channels (R f m : ℕ) :
    denominatorTypeIIWeight R f m =
      ∑ i : Fin 4, if denominatorTypeIIChannelActive i f m then
        denominatorTypeIIChannelShort R i f * denominatorTypeIIChannelLong R i m else 0 := by
  by_cases hl : f ≤ m <;> by_cases hs : f < m <;>
    simp [Fin.sum_univ_four, denominatorTypeIIWeight, denominatorTypeIIOrdered,
      denominatorTypeIIChannelShort, denominatorTypeIIChannelLong,
      denominatorTypeIIChannelActive, hl, hs] <;> ring

def typeIIShortWeight (R d : ℕ) (i : Fin 4) (f m : ℕ) : ℤ :=
  if denominatorTypeIIChannelActive i f m ∧ Nat.Coprime d f then
    denominatorTypeIIChannelShort R i f else 0

def typeIILongWeight (R d : ℕ) (i : Fin 4) (m : ℕ) : ℤ :=
  if Nat.Coprime d m then denominatorTypeIIChannelLong R i m else 0

theorem typeIIShortWeight_of_active {R d f m : ℕ} {i : Fin 4}
    (h : denominatorTypeIIChannelActive i f m) :
    typeIIShortWeight R d i f m =
      if Nat.Coprime d f then denominatorTypeIIChannelShort R i f else 0 := by
  unfold typeIIShortWeight
  by_cases hp : Nat.Coprime d f
  · rw [ite_eq_left ⟨h, hp⟩, ite_eq_left hp]
  · rw [ite_eq_right (fun ha => hp ha.2), ite_eq_right hp]

/-- Both parts of the coprimality mask remain attached to their own slot. -/
theorem denominatorTypeIIWeight_masked_channels (R d f m : ℕ) :
    (if Nat.Coprime d (f*m) then denominatorTypeIIWeight R f m else 0) =
      ∑ i : Fin 4, typeIILongWeight R d i m * typeIIShortWeight R d i f m := by
  by_cases hf : Nat.Coprime d f <;> by_cases hm : Nat.Coprime d m
  · have hp : Nat.Coprime d (f*m) := Nat.coprime_mul_iff_right.mpr ⟨hf, hm⟩
    rw [ite_eq_left hp, denominatorTypeIIWeight_eq_channels]
    apply Finset.sum_congr rfl
    intro i _
    unfold typeIILongWeight typeIIShortWeight
    rw [ite_eq_left hm]
    by_cases hi : denominatorTypeIIChannelActive i f m
    · rw [ite_eq_left hi, ite_eq_left ⟨hi, hf⟩, mul_comm]
    · rw [ite_eq_right hi, ite_eq_right (fun h => hi h.1), mul_zero]
  · have hp : ¬Nat.Coprime d (f*m) := fun h => hm (Nat.coprime_mul_iff_right.mp h).2
    simp [typeIILongWeight, hm, hp]
  · have hp : ¬Nat.Coprime d (f*m) := fun h => hf (Nat.coprime_mul_iff_right.mp h).1
    simp [typeIIShortWeight, hf, hp]
  · have hp : ¬Nat.Coprime d (f*m) := fun h => hf (Nat.coprime_mul_iff_right.mp h).1
    simp [typeIILongWeight, hm, hp]

/-- A denominator above the cube of the short cutoff is above that
cutoff itself, including when the cutoff is zero. -/
theorem denominatorShort_lt_of_cube_lt {R v : ℕ} (h : R^3 < v) : R < v := by
  by_cases hR : R = 0
  · simpa [hR] using h
  · have hpos : 0 < R := Nat.pos_of_ne_zero hR
    have hsq : 1 ≤ R * R := Nat.mul_pos hpos hpos
    have hle : R ≤ R * (R * R) := by
      simpa only [mul_one] using Nat.mul_le_mul_left R hsq
    exact (show R ≤ R^3 by simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using hle).trans_lt h

/-- Each nonzero masked channel lies in the Type II range. This condition
holds before summing the channels and so does not depend on cancellation
between different separable coefficient products. -/
theorem denominatorTypeIIChannel_range {R d f m : ℕ} {i : Fin 4}
    (hprod : R^3 < f*m)
    (hnz : typeIILongWeight R d i m * typeIIShortWeight R d i f m ≠ 0) :
    denominatorTypeIIChannelActive i f m ∧ f ≤ m ∧ R < f ∧ R < m := by
  have hl : typeIILongWeight R d i m ≠ 0 := fun h => hnz (by rw [h, zero_mul])
  have hs : typeIIShortWeight R d i f m ≠ 0 := fun h => hnz (by rw [h, mul_zero])
  have ha : denominatorTypeIIChannelActive i f m := by
    by_contra h
    exact hs (by simp [typeIIShortWeight, h])
  have hfm : f ≤ m := by
    unfold denominatorTypeIIChannelActive at ha
    split at ha
    · exact ha.le
    · exact ha
  have hl' : denominatorTypeIIChannelLong R i m ≠ 0 := by
    intro h
    exact hl (by simp [typeIILongWeight, h])
  have hs' : denominatorTypeIIChannelShort R i f ≠ 0 := by
    intro h
    exact hs (by simp [typeIIShortWeight, h])
  refine ⟨ha, hfm, ?_⟩
  fin_cases i
  · change (ArithmeticFunction.moebius - denominatorShort R) f ≠ 0 at hs'
    change ((ArithmeticFunction.moebius - denominatorShort R) *
      (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m ≠ 0 at hl'
    exact ⟨lt_of_not_ge fun h => hs' (denominatorLong_vanishes h),
      lt_of_not_ge fun h => hl' (denominatorLongZeta_vanishes h)⟩
  · change ((ArithmeticFunction.moebius - denominatorShort R) *
      (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ)) f ≠ 0 at hs'
    change (ArithmeticFunction.moebius - denominatorShort R) m ≠ 0 at hl'
    exact ⟨lt_of_not_ge fun h => hs' (denominatorLongZeta_vanishes h),
      lt_of_not_ge fun h => hl' (denominatorLong_vanishes h)⟩
  · change -(if R < f then (denominatorShort R * denominatorShort R) f else 0) ≠ 0 at hs'
    have hf : R < f := lt_of_not_ge fun h => hs' (by simp [not_lt.mpr h])
    refine ⟨hf, lt_of_not_ge fun hm => ?_⟩
    have hf' : R*R < f := lt_of_not_ge fun h => by
      have hp : f*m ≤ R^3 := calc
        f*m ≤ (R*R)*R := Nat.mul_le_mul h hm
        _ = R^3 := by ring
      omega
    exact hs' (by simp [hf, denominatorShortSquare_vanishes hf'])
  · change -(if R < m then (denominatorShort R * denominatorShort R) m else 0) ≠ 0 at hl'
    have hm : R < m := lt_of_not_ge fun h => hl' (by simp [not_lt.mpr h])
    refine ⟨lt_of_not_ge (fun hf => ?_), hm⟩
    have hm' : R*R < m := lt_of_not_ge fun h => by
      have hp : f*m ≤ R^3 := calc
        f*m ≤ R*(R*R) := Nat.mul_le_mul hf h
        _ = R^3 := by ring
      omega
    exact hl' (by simp [hm, denominatorShortSquare_vanishes hm'])

/-- The earlier short-cutoff condition admits a nonzero Type II term at
`(R,d,v) = (2,1,4)` without an admissible sorted factorization. -/
theorem denominatorTypeIIBelowCubeAtFour :
    2 < (4 : ℕ) ∧ ¬ ((2 : ℕ)^3 < 4) ∧ denominatorTypeIIWeight 2 1 4 = -1 ∧
      typeIILongWeight 2 1 3 4 * typeIIShortWeight 2 1 3 1 4 = -1 ∧
      ¬ ∃ f m : ℕ, 2 < f ∧ f ≤ m ∧ f*m = 4 := by
  have h₁ : denominatorShort 2 1 = 1 := by
    simp [denominatorShort, FareyGoldbach.N2QCoverageResidual.Exponents.moebiusBelow]
  have h₂ : denominatorShort 2 2 = -1 := by
    simp [denominatorShort, FareyGoldbach.N2QCoverageResidual.Exponents.moebiusBelow,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  have h₄ : denominatorShort 2 4 = 0 := denominatorShort_vanishes (by decide)
  have hsquare : (denominatorShort 2 * denominatorShort 2) 4 = 1 := by
    have hdiv : (4 : ℕ).divisorsAntidiagonal = {(1, 4), (2, 2), (4, 1)} := by decide
    rw [ArithmeticFunction.mul_apply, hdiv]
    norm_num [h₁, h₂, h₄]
  have hl := denominatorLong_vanishes (R := 2) (m := 1) (by decide)
  have hlζ := denominatorLongZeta_vanishes (R := 2) (m := 1) (by decide)
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · norm_num [denominatorTypeIIWeight, denominatorTypeIIOrdered, hl, hlζ, hsquare]
  · norm_num [typeIILongWeight, typeIIShortWeight, denominatorTypeIIChannelActive,
      denominatorTypeIIChannelShort, denominatorTypeIIChannelLong, hsquare]
  · rintro ⟨f, m, hf, hfm, hmul⟩
    have hf' : 3 ≤ f := by omega
    have h9 : 3*3 ≤ f*m := Nat.mul_le_mul hf' (hf'.trans hfm)
    omega

theorem coprimeAllocationLeft {a₁ a₂ b : ℕ} (ha : 0 < a₁) :
    let d := Nat.gcd (a₁ * a₂) b
    let d₁ := Nat.gcd a₁ d
    let d₂ := d / d₁
    d₂ ∣ a₂ ∧ Nat.Coprime (a₁ / d₁) d₂ :=
  FareyGoldbach.TwistedMoment1528.centralGcdFactorLeft ha

theorem coprimeAllocationRight {a₁ a₂ b : ℕ} (ha : 0 < a₂) :
    let d := Nat.gcd (a₁ * a₂) b
    let d₂ := Nat.gcd a₂ d
    let d₁ := d / d₂
    d₁ ∣ a₁ ∧ Nat.Coprime (a₂ / d₂) d₁ :=
  FareyGoldbach.TwistedMoment1528.centralGcdFactorRight ha

theorem displacementDvd {a b d m n σ q r : ℤ}
    (ha : d ∣ a) (hb : d ∣ b) (hc : IsCoprime d q)
    (h : a * m - σ * b * n = q * r) : d ∣ r :=
  FareyGoldbach.TwistedMoment1528.displacementDvd ha hb hc h

theorem moebiusGcdMask (d u v : ℕ) :
    ArithmeticFunction.moebius (d * u) * ArithmeticFunction.moebius (d * v) =
      if Nat.Coprime d (u * v) then ArithmeticFunction.moebius d ^ 2 *
        ArithmeticFunction.moebius u * ArithmeticFunction.moebius v else 0 :=
  FareyGoldbach.TwistedMoment1528.moebiusGcdMask d u v

theorem sharpReducedEndpoint {K d a₁ a₂ : ℕ} (hd : 0 < d) (ha₂ : 0 < a₂) :
    d * a₁ * a₂ ≤ K ↔ a₁ ≤ K / (d * a₂) :=
  FareyGoldbach.TwistedMoment1528.sharpReducedEndpoint hd ha₂

private theorem invSquareStep {x : ℝ} (hx : 0 < x) :
    ((x + 1) ^ 2)⁻¹ ≤ x⁻¹ - (x + 1)⁻¹ := by
  have hy : 0 < x + 1 := by positivity
  have he : x⁻¹ - (x + 1)⁻¹ = (x * (x + 1))⁻¹ := by field_simp; ring
  rw [he, inv_le_inv₀ (by positivity) (by positivity)]
  nlinarith

private theorem invSquareTail (u : ℝ) (hu : 0 < u) (n : ℕ) :
    (∑ i ∈ range n, ((u + i + 1) ^ 2)⁻¹) ≤ u⁻¹ - (u + n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc]
    have h := invSquareStep (show 0 < u + (n : ℝ) by positivity)
    linarith

/-- Both signs of the one-integration range and the two-integration tail. -/
theorem farAliasSum (u n : ℕ) (hu : 0 < u) :
    2 * ((∑ i ∈ range u, ((i : ℝ) + 1)⁻¹) +
      (u : ℝ) * ∑ i ∈ range n, ((u + i + 1 : ℝ) ^ 2)⁻¹) ≤
      10 * Real.log (2 * u) := by
  have huR : 0 < (u : ℝ) := by exact_mod_cast hu
  have hharm : (∑ i ∈ range u, ((i : ℝ) + 1)⁻¹) ≤ 1 + Real.log u := by
    simpa [harmonic] using harmonic_le_one_add_log u
  have ht : (u : ℝ) * ∑ i ∈ range n, ((u + i + 1 : ℝ) ^ 2)⁻¹ ≤ 1 := by
    calc
      _ ≤ (u : ℝ) * (u : ℝ)⁻¹ := by
        exact mul_le_mul_of_nonneg_left
          ((invSquareTail u huR n).trans (sub_le_self _ (by positivity))) huR.le
      _ = 1 := mul_inv_cancel₀ huR.ne'
  rw [Real.log_mul (by norm_num) huR.ne']
  have hlu := Real.log_nonneg (show 1 ≤ (u : ℝ) by exact_mod_cast hu)
  have hl₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.log_two_gt_d9
    linarith
  linarith

/-- The tail after the endpoint layer is absolutely summable, with the same
constant as the finite estimate. -/
theorem farAliasInfiniteSum (u : ℕ) (hu : 0 < u) :
    2 * ((∑ i ∈ range u, ((i : ℝ) + 1)⁻¹) +
      (u : ℝ) * ∑' i : ℕ, ((u + i + 1 : ℝ) ^ 2)⁻¹) ≤
      10 * Real.log (2 * u) := by
  have hs : Summable (fun i : ℕ => ((i : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by decide)
  have ht : Summable (fun i : ℕ => ((u + i + 1 : ℝ) ^ 2)⁻¹) := by
    let shift : ℕ → ℕ := fun i => u + i + 1
    have hshift : Function.Injective shift := by
      intro i j h
      change u + i + 1 = u + j + 1 at h
      omega
    have hcast : ((fun i : ℕ => ((i : ℝ) ^ 2)⁻¹) ∘ shift) =
        (fun i : ℕ => ((u + i + 1 : ℝ) ^ 2)⁻¹) := by
      funext i
      simp only [Function.comp_apply, shift, Nat.cast_add, Nat.cast_one]
    exact hcast ▸ hs.comp_injective hshift
  refine le_of_tendsto' (x := atTop) ?_ (fun n => farAliasSum u n hu)
  exact tendsto_const_nhds.mul
    (tendsto_const_nhds.add (tendsto_const_nhds.mul ht.hasSum.tendsto_sum_nat))

theorem signedAliasCard (n : ℕ) :
    ((Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0).card = 2 * n := by
  have hzero : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    simp
  rw [Finset.card_erase_of_mem hzero, Int.card_Icc]
  omega

/-- Counting nonzero near aliases and inserting the integral normalization. -/
theorem nearAliasMass {H T C M : ℝ} (hH : 0 < H) (hT : 0 < T) (_hC : 0 ≤ C)
    (hM : 0 ≤ M) (n : ℕ) (f : ℕ → ℝ) (hcount : (n : ℝ) ≤ C * T / H)
    (hterm : ∀ i < n, f i ≤ 2 * M / Real.sqrt T) :
    H * (∑ i ∈ range n, f i) ≤ 2 * C * M * Real.sqrt T := by
  have hs := Real.sqrt_pos.2 hT
  have ht : (∑ i ∈ range n, f i) ≤ (n : ℝ) * (2 * M / Real.sqrt T) := by
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum fun i hi => hterm i (mem_range.1 hi))
  calc
    _ ≤ H * (↑n * (2 * M / Real.sqrt T)) := mul_le_mul_of_nonneg_left ht hH.le
    _ ≤ H * (C * T / H * (2 * M / Real.sqrt T)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcount (by positivity)) hH.le
    _ = _ := by
      field_simp [hH.ne', hs.ne']
      rw [Real.sq_sqrt hT.le]
      ring

theorem oscillatoryCompletionMass {H T C M : ℝ} (hH : 0 < H) (hT : 0 < T)
    (hC : 0 ≤ C) (hM : 0 ≤ M) {u : ℕ} (hu : 0 < u) (n m : ℕ)
    (f : ℕ → ℝ) (hcount : (n : ℝ) ≤ C * T / H)
    (hterm : ∀ i < n, f i ≤ 2 * M / Real.sqrt T) :
    H * (∑ i ∈ range n, f i) +
        M * (2 * ((∑ i ∈ range u, ((i : ℝ) + 1)⁻¹) +
          (u : ℝ) * ∑ i ∈ range m, ((u + i + 1 : ℝ) ^ 2)⁻¹)) ≤
      M * (2 * C * Real.sqrt T + 10 * Real.log (2 * u)) := by
  have hnear := nearAliasMass hH hT hC hM n f hcount hterm
  have hfar := mul_le_mul_of_nonneg_left (farAliasSum u m hu) hM
  linarith

end
end FareyGoldbach.TwistedMomentSixElevenths

namespace FareyGoldbach.TwistedMomentSixElevenths

noncomputable section

/-! ## Adaptive thresholds and the residual boxes -/

theorem strictLengthChain :
    (27 / 53 : ℝ) < 15 / 29 ∧ (15 / 29 : ℝ) < 9 / 17 ∧
    (9 / 17 : ℝ) < 15 / 28 ∧ (15 / 28 : ℝ) < 6 / 11 ∧
    (6 / 11 : ℝ) < 5 / 9 ∧
    (15 / 29 : ℝ) - 27 / 53 = 12 / 1537 ∧
    (9 / 17 : ℝ) - 15 / 29 = 6 / 493 ∧
    (15 / 28 : ℝ) - 9 / 17 = 3 / 476 ∧
    (6 / 11 : ℝ) - 15 / 28 = 3 / 308 ∧
    (5 / 9 : ℝ) - 6 / 11 = 1 / 99 := by
  norm_num

theorem bprzLengthDifference : (6 / 11 : ℝ) - 51 / 101 = 45 / 1111 := by
  norm_num

def heightE (k : ℝ) : ℝ := (17 * k - 9) / 12

def spectralNu : ℝ := 7 / 64

def heightLoss (x y r : ℝ) : ℝ := x / 6 + y + min x y / 4 + |r| / 2 - r / 4

structure ResidualBox where
  k : ℝ
  x : ℝ
  y : ℝ
  r : ℝ
  dd : ℝ
  j : ℝ
  t : ℝ

namespace ResidualBox

def a (B : ResidualBox) : ℝ := B.k - B.x
def b (B : ResidualBox) : ℝ := B.k - B.y
def a' (B : ResidualBox) : ℝ := B.a - B.dd
def b' (B : ResidualBox) : ℝ := B.b - B.dd
def h (B : ResidualBox) : ℝ := B.x - B.y + B.r
def cstar (B : ResidualBox) : ℝ := B.a' + B.b' - 1
def e (B : ResidualBox) : ℝ := heightE B.k
def L (B : ResidualBox) : ℝ := heightLoss B.x B.y B.r
def weilBase (B : ResidualBox) : ℝ := -1 - B.a / 6 + 2 * B.b + (B.r - |B.r|) / 2
def rhoReq (B : ResidualBox) : ℝ := max B.weilBase 0
def E (B : ResidualBox) : ℝ := B.L - B.rhoReq / 4
def threshold (B : ResidualBox) (ρ₀ : ℝ) : ℝ := 2 * B.a / 3 + B.rhoReq + ρ₀
def t0 (B : ResidualBox) : ℝ := min (B.b' / 3) ((1 - 2 * B.a' + B.b') / 3) - 1 / 44
def m (B : ResidualBox) : ℝ := -B.h / 2 - |B.r| / 2

def typeI0 (B : ResidualBox) : ℝ := B.j - B.a' + B.m
def typeI1 (B : ResidualBox) : ℝ := B.j + B.t0 + B.a' / 2 - B.b' + B.h / 2 + B.m
def typeII0 (B : ResidualBox) : ℝ := (B.j - B.t) / 2 + B.m
def typeII1 (B : ResidualBox) : ℝ := B.j - B.t / 2 - B.b' / 2 + B.m

def densityEndpoint (B : ResidualBox) : ℝ :=
  B.a' / 4 + 9 * B.b' / 8 - 3 / 4 + max (1 / 2 - B.b') 0 / 4 + B.h / 4 - |B.r| / 2

def diagonalEndpoint (B : ResidualBox) : ℝ :=
  B.a' / 4 + 5 * B.b' / 8 - 1 / 2 + max (1 / 2 - B.b') 0 / 4 + B.h / 4 -
    |B.r| / 2 + spectralNu * B.b' / 4

def continuousEndpoint (B : ResidualBox) : ℝ :=
  B.a' / 4 + 5 * B.b' / 8 - 1 / 2 + B.h / 4 - |B.r| / 2

def diagonalEndpointSharp (B : ResidualBox) : ℝ :=
  B.a' / 4 + 5 * B.b' / 8 - 1 / 2 + max (1 / 2 - B.b') 0 / 4 + B.h / 4 -
    |B.r| / 2 + spectralNu / 2 * (1 - 3 * B.b' / 2 - B.r)

end ResidualBox

structure ResidualHyp (B : ResidualBox) (lam χ γ : ℝ) : Prop where
  klo : 9 / 17 ≤ B.k
  khi : B.k ≤ 6 / 11
  hx : 0 ≤ B.x
  hy : 0 ≤ B.y
  hdd : 0 ≤ B.dd
  hh : 0 ≤ B.h
  ha : 1 - B.k - γ ≤ B.a
  hE : B.E ≤ B.e + lam
  hj : 0 ≤ B.j
  hjhi : B.j ≤ B.cstar + B.h + χ

theorem rhoReq_le {B : ResidualBox} (hk : B.k ≤ 6 / 11)
    (hx : 0 ≤ B.x) (hy : 0 ≤ B.y) : B.rhoReq ≤ B.x / 6 := by
  unfold ResidualBox.rhoReq ResidualBox.weilBase ResidualBox.a ResidualBox.b
  apply max_le
  · linarith only [hk, hy, le_abs_self B.r]
  · linarith only [hx]

theorem residualLossLower {B : ResidualBox} (hk : B.k ≤ 6 / 11)
    (hx : 0 ≤ B.x) (hy : 0 ≤ B.y) :
    B.x / 8 + B.y + min B.x B.y / 4 + |B.r| / 2 - B.r / 4 ≤ B.E := by
  have hρ := rhoReq_le hk hx hy
  unfold ResidualBox.E ResidualBox.L heightLoss
  linarith only [hρ]

theorem adaptiveThreshold {B : ResidualBox} {ρ₀ : ℝ} (_hk : 0 < B.k)
    (hkhi : B.k ≤ 6 / 11) (hx : 0 ≤ B.x) (hy : 0 ≤ B.y)
    (ha : 1 - B.k ≤ B.a) (hρ₀ : 0 ≤ ρ₀) :
    B.rhoReq ≤ B.x / 6 ∧
    (4 - 7 * B.k) / 6 + ρ₀ ≤ B.threshold ρ₀ - B.k / 2 ∧
    1 / 33 ≤ (4 - 7 * B.k) / 6 + ρ₀ ∧
    B.x / 8 + B.y + min B.x B.y / 4 + |B.r| / 2 - B.r / 4 ≤ B.E := by
  have hρ : 0 ≤ B.rhoReq := le_max_right _ _
  exact ⟨rhoReq_le hkhi hx hy,
    by unfold ResidualBox.threshold; linarith only [ha, hρ],
    by linarith only [hkhi, hρ₀], residualLossLower hkhi hx hy⟩

theorem marginStability {B : ResidualBox} {lam χ γ ρ₀ : ℝ}
    (H : ResidualHyp B lam χ γ) :
    B.x ≤ 8 * (B.e + lam) ∧ B.h ≤ 8 * (B.e + lam) ∧
    B.y ≤ B.e + lam ∧ |B.r| ≤ 4 * (B.e + lam) ∧ 23 / 44 - lam ≤ B.b ∧
    5 / 11 - 2 * lam - χ / 2 ≤ B.b' ∧
    3 / 22 - lam - χ / 4 - γ ≤ B.a' - B.b' / 2 ∧
    13 / 132 - 2 * lam / 3 - χ / 6 ≤ B.t0 ∧ B.cstar ≤ 12 / 132 ∧
    B.j - B.b' / 2 ≤ -1 / 11 + 4 * lam + χ ∧ B.a' + B.h ≤ 7 / 11 + 4 * lam ∧
    1 / 33 + ρ₀ - 2 * γ / 3 ≤ B.threshold ρ₀ - B.k / 2 := by
  have hlo := residualLossLower H.khi H.hx H.hy
  have hr₀ := abs_nonneg B.r
  have hr₁ := le_abs_self B.r
  have hmin : 0 ≤ min B.x B.y := le_min H.hx H.hy
  have hx : B.x ≤ 8 * (B.e + lam) := by linarith only [hlo, H.hE, hr₀, hr₁, hmin, H.hy]
  have hh : B.h ≤ 8 * (B.e + lam) := by
    unfold ResidualBox.h
    linarith only [hlo, H.hE, hr₀, hr₁, hmin, H.hy]
  have hy : B.y ≤ B.e + lam := by linarith only [hlo, H.hE, hr₀, hr₁, hmin, H.hx]
  have hr : |B.r| ≤ 4 * (B.e + lam) := by
    linarith only [hlo, H.hE, hr₁, hmin, H.hx, H.hy]
  have he : B.e ≤ 1 / 44 := by
    unfold ResidualBox.e heightE
    linarith only [H.khi]
  have hb : 23 / 44 - lam ≤ B.b := by
    unfold ResidualBox.b
    unfold ResidualBox.e heightE at hy
    linarith only [hy, H.khi]
  have hfp : B.cstar + B.h = 2 * B.b' - 1 + B.r := by
    unfold ResidualBox.cstar ResidualBox.a' ResidualBox.b' ResidualBox.a ResidualBox.b ResidualBox.h
    ring
  have hjhi : B.j ≤ 2 * B.b' - 1 + B.r + χ := hfp ▸ H.hjhi
  have hb' : 5 / 11 - 2 * lam - χ / 2 ≤ B.b' := by
    linarith only [H.hj, hjhi, hr₁, hr, he]
  have hsplit : B.a' - B.b' / 2 = B.b' / 2 - B.x + B.y := by
    unfold ResidualBox.a' ResidualBox.b' ResidualBox.a ResidualBox.b
    ring
  have hs : 3 / 22 - lam - χ / 4 - γ ≤ B.a' - B.b' / 2 := by
    rw [hsplit]
    have ha := H.ha
    unfold ResidualBox.a at ha
    linarith only [ha, H.khi, H.hy, hb']
  have ha' : B.a' ≤ 6 / 11 := by
    unfold ResidualBox.a' ResidualBox.a
    linarith only [H.khi, H.hx, H.hdd]
  have ht : 13 / 132 - 2 * lam / 3 - χ / 6 ≤ B.t0 := by
    unfold ResidualBox.t0
    apply le_sub_iff_add_le.mpr
    exact le_min (by linarith only [hb']) (by linarith only [hb', ha'])
  have hcstar : B.cstar ≤ 12 / 132 := by
    unfold ResidualBox.cstar ResidualBox.a' ResidualBox.b' ResidualBox.a ResidualBox.b
    linarith only [H.khi, H.hx, H.hy, H.hdd]
  have hbp : B.b' ≤ 6 / 11 := by
    unfold ResidualBox.b' ResidualBox.b
    linarith only [H.khi, H.hy, H.hdd]
  have hhalf : B.j - B.b' / 2 ≤ -1 / 11 + 4 * lam + χ := by
    linarith only [hjhi, hr₁, hr, he, hbp]
  have har : B.a' + B.h = B.b' + B.r := by
    unfold ResidualBox.a' ResidualBox.b' ResidualBox.a ResidualBox.b ResidualBox.h
    ring
  have hah : B.a' + B.h ≤ 7 / 11 + 4 * lam := by
    rw [har]
    linarith only [hr₁, hr, he, hbp]
  have hthreshold : 1 / 33 + ρ₀ - 2 * γ / 3 ≤ B.threshold ρ₀ - B.k / 2 := by
    unfold ResidualBox.threshold
    linarith only [H.ha, H.khi, show 0 ≤ B.rhoReq from le_max_right _ _]
  exact ⟨hx, hh, hy, hr, hb, hb', hs, ht, hcstar, hhalf, hah, hthreshold⟩

theorem residualGeometry {B : ResidualBox} (H : ResidualHyp B 0 0 0) :
    B.x ≤ 8 * B.e ∧ B.h ≤ 8 * B.e ∧ B.y ≤ B.e ∧ |B.r| ≤ 4 * B.e ∧
    23 / 44 ≤ B.b ∧ max (1 / 2 - B.b') 0 ≤ B.dd ∧ 5 / 11 ≤ B.b' ∧
    3 / 22 ≤ B.a' - B.b' / 2 ∧ 13 / 132 ≤ B.t0 ∧ B.cstar ≤ 12 / 132 ∧
    B.j - B.b' / 2 ≤ -1 / 11 ∧ B.a' + B.h ≤ 7 / 11 := by
  rcases marginStability (ρ₀ := 0) H with
    ⟨hx, hh, hy, hr, hb, hb', hs, ht, hc, hj, ha, _⟩
  simp only [add_zero, mul_zero, sub_zero, zero_div] at hx hh hy hr hb hb' hs ht hj ha
  have hp : max (1 / 2 - B.b') 0 ≤ B.dd := by
    apply max_le _ H.hdd
    unfold ResidualBox.b'
    linarith only [hb]
  exact ⟨hx, hh, hy, hr, hb, hp, hb', hs, ht, hc, hj, ha⟩

theorem paddedPositivePart {B : ResidualBox} {lam χ γ : ℝ} (H : ResidualHyp B lam χ γ)
    (hlam : lam ≤ 1 / 44) : max (1 / 2 - B.b') 0 ≤ B.dd := by
  have hb := (marginStability (ρ₀ := 0) H).2.2.2.2.1
  apply max_le _ H.hdd
  unfold ResidualBox.b'
  linarith only [hb, hlam]

theorem paddedResidualGaps {B : ResidualBox} {lam χ γ : ℝ} (H : ResidualHyp B lam χ γ)
    (hlam : lam < 1 / 44) (hj : 4 * lam + χ < 1 / 11)
    (hs : lam + χ / 4 + γ < 3 / 22) :
    1 / 2 < B.b ∧ B.j < B.b' / 2 ∧ B.b' / 2 < B.a' ∧ 0 < B.t0 ∧
      B.t0 ≤ B.b' / 2 ∧ max (1 / 2 - B.b') 0 ≤ B.dd := by
  obtain ⟨_, _, _, _, hb, hb', hap, ht, _, hj', _, _⟩ := marginStability (ρ₀ := 0) H
  have ht' : B.t0 ≤ B.b' / 3 - 1 / 44 := sub_le_sub_right (min_le_left _ _) _
  exact ⟨by linarith only [hb, hlam], by linarith only [hj', hj], by linarith only [hap, hs],
    by linarith only [ht, hj], by linarith only [hb', ht', hj], paddedPositivePart H hlam.le⟩

theorem densityCancellation {B : ResidualBox} (hpos : max (1 / 2 - B.b') 0 ≤ B.dd) :
    B.densityEndpoint ≤ (11 * B.k - 6) / 8 - 11 * B.y / 8 +
      B.r / 4 - |B.r| / 2 - 9 * B.dd / 8 := by
  unfold ResidualBox.densityEndpoint ResidualBox.a' ResidualBox.b' ResidualBox.a
    ResidualBox.b ResidualBox.h at *
  linarith only [hpos]

theorem diagonalCancellation {B : ResidualBox} (hpos : max (1 / 2 - B.b') 0 ≤ B.dd) :
    B.diagonalEndpoint ≤ (7 * B.k - 4) / 8 + spectralNu * B.k / 4 -
      (7 / 8 + spectralNu / 4) * B.y + B.r / 4 - |B.r| / 2 -
      (5 / 8 + spectralNu / 4) * B.dd := by
  unfold ResidualBox.diagonalEndpoint ResidualBox.a' ResidualBox.b' ResidualBox.a
    ResidualBox.b ResidualBox.h at *
  norm_num only [spectralNu]
  linarith only [hpos]

theorem continuousCancellation (B : ResidualBox) :
    B.continuousEndpoint = (7 * B.k - 4) / 8 -
      7 * B.y / 8 + B.r / 4 - |B.r| / 2 - 7 * B.dd / 8 := by
  unfold ResidualBox.continuousEndpoint ResidualBox.a' ResidualBox.b' ResidualBox.a
    ResidualBox.b ResidualBox.h
  ring

theorem sharpDiagonalCancellation {B : ResidualBox} (hpos : max (1 / 2 - B.b') 0 ≤ B.dd) :
    B.diagonalEndpointSharp ≤ (7 * B.k - 4) / 8 + spectralNu / 2 * (1 - 3 * B.k / 2) -
      (7 / 8 - 3 * spectralNu / 4) * B.y +
      (1 / 4 - spectralNu / 2) * B.r - |B.r| / 2 -
      (5 / 8 - 3 * spectralNu / 4) * B.dd := by
  unfold ResidualBox.diagonalEndpointSharp ResidualBox.a' ResidualBox.b' ResidualBox.a
    ResidualBox.b ResidualBox.h at *
  norm_num only [spectralNu]
  linarith only [hpos]

def heightBudget (k ρ₀ : ℝ) : Fin 10 → ℝ :=
  ![(7 * k - 4) / 6 + 2 * heightE k - 1 / 44,
    -1 / 264, (11 * k - 6) / 8, (7 * k - 4) / 8 + spectralNu * k / 4,
    (7 * k - 4) / 8, -ρ₀, k - 1, 11 * k / 2 - 3, 4 * k - 5 / 2, 3 * k / 4 - 1 / 2]

theorem heightEndpoint (ρ₀ : ℝ) :
    heightE (6 / 11) = 1 / 44 ∧
    heightBudget (6 / 11) ρ₀ = ![-1 / 132, -1 / 264, 0, -1 / 128, -1 / 44, -ρ₀,
      -5 / 11, 0, -7 / 22, -1 / 11] ∧
    (7 * (6 / 11 : ℝ) - 4) / 8 + spectralNu / 2 * (1 - 3 * (6 / 11) / 2) = -9 / 704 := by
  refine ⟨by norm_num [heightE], ?_, by norm_num [spectralNu]⟩
  funext i
  fin_cases i <;> norm_num [heightBudget, heightE, spectralNu]

theorem balancedFiveNinthsObstruction :
    heightBudget (5 / 9) 0 2 = 1 / 72 ∧ heightBudget (5 / 9) 0 7 = 1 / 18 := by
  norm_num [heightBudget]

theorem balancedFiveNinthsActualDensity :
    ({ k := 5 / 9, x := 0, y := 0, r := 0, dd := 0,
        j := 1 / 9, t := 5 / 18 } : ResidualBox).densityEndpoint = 1 / 72 := by
  norm_num [ResidualBox.densityEndpoint, ResidualBox.a', ResidualBox.b', ResidualBox.a,
    ResidualBox.b, ResidualBox.h]

theorem spectralHeightSlack {k ρ₀ : ℝ} (_hlo : 9 / 17 ≤ k) (hhi : k < 6 / 11) (hρ : 0 < ρ₀) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ i, heightBudget k ρ₀ i ≤ -Δ := by
  let Δ : ℝ := min (1 / 264) (min ρ₀ (min ((6 - 11 * k) / 8) (3 - 11 * k / 2)))
  have h₀ : Δ ≤ 1 / 264 := min_le_left _ _
  have h₁ : Δ ≤ ρ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : Δ ≤ (6 - 11 * k) / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ : Δ ≤ 3 - 11 * k / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨Δ, lt_min (by norm_num) (lt_min hρ (lt_min (by linarith) (by linarith))), ?_⟩
  intro i
  fin_cases i <;> norm_num [heightBudget, heightE, spectralNu] <;> linarith

def numeratorWeil (B : ResidualBox) (ρ₀ : ℝ) : ℝ := B.weilBase - B.rhoReq - ρ₀
def numeratorRamanujan (B : ResidualBox) : ℝ := -1 + (B.a + B.b) / 2 + (B.r - |B.r|) / 2
def adaptiveFourthMoment (B : ResidualBox) (ρ₀ : ℝ) : ℝ := B.e - B.E + ρ₀ / 4

theorem adaptiveFourthMomentIdentity (B : ResidualBox) (ρ₀ : ℝ) :
    -(3 / 4) + B.a / 6 + B.b + max B.a B.b / 4 + B.r / 4 - |B.r| / 2 +
      (B.rhoReq + ρ₀) / 4 = adaptiveFourthMoment B ρ₀ := by
  unfold adaptiveFourthMoment ResidualBox.e heightE ResidualBox.E
    ResidualBox.L heightLoss ResidualBox.a ResidualBox.b
  rcases le_total B.x B.y with h | h
  · rw [min_eq_left h, max_eq_left (sub_le_sub_left h B.k)]
    ring
  · rw [min_eq_right h, max_eq_right (sub_le_sub_left h B.k)]
    ring

theorem numeratorWeilIdentity (B : ResidualBox) (ρ₀ : ℝ) :
    -1 + B.a / 2 + 2 * B.b - B.threshold ρ₀ + (B.r - |B.r|) / 2 =
      numeratorWeil B ρ₀ := by
  unfold ResidualBox.threshold numeratorWeil ResidualBox.weilBase
  ring

theorem numeratorRows {B : ResidualBox} {ρ₀ : ℝ} (hx : 0 ≤ B.x) (hy : 0 ≤ B.y) :
    numeratorWeil B ρ₀ ≤ -ρ₀ ∧ numeratorRamanujan B ≤ B.k - 1 := by
  constructor
  · unfold numeratorWeil ResidualBox.rhoReq
    linarith only [le_max_left B.weilBase 0]
  · unfold numeratorRamanujan ResidualBox.a ResidualBox.b
    linarith only [hx, hy, le_abs_self B.r]

theorem fourthMomentOutside {B : ResidualBox} {lam ρ₀ : ℝ} (h : B.e + lam < B.E) :
    adaptiveFourthMoment B ρ₀ ≤ -lam + ρ₀ / 4 := by
  unfold adaptiveFourthMoment
  linarith only [h]

theorem elementaryHeightSlack {k : ℝ} (_hk : 0 < k) (hhi : k < 9 / 17) :
    ∃ ρ₀ Δ : ℝ, 0 < ρ₀ ∧ 0 < Δ ∧
      (∀ B : ResidualBox, B.k = k → 0 ≤ B.x → 0 ≤ B.y →
        adaptiveFourthMoment B ρ₀ ≤ -Δ) ∧
      (∀ i : Fin 5, heightBudget k ρ₀ (Fin.natAdd 5 i) ≤ -Δ) := by
  have he : heightE k < 0 := by unfold heightE; linarith only [hhi]
  let ρ₀ : ℝ := -2 * heightE k
  let Δ : ℝ := min (-heightE k / 2) (1 / 264)
  have hΔ₀ : Δ ≤ -heightE k / 2 := min_le_left _ _
  have hΔ₁ : Δ ≤ 1 / 264 := min_le_right _ _
  refine ⟨ρ₀, Δ, by dsimp [ρ₀]; linarith only [he],
    lt_min (by linarith only [he]) (by norm_num), ?_, ?_⟩
  · intro B hB hx hy
    have hlo := residualLossLower (B := B) (by rw [hB]; linarith only [hhi]) hx hy
    have hE : 0 ≤ B.E := by
      linarith only [hlo, hx, hy, le_min hx hy, abs_nonneg B.r, le_abs_self B.r]
    unfold adaptiveFourthMoment ResidualBox.e
    rw [hB]
    dsimp [ρ₀]
    linarith only [hE, hΔ₀]
  · intro i
    fin_cases i <;> norm_num [heightBudget, Fin.natAdd, ρ₀] <;> linarith only [he, hhi, hΔ₀, hΔ₁]

theorem strictHeightSlack {k : ℝ} (hk : 0 < k) (hhi : k < 6 / 11) :
    (k < 9 / 17 ∧ ∃ ρ₀ Δ : ℝ, 0 < ρ₀ ∧ 0 < Δ ∧
      (∀ B : ResidualBox, B.k = k → 0 ≤ B.x → 0 ≤ B.y →
        adaptiveFourthMoment B ρ₀ ≤ -Δ) ∧
      (∀ i : Fin 5, heightBudget k ρ₀ (Fin.natAdd 5 i) ≤ -Δ)) ∨
    (9 / 17 ≤ k ∧ ∀ ρ₀ : ℝ, 0 < ρ₀ →
      ∃ Δ : ℝ, 0 < Δ ∧ ∀ i, heightBudget k ρ₀ i ≤ -Δ) := by
  rcases lt_or_ge k (9 / 17) with hlo | hlo
  · exact Or.inl ⟨hlo, elementaryHeightSlack hk hlo⟩
  · exact Or.inr ⟨hlo, fun _ hρ => spectralHeightSlack hlo hhi hρ⟩

theorem typeIPadded {B : ResidualBox} {lam χ γ : ℝ} (H : ResidualHyp B lam χ γ) :
    B.typeI0 ≤ B.k - 1 + 4 * (B.e + lam) + χ ∧
    B.typeI1 + χ / 2 ≤ heightBudget B.k 0 0 + 2 * lam + 3 * χ / 2 := by
  have hh := (marginStability (ρ₀ := 0) H).2.1
  have hlo := residualLossLower H.khi H.hx H.hy
  have hE : B.x / 6 + B.r - |B.r| / 2 ≤ 2 * (B.e + lam) := by
    linarith only [hlo, H.hE, H.hx, H.hy, le_min H.hx H.hy, le_abs_self B.r]
  have hj := H.hjhi
  constructor
  · unfold ResidualBox.typeI0 ResidualBox.m
    unfold ResidualBox.cstar at hj
    have hb : B.b' ≤ B.k := by
      unfold ResidualBox.b' ResidualBox.b
      linarith only [H.hy, H.hdd]
    linarith only [hj, hb, hh, abs_nonneg B.r]
  · have ht : B.t0 ≤ (1 - 2 * B.a' + B.b') / 3 - 1 / 44 :=
      sub_le_sub_right (min_le_right _ _) _
    unfold ResidualBox.typeI1 ResidualBox.m
    norm_num [heightBudget]
    change _ ≤ (7 * B.k - 4) / 6 + 2 * B.e - 1 / 44 + 2 * lam + 3 * χ / 2
    unfold ResidualBox.cstar ResidualBox.a' ResidualBox.a ResidualBox.b' ResidualBox.b
      ResidualBox.h at *
    linarith only [hj, ht, hE, H.hy, H.hdd]

theorem typeIIPadded {B : ResidualBox} {lam χ γ : ℝ} (H : ResidualHyp B lam χ γ)
    (hlt : B.t0 ≤ B.t) (hχ : 0 ≤ χ) (hlam : lam ≤ 1 / 11) :
    max B.typeII0 B.typeII1 ≤ -1 / 264 + lam / 3 + 13 * χ / 12 := by
  have ⟨_, _, _, _, _, _, _, ht, hc, _, hah, _⟩ := marginStability (ρ₀ := 0) H
  have hj := H.hjhi
  have eqc : B.cstar = B.a' + B.b' - 1 := rfl
  unfold ResidualBox.typeII0 ResidualBox.typeII1 ResidualBox.m
  apply max_le <;> linarith only [hj, ht, hc, hah, hlt, hχ, hlam, eqc, abs_nonneg B.r]

theorem typeIExact {B : ResidualBox} (H : ResidualHyp B 0 0 0) :
    max B.typeI0 B.typeI1 ≤ heightBudget B.k 0 0 := by
  have ⟨h₀, h₁⟩ := typeIPadded H
  have h₀' : B.typeI0 ≤ heightBudget B.k 0 0 := by
    simp only [add_zero] at h₀
    norm_num [heightBudget]
    change B.typeI0 ≤ (7 * B.k - 4) / 6 + 2 * B.e - 1 / 44
    unfold ResidualBox.e heightE at *
    linarith only [h₀, H.khi]
  exact max_le h₀' (by simpa using h₁)

theorem typeIIExact {B : ResidualBox} (H : ResidualHyp B 0 0 0) (hlt : B.t0 ≤ B.t) :
    max B.typeII0 B.typeII1 ≤ heightBudget B.k 0 1 := by
  simpa [heightBudget] using typeIIPadded H hlt (by norm_num) (by norm_num)

/-! ## Recentering the preliminary exponent inequalities -/

def ResidualBox.recenter (B : ResidualBox) : ResidualBox :=
  { B with
    x := max B.x 0
    y := max B.y 0
    r := max B.r (max B.y 0 - max B.x 0) }

theorem residualLossLipschitz {B B' : ResidualBox} {γ : ℝ} (hk : B'.k = B.k)
    (hx : |B'.x - B.x| ≤ γ) (hy : |B'.y - B.y| ≤ γ)
    (hr : |B'.r - B.r| ≤ 2 * γ) : |B'.E - B.E| ≤ 95 * γ / 24 := by
  have habsr := (abs_abs_sub_abs_le_abs_sub B'.r B.r).trans hr
  have hmin := (abs_min_sub_min_le_max B'.x B'.y B.x B.y).trans (max_le hx hy)
  have hL : |B'.L - B.L| ≤ 35 * γ / 12 := by
    unfold ResidualBox.L heightLoss
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hx).1, (abs_le.mp hy).1, (abs_le.mp hmin).1,
      (abs_le.mp habsr).1, (abs_le.mp hr).2],
      by linarith only [(abs_le.mp hx).2, (abs_le.mp hy).2, (abs_le.mp hmin).2,
        (abs_le.mp habsr).2, (abs_le.mp hr).1]⟩
  have hbase : |B'.weilBase - B.weilBase| ≤ 25 * γ / 6 := by
    unfold ResidualBox.weilBase ResidualBox.a ResidualBox.b
    rw [hk]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hx).1, (abs_le.mp hy).2,
      (abs_le.mp hr).1, (abs_le.mp habsr).2],
      by linarith only [(abs_le.mp hx).2, (abs_le.mp hy).1,
        (abs_le.mp hr).2, (abs_le.mp habsr).1]⟩
  have hρ : |B'.rhoReq - B.rhoReq| ≤ 25 * γ / 6 := by
    have hg : 0 ≤ γ := (abs_nonneg _).trans hx
    unfold ResidualBox.rhoReq
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le hbase ?_)
    simpa using (show 0 ≤ 25 * γ / 6 by linarith only [hg])
  unfold ResidualBox.E
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hL).1, (abs_le.mp hρ).2],
    by linarith only [(abs_le.mp hL).2, (abs_le.mp hρ).1]⟩

theorem geometricPadding {B : ResidualBox} {lam χ γ : ℝ}
    (hγ : 0 ≤ γ) (hklo : 9 / 17 ≤ B.k) (hkhi : B.k ≤ 6 / 11)
    (hx : -γ ≤ B.x) (hy : -γ ≤ B.y) (hh : -γ ≤ B.h) (hdd : 0 ≤ B.dd)
    (ha : 1 - B.k - γ ≤ B.a) (hE : B.E ≤ B.e + lam + γ)
    (hj : 0 ≤ B.j) (hjhi : B.j ≤ B.cstar + B.h + χ + γ) :
    |B.recenter.x - B.x| ≤ γ ∧ |B.recenter.y - B.y| ≤ γ ∧
    |B.recenter.r - B.r| ≤ 2 * γ ∧ |B.recenter.E - B.E| ≤ 95 * γ / 24 ∧
    ResidualHyp B.recenter (lam + 5 * γ) (χ + 3 * γ) (2 * γ) := by
  have hxlo : 0 ≤ B.recenter.x - B.x := sub_nonneg.mpr (le_max_left _ _)
  have hylo : 0 ≤ B.recenter.y - B.y := sub_nonneg.mpr (le_max_left _ _)
  have hrlo : 0 ≤ B.recenter.r - B.r := sub_nonneg.mpr (le_max_left _ _)
  have hxhi : B.recenter.x - B.x ≤ γ := by
    apply sub_le_iff_le_add.mpr
    exact max_le (by linarith only [hγ]) (by linarith only [hx])
  have hyhi : B.recenter.y - B.y ≤ γ := by
    apply sub_le_iff_le_add.mpr
    exact max_le (by linarith only [hγ]) (by linarith only [hy])
  have hrhi : B.recenter.r - B.r ≤ 2 * γ := by
    apply sub_le_iff_le_add.mpr
    apply max_le (by linarith only [hγ])
    change B.recenter.y - B.recenter.x ≤ _
    unfold ResidualBox.h at hh
    linarith only [hh, hxlo, hyhi]
  have hdx : |B.recenter.x - B.x| ≤ γ := by rwa [abs_of_nonneg hxlo]
  have hdy : |B.recenter.y - B.y| ≤ γ := by rwa [abs_of_nonneg hylo]
  have hdr : |B.recenter.r - B.r| ≤ 2 * γ := by rwa [abs_of_nonneg hrlo]
  have hdE := residualLossLipschitz (B := B) (B' := B.recenter) rfl hdx hdy hdr
  refine ⟨hdx, hdy, hdr, hdE, ⟨hklo, hkhi, le_max_right _ _, le_max_right _ _,
    hdd, ?_, ?_, ?_, hj, ?_⟩⟩
  · unfold ResidualBox.h
    linarith only [show B.recenter.y - B.recenter.x ≤ B.recenter.r from le_max_right _ _]
  · change 1 - B.k - 2 * γ ≤ B.k - B.recenter.x
    unfold ResidualBox.a at ha
    linarith only [ha, hxhi]
  · change B.recenter.E ≤ B.e + (lam + 5 * γ)
    linarith only [(abs_le.mp hdE).2, hE, hγ]
  · have freq (C : ResidualBox) : C.cstar + C.h = 2 * C.k - 2 * C.y - 2 * C.dd - 1 + C.r := by
      unfold ResidualBox.cstar ResidualBox.h ResidualBox.a' ResidualBox.b'
        ResidualBox.a ResidualBox.b
      ring
    rw [freq B.recenter]
    rw [freq B] at hjhi
    change B.j ≤ 2 * B.k - 2 * B.recenter.y - 2 * B.dd - 1 + B.recenter.r + (χ + 3 * γ)
    linarith only [hjhi, hyhi, hrlo]

theorem momentNormalizationDistance {B B' : ResidualBox} {γ : ℝ}
    (hx : |B'.x - B.x| ≤ γ) (hy : |B'.y - B.y| ≤ γ)
    (hr : |B'.r - B.r| ≤ 2 * γ) : |B'.h - B.h| ≤ 4 * γ := by
  unfold ResidualBox.h
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hx).1, (abs_le.mp hy).2, (abs_le.mp hr).1],
    by linarith only [(abs_le.mp hx).2, (abs_le.mp hy).1, (abs_le.mp hr).2]⟩

theorem residualShortIntervalLipschitz {B : ResidualBox} {γ : ℝ} (hγ : 0 ≤ γ)
    (hx : -γ ≤ B.x) (hy : -γ ≤ B.y) :
    |B.recenter.t0 - B.t0| ≤ 2 * γ / 3 ∧ |B.recenter.b' / 2 - B.b' / 2| ≤ γ / 2 := by
  have hdx : 0 ≤ B.recenter.x - B.x := sub_nonneg.mpr (le_max_left _ _)
  have hdy : 0 ≤ B.recenter.y - B.y := sub_nonneg.mpr (le_max_left _ _)
  have hx' : B.recenter.x - B.x ≤ γ := sub_le_iff_le_add.mpr
    (max_le (by linarith only [hγ]) (by linarith only [hx]))
  have hy' : B.recenter.y - B.y ≤ γ := sub_le_iff_le_add.mpr
    (max_le (by linarith only [hγ]) (by linarith only [hy]))
  have hda : B.recenter.a' - B.a' = -(B.recenter.x - B.x) := by
    unfold ResidualBox.a' ResidualBox.a
    change B.k - B.recenter.x - B.dd - (B.k - B.x - B.dd) = _
    ring
  have hdb : B.recenter.b' - B.b' = -(B.recenter.y - B.y) := by
    unfold ResidualBox.b' ResidualBox.b
    change B.k - B.recenter.y - B.dd - (B.k - B.y - B.dd) = _
    ring
  have hfirst : |B.recenter.b' / 3 - B.b' / 3| ≤ 2 * γ / 3 :=
    abs_le.mpr ⟨by linarith only [hdb, hy', hγ], by linarith only [hdb, hdy, hγ]⟩
  have hsecond : |(1 - 2 * B.recenter.a' + B.recenter.b') / 3 -
      (1 - 2 * B.a' + B.b') / 3| ≤ 2 * γ / 3 :=
    abs_le.mpr ⟨by linarith only [hda, hdb, hdx, hy', hγ],
      by linarith only [hda, hdb, hx', hdy]⟩
  constructor
  · unfold ResidualBox.t0
    rw [sub_sub_sub_cancel_right]
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le hfirst hsecond)
  · exact abs_le.mpr ⟨by linarith only [hdb, hy'], by linarith only [hdb, hdy, hγ]⟩

theorem clipShortFactor {B : ResidualBox} {γ : ℝ} (hγ : 0 ≤ γ) (hx : -γ ≤ B.x)
    (hy : -γ ≤ B.y) (hl : B.t0 - γ ≤ B.t) (hu : B.t ≤ B.b' / 2 + γ)
    (hn : B.recenter.t0 ≤ B.recenter.b' / 2) :
    ∃ t' : ℝ, B.recenter.t0 ≤ t' ∧ t' ≤ B.recenter.b' / 2 ∧ |t' - B.t| ≤ 2 * γ := by
  have ⟨hlo, hhi⟩ := residualShortIntervalLipschitz hγ hx hy
  let t' := max B.recenter.t0 (min (B.recenter.b' / 2) B.t)
  refine ⟨t', le_max_left _ _, max_le hn (min_le_left _ _), abs_le.mpr ⟨?_, ?_⟩⟩
  · have ha : B.t - 2 * γ ≤ B.recenter.b' / 2 := by
      linarith only [hu, (abs_le.mp hhi).1, hγ]
    have hb : B.t - 2 * γ ≤ B.t := by linarith only [hγ]
    have hh := (le_min ha hb).trans (le_max_right B.recenter.t0 _)
    linarith only [hh]
  · have ha : B.recenter.t0 ≤ B.t + 2 * γ := by
      linarith only [hl, (abs_le.mp hlo).2, hγ]
    have hb := (min_le_right (B.recenter.b' / 2) B.t).trans
      (show B.t ≤ B.t + 2 * γ by linarith only [hγ])
    linarith only [show t' ≤ B.t + 2 * γ from max_le ha hb]

end

end FareyGoldbach.TwistedMomentSixElevenths

namespace FareyGoldbach.TwistedMomentSixElevenths

noncomputable section

private def rawPos (x : ℝ) : ℝ := max x 0

private theorem rawPos_mono {x y : ℝ} (h : x ≤ y) : rawPos x ≤ rawPos y :=
  max_le_max h le_rfl

private theorem rawPos_shift (x y : ℝ) (hy : 0 ≤ y) :
    rawPos (x + y) ≤ rawPos x + y := by
  unfold rawPos
  exact max_le (by linarith [le_max_left x (0 : ℝ)])
    (by linarith [le_max_right x (0 : ℝ)])

private theorem rawPos_add (x y : ℝ) : rawPos (x + y) ≤ rawPos x + rawPos y := by
  unfold rawPos
  exact max_le (by linarith [le_max_left x (0 : ℝ), le_max_left y (0 : ℝ)])
    (by linarith [le_max_right x (0 : ℝ), le_max_right y (0 : ℝ)])

/-- The complete old density row of (5.25) in the four-times-exponent convention. -/
def densityRhs (a b j t : ℝ) : ℝ :=
  3 * j + 3 * t - 2 * a + max (1 / 2 - 2 * t) 0 +
    (7 / 32) * max (a + b - 1 - j) 0 + max (j - t) 0

/-- The discrete common diagonal row of (5.25). -/
def diagonalRhs (a b j t : ℝ) : ℝ :=
  2 * j + 3 * t - a - b + max (1 / 2 - 2 * t) 0 +
    (7 / 32) * max (a + b - 1 - j) 0 + (7 / 32) * max (t - j) 0 + max (j - t) 0

/-- The continuous spectrum row of (5.25). -/
def continuousRhs (a b j t : ℝ) : ℝ :=
  2 * j + 3 * t - a - b + max (b - a - t) 0 + 2 * max (j - t) 0

/-- Logarithmic scales in the raw spectral calculation of §5.1.
The fields a and b are the reduced scales a' and b'. -/
structure RawSpectralBox where
  a : ℝ
  b : ℝ
  j : ℝ
  t : ℝ
  s : ℝ
  g : ℝ
  q0 : ℝ
  u0 : ℝ
  v0 : ℝ
  rm : ℝ
  xv : ℝ
  kv : ℝ

namespace RawSpectralBox

def q (p : RawSpectralBox) : ℝ := 2 * p.t - 2 * p.s - p.g

def x0 (p : RawSpectralBox) : ℝ := p.j + p.t - p.s - p.g

def k0 (p : RawSpectralBox) : ℝ := p.b + p.t - p.a - 2 * p.s - p.g

def cStar (p : RawSpectralBox) : ℝ := p.a + p.b - 1

def alpha (p : RawSpectralBox) : ℝ := max (p.j - p.t) 0

def fibre (p : RawSpectralBox) : ℝ := max (p.j - p.t + p.s + p.g) 0

def m2 (p : RawSpectralBox) : ℝ := min (2 * p.j + p.fibre) (p.xv + 2 * p.fibre)

def d1 (p : RawSpectralBox) : ℝ := max ((1 - p.s) / 2 - p.q0) 0

def exceptional (p : RawSpectralBox) : ℝ :=
  max (2 * (p.q + p.b - p.t) - (1 - p.s) - p.xv - p.kv) 0

def arithmeticPrefix (p : RawSpectralBox) : ℝ := 2 * (p.t - p.b - 2 * p.s - p.g)

def discretePrefix (p : RawSpectralBox) : ℝ :=
  2 * (p.q0 - p.q) + p.u0 + p.v0 + p.d1 + (7 / 32) * p.exceptional

def densityRaw (p : RawSpectralBox) : ℝ :=
  p.arithmeticPrefix + p.discretePrefix +
    (2 * p.kv + p.xv + p.m2 - p.u0 - 2 * p.v0 - p.rm - p.q0)

def diagonalRaw (p : RawSpectralBox) : ℝ :=
  p.arithmeticPrefix + p.discretePrefix + (p.kv - p.v0 + p.m2)

def continuousRaw (p : RawSpectralBox) : ℝ :=
  p.arithmeticPrefix + 2 * p.j + p.fibre + p.kv +
    max (p.xv - p.q) 0 + max (p.kv - p.q) 0

end RawSpectralBox

/-- Exact scale inequalities, with frequency padding χ on the upper endpoint of K_V. -/
structure RawSpectralAdmissible (p : RawSpectralBox) (χ : ℝ) : Prop where
  padding_nonneg : 0 ≤ χ
  j_nonneg : 0 ≤ p.j
  s_nonneg : 0 ≤ p.s
  g_nonneg : 0 ≤ p.g
  short_le : p.s + p.g ≤ p.t
  q0_nonneg : 0 ≤ p.q0
  u0_nonneg : 0 ≤ p.u0
  v0_nonneg : 0 ≤ p.v0
  rm_nonneg : 0 ≤ p.rm
  xv_nonneg : 0 ≤ p.xv
  xv_le : p.xv ≤ p.x0
  kv_nonneg : 0 ≤ p.kv
  kv_le : p.kv ≤ p.k0 + χ
  level_u : p.q0 + p.u0 ≤ p.q
  level_v : p.q0 + p.v0 ≤ p.q

/-- Bounding the fibre does not require the stronger condition `j ≤ t`. -/
theorem rawFibre_le_j {p : RawSpectralBox} {χ : ℝ}
    (h : RawSpectralAdmissible p χ) : p.fibre ≤ p.j := by
  unfold RawSpectralBox.fibre
  exact max_le (by linarith [h.short_le]) h.j_nonneg

theorem rawFibre_le {p : RawSpectralBox} {χ : ℝ}
    (h : RawSpectralAdmissible p χ) : p.fibre ≤ p.s + p.g + p.alpha := by
  have hs := rawPos_shift (p.j - p.t) (p.s + p.g) (by linarith [h.s_nonneg, h.g_nonneg])
  unfold RawSpectralBox.fibre RawSpectralBox.alpha rawPos at *
  rw [show p.j - p.t + (p.s + p.g) = p.j - p.t + p.s + p.g by ring] at hs
  linarith

theorem rawX0_pos_le {p : RawSpectralBox} {χ : ℝ}
    (h : RawSpectralAdmissible p χ) : max (p.x0 - p.q) 0 ≤ p.s + p.alpha := by
  have hp := rawPos_shift (p.j - p.t) p.s h.s_nonneg
  rw [show p.x0 - p.q = (p.j - p.t) + p.s by
    unfold RawSpectralBox.x0 RawSpectralBox.q
    ring]
  change rawPos _ ≤ p.s + rawPos _
  linarith

theorem rawFibreCorner {p : RawSpectralBox} :
    p.x0 - (2 * p.j - p.fibre) = max (p.t - p.s - p.g - p.j) 0 := by
  unfold RawSpectralBox.x0 RawSpectralBox.fibre
  by_cases hs : 0 ≤ p.j - p.t + p.s + p.g
  · rw [max_eq_left hs, max_eq_right (by linarith : p.t - p.s - p.g - p.j ≤ 0)]
    ring
  · rw [max_eq_right (le_of_not_ge hs),
      max_eq_left (by linarith [lt_of_not_ge hs] : 0 ≤ p.t - p.s - p.g - p.j)]
    ring

theorem rawFibreCorner_mem {p : RawSpectralBox} {χ : ℝ}
    (h : RawSpectralAdmissible p χ) :
    0 ≤ 2 * p.j - p.fibre ∧ 2 * p.j - p.fibre ≤ p.x0 := by
  constructor
  · linarith [rawFibre_le_j h, h.j_nonneg]
  · have hc := rawFibreCorner (p := p)
    linarith [le_max_right (p.t - p.s - p.g - p.j) (0 : ℝ)]

private theorem rawLevelBounds {p : RawSpectralBox} {χ : ℝ}
    (h : RawSpectralAdmissible p χ) :
    p.q0 + p.d1 ≤ p.q + rawPos ((1 - p.s) / 2 - p.q) ∧
    2 * (p.q0 - p.q) + p.u0 + p.d1 ≤ rawPos ((1 - p.s) / 2 - p.q) := by
  have hd : 0 ≤ p.q - p.q0 := by linarith [h.level_v, h.v0_nonneg]
  have hp := rawPos_shift ((1 - p.s) / 2 - p.q) (p.q - p.q0) hd
  rw [show (1 - p.s) / 2 - p.q + (p.q - p.q0) = (1 - p.s) / 2 - p.q0 by ring] at hp
  change p.d1 ≤ _ at hp
  constructor <;> linarith [h.level_u]

private theorem rawLevelPos {p : RawSpectralBox} {χ : ℝ}
    (h : RawSpectralAdmissible p χ) :
    rawPos ((1 - p.s) / 2 - p.q) ≤ rawPos (1 / 2 - 2 * p.t) + 3 * p.s / 2 + p.g := by
  have hn : 0 ≤ 3 * p.s / 2 + p.g := by linarith [h.s_nonneg, h.g_nonneg]
  have hp := rawPos_shift (1 / 2 - 2 * p.t) (3 * p.s / 2 + p.g) hn
  rw [show 1 / 2 - 2 * p.t + (3 * p.s / 2 + p.g) = (1 - p.s) / 2 - p.q by
    unfold RawSpectralBox.q
    ring] at hp
  linarith

private theorem rawExceptionalAtK {p : RawSpectralBox} {χ : ℝ}
    (h : RawSpectralAdmissible p χ) :
    p.exceptional ≤ rawPos (p.cStar - p.j + p.x0 - p.xv) + (p.k0 + χ - p.kv) := by
  have hdiff : 0 ≤ p.k0 + χ - p.kv := sub_nonneg.mpr h.kv_le
  have hs := rawPos_shift (p.cStar - p.j + p.x0 - p.xv - χ) (p.k0 + χ - p.kv) hdiff
  rw [show p.cStar - p.j + p.x0 - p.xv - χ + (p.k0 + χ - p.kv) =
      2 * (p.q + p.b - p.t) - (1 - p.s) - p.xv - p.kv by
    unfold RawSpectralBox.cStar RawSpectralBox.x0 RawSpectralBox.k0 RawSpectralBox.q
    ring] at hs
  change p.exceptional ≤ _ at hs
  have hm := rawPos_mono (show p.cStar - p.j + p.x0 - p.xv - χ ≤
    p.cStar - p.j + p.x0 - p.xv by linarith [h.padding_nonneg])
  linarith

private theorem rawExceptionalAtX {p : RawSpectralBox} {χ : ℝ}
    (h : RawSpectralAdmissible p χ) :
    rawPos (p.cStar - p.j + p.x0 - p.xv) ≤ rawPos (p.cStar - p.j) + (p.x0 - p.xv) := by
  have hp := rawPos_shift (p.cStar - p.j) (p.x0 - p.xv) (sub_nonneg.mpr h.xv_le)
  rw [show p.cStar - p.j + p.x0 - p.xv =
    p.cStar - p.j + (p.x0 - p.xv) by ring]
  exact hp

private theorem rawFibrePeak {p : RawSpectralBox} {χ : ℝ}
    (h : RawSpectralAdmissible p χ) :
    p.m2 + (7 / 32) * rawPos (p.cStar - p.j + p.x0 - p.xv) ≤
      2 * p.j + p.fibre + (7 / 32) * (rawPos (p.cStar - p.j) + rawPos (p.t - p.j)) := by
  let xStar := 2 * p.j - p.fibre
  have hp := rawPos_add (p.cStar - p.j) (p.x0 - xStar)
  rw [show p.cStar - p.j + (p.x0 - xStar) = p.cStar - p.j + p.x0 - xStar by ring] at hp
  have hs : rawPos (p.x0 - xStar) ≤ rawPos (p.t - p.j) := by
    dsimp only [xStar]
    rw [rawFibreCorner]
    unfold rawPos
    rw [max_eq_left (le_max_right _ _)]
    exact max_le_max (by linarith [h.s_nonneg, h.g_nonneg]) le_rfl
  by_cases hx : p.xv ≤ xStar
  · have hv := rawPos_shift (p.cStar - p.j + p.x0 - xStar) (xStar - p.xv)
        (sub_nonneg.mpr hx)
    rw [show p.cStar - p.j + p.x0 - xStar + (xStar - p.xv) =
      p.cStar - p.j + p.x0 - p.xv by ring] at hv
    have hm : p.m2 ≤ p.xv + 2 * p.fibre := min_le_right _ _
    dsimp only [xStar] at hx hv hp hs
    linarith
  · have hv := rawPos_mono (show p.cStar - p.j + p.x0 - p.xv ≤
        p.cStar - p.j + p.x0 - xStar by linarith [le_of_not_ge hx])
    have hm : p.m2 ≤ 2 * p.j + p.fibre := min_le_left _ _
    linarith

/-- The complete density inequality absorbs frequency padding by at most 2χ. -/
theorem rawDensityPadded {p : RawSpectralBox} {χ : ℝ} (h : RawSpectralAdmissible p χ) :
    p.densityRaw ≤ densityRhs p.a p.b p.j p.t + 2 * χ := by
  have hF := rawFibre_le h
  have hm : p.m2 ≤ 2 * p.j + p.fibre := min_le_left _ _
  have hL := (rawLevelBounds h).1
  have hP := rawLevelPos h
  have hK := rawExceptionalAtK h
  have hX := rawExceptionalAtX h
  have hx := h.xv_le
  have hk := h.kv_le
  have hv := h.v0_nonneg
  have hr := h.rm_nonneg
  unfold RawSpectralBox.densityRaw RawSpectralBox.discretePrefix RawSpectralBox.arithmeticPrefix
    densityRhs
  simp only [RawSpectralBox.k0, RawSpectralBox.x0, RawSpectralBox.q, RawSpectralBox.cStar]
    at hL hP hK hX hx hk ⊢
  unfold rawPos at hL hP hK hX
  unfold RawSpectralBox.alpha at hF
  linarith [h.s_nonneg, h.g_nonneg]

/-- The common diagonal inequality has at most χ of frequency padding. -/
theorem rawDiagonalPadded {p : RawSpectralBox} {χ : ℝ} (h : RawSpectralAdmissible p χ) :
    p.diagonalRaw ≤ diagonalRhs p.a p.b p.j p.t + χ := by
  have hF := rawFibre_le h
  have hL := (rawLevelBounds h).2
  have hP := rawLevelPos h
  have hK := rawExceptionalAtK h
  have hX := rawFibrePeak h
  have hk := h.kv_le
  unfold RawSpectralBox.diagonalRaw RawSpectralBox.discretePrefix RawSpectralBox.arithmeticPrefix
    diagonalRhs
  simp only [RawSpectralBox.k0, RawSpectralBox.x0, RawSpectralBox.q, RawSpectralBox.cStar]
    at hL hP hK hX hk ⊢
  unfold rawPos at hL hP hK hX
  unfold RawSpectralBox.alpha at hF
  linarith [h.s_nonneg, h.g_nonneg]

/-- The continuous inequality absorbs frequency padding by at most 2χ. -/
theorem rawContinuousPadded {p : RawSpectralBox} {χ : ℝ} (h : RawSpectralAdmissible p χ) :
    p.continuousRaw ≤ continuousRhs p.a p.b p.j p.t + 2 * χ := by
  have hF := rawFibre_le h
  have hx : rawPos (p.xv - p.q) ≤ p.s + p.alpha :=
    (rawPos_mono (sub_le_sub_right h.xv_le p.q)).trans (rawX0_pos_le h)
  have hk := rawPos_mono (sub_le_sub_right h.kv_le p.q)
  have hP := rawPos_shift (p.k0 - p.q) χ h.padding_nonneg
  rw [show p.k0 + χ - p.q = p.k0 - p.q + χ by ring] at hk
  have hk0 : p.k0 - p.q = p.b - p.a - p.t := by
    unfold RawSpectralBox.k0 RawSpectralBox.q
    ring
  rw [hk0] at hk hP
  have hm := h.kv_le
  unfold RawSpectralBox.continuousRaw RawSpectralBox.arithmeticPrefix continuousRhs
  unfold RawSpectralBox.k0 at hm
  unfold rawPos at hx hk hP
  unfold RawSpectralBox.alpha at hF hx
  linarith [h.s_nonneg, h.g_nonneg]

/-- The three distinct padding costs before the regular spectral and moment factors. -/
theorem rawSpectralPadded {p : RawSpectralBox} {χ : ℝ} (h : RawSpectralAdmissible p χ) :
    p.densityRaw ≤ densityRhs p.a p.b p.j p.t + 2 * χ ∧
    p.diagonalRaw ≤ diagonalRhs p.a p.b p.j p.t + χ ∧
    p.continuousRaw ≤ continuousRhs p.a p.b p.j p.t + 2 * χ :=
  ⟨rawDensityPadded h, rawDiagonalPadded h, rawContinuousPadded h⟩

/-- The three inequalities (5.25) with no padding. -/
theorem rawSpectralRows {p : RawSpectralBox} (h : RawSpectralAdmissible p 0) :
    p.densityRaw ≤ densityRhs p.a p.b p.j p.t ∧
    p.diagonalRaw ≤ diagonalRhs p.a p.b p.j p.t ∧
    p.continuousRaw ≤ continuousRhs p.a p.b p.j p.t := by
  simpa only [mul_zero, add_zero] using rawSpectralPadded h

private theorem rawPos_drop {u v : ℝ} (h : v ≤ u) :
    max u 0 ≤ max v 0 + (u - v) := by
  change rawPos u ≤ rawPos v + (u - v)
  calc
    rawPos u = rawPos (v + (u - v)) := congrArg rawPos (by ring)
    _ ≤ _ := rawPos_shift v (u - v) (sub_nonneg.mpr h)

/-- The possible decreases of the positive parts cost at most (3(t_2-t_1)). -/
theorem spectralRows_mono_t (a b j : ℝ) :
    Monotone (densityRhs a b j) ∧ Monotone (diagonalRhs a b j) ∧
      Monotone (continuousRhs a b j) := by
  have hfall (t₁ t₂ : ℝ) (ht : t₁ ≤ t₂) :
      max (j - t₁) 0 ≤ max (j - t₂) 0 + (t₂ - t₁) ∧
      max (1 / 2 - 2 * t₁) 0 ≤ max (1 / 2 - 2 * t₂) 0 + 2 * (t₂ - t₁) ∧
      max (b - a - t₁) 0 ≤ max (b - a - t₂) 0 + (t₂ - t₁) := by
    refine ⟨?_, ?_, ?_⟩
    · linarith [rawPos_drop (u := j - t₁) (v := j - t₂) (by linarith)]
    · linarith [rawPos_drop (u := 1 / 2 - 2 * t₁) (v := 1 / 2 - 2 * t₂) (by linarith)]
    · linarith [rawPos_drop (u := b - a - t₁) (v := b - a - t₂) (by linarith)]
  refine ⟨?_, ?_, ?_⟩
  · intro t₁ t₂ ht
    obtain ⟨h₁, h₂, _⟩ := hfall t₁ t₂ ht
    unfold densityRhs
    linarith
  · intro t₁ t₂ ht
    obtain ⟨h₁, h₂, _⟩ := hfall t₁ t₂ ht
    have hp : max (t₁ - j) 0 ≤ max (t₂ - j) 0 :=
      max_le_max (sub_le_sub_right ht j) le_rfl
    unfold diagonalRhs
    linarith
  · intro t₁ t₂ ht
    obtain ⟨h₁, _, h₂⟩ := hfall t₁ t₂ ht
    unfold continuousRhs
    linarith

/-- The frequency variable is strictly increasing even across the fibre break. -/
theorem spectralRows_strictMono_j (a b t : ℝ) :
    StrictMono (fun j => densityRhs a b j t) ∧
      StrictMono (fun j => diagonalRhs a b j t) ∧
      StrictMono (fun j => continuousRhs a b j t) := by
  have hsteps (j₁ j₂ : ℝ) (hj : j₁ < j₂) :
      max (j₁ - t) 0 ≤ max (j₂ - t) 0 ∧
      max (a + b - 1 - j₁) 0 ≤ max (a + b - 1 - j₂) 0 + (j₂ - j₁) ∧
      max (t - j₁) 0 ≤ max (t - j₂) 0 + (j₂ - j₁) := by
    refine ⟨max_le_max (sub_le_sub_right hj.le t) le_rfl, ?_, ?_⟩
    · linarith [rawPos_drop (u := a + b - 1 - j₁) (v := a + b - 1 - j₂) (by linarith)]
    · linarith [rawPos_drop (u := t - j₁) (v := t - j₂) (by linarith)]
  refine ⟨?_, ?_, ?_⟩
  · intro j₁ j₂ hj
    obtain ⟨h₁, h₂, _⟩ := hsteps j₁ j₂ hj
    unfold densityRhs
    linarith
  · intro j₁ j₂ hj
    obtain ⟨h₁, h₂, h₃⟩ := hsteps j₁ j₂ hj
    unfold diagonalRhs
    linarith
  · intro j₁ j₂ hj
    obtain ⟨h₁, _, _⟩ := hsteps j₁ j₂ hj
    unfold continuousRhs
    linarith

private theorem spectralAtCorners {a b j t jp : ℝ} (hj : j ≤ jp) (ht : t ≤ b / 2) :
    densityRhs a b j t ≤ densityRhs a b jp (b / 2) ∧
    diagonalRhs a b j t ≤ diagonalRhs a b jp (b / 2) ∧
    continuousRhs a b j t ≤ continuousRhs a b jp (b / 2) := by
  obtain ⟨hd, hg, hc⟩ := spectralRows_mono_t a b j
  obtain ⟨hd', hg', hc'⟩ := spectralRows_strictMono_j a b (b / 2)
  exact ⟨(hd ht).trans (hd'.monotone hj), (hg ht).trans (hg'.monotone hj),
    (hc ht).trans (hc'.monotone hj)⟩

/-- Normalize after reaching the two upper endpoints. The only Bessel padding is
in the last two rows. The density term has no regular spectral scale factor. -/
theorem spectralEndpointReduction {a b j t h r χ : ℝ}
    (hj₀ : 0 ≤ j) (hj : j ≤ a + b - 1 + h + χ) (ht : t ≤ b / 2)
    (hh : 0 ≤ h) (hχ : 0 ≤ χ) (hb : 0 ≤ b) (hab : b / 2 ≤ a)
    (hclear : a + b - 1 + h + χ ≤ b / 2) :
    max (j - b / 2) 0 = 0 ∧
    (densityRhs a b j t + 2 * χ) / 4 - h / 2 - |r| / 2 ≤
      a / 4 + 9 * b / 8 - 3 / 4 + max (1 / 2 - b) 0 / 4 + h / 4 - |r| / 2 + 5 * χ / 4 ∧
    (diagonalRhs a b j t + χ) / 4 - h / 4 - |r| / 2 + χ / 2 ≤
      a / 4 + 5 * b / 8 - 1 / 2 + max (1 / 2 - b) 0 / 4 + h / 4 - |r| / 2 +
        (7 / 256) * b + 5 * χ / 4 ∧
    (continuousRhs a b j t + 2 * χ) / 4 - h / 4 - |r| / 2 + χ / 2 ≤
      a / 4 + 5 * b / 8 - 1 / 2 + h / 4 - |r| / 2 + 3 * χ / 2 := by
  obtain ⟨hd, hg, hc⟩ := spectralAtCorners hj ht
  have ha0 := max_eq_right (sub_nonpos.mpr hclear)
  have he0 : max (a + b - 1 - (a + b - 1 + h + χ)) 0 = 0 :=
    max_eq_right (by linarith only [hh, hχ])
  have hc0 : max (b - a - b / 2) 0 = 0 :=
    max_eq_right (by linarith only [hab])
  have hB : max (b / 2 - (a + b - 1 + h + χ)) 0 ≤ b / 2 :=
    max_le (by linarith only [hj, hj₀]) (by linarith only [hb])
  have hscale : 1 / 2 - 2 * (b / 2) = (1 / 2 : ℝ) - b := by ring
  unfold densityRhs at hd
  unfold diagonalRhs at hg
  unfold continuousRhs at hc
  rw [ha0, he0, hscale] at hd hg
  rw [ha0, hc0] at hc
  simp only [densityRhs, diagonalRhs, continuousRhs]
  exact ⟨max_eq_right (sub_nonpos.mpr (hj.trans hclear)), by linarith only [hd],
    by linarith only [hg, hB], by linarith only [hc]⟩

/-- The normalized endpoint bounds applied to the actual three raw quantities. -/
theorem spectralRawEndpointReduction {p : RawSpectralBox} {h r χ : ℝ}
    (hp : RawSpectralAdmissible p χ) (hj : p.j ≤ p.cStar + h + χ) (ht : p.t ≤ p.b / 2)
    (hh : 0 ≤ h) (hb : 0 ≤ p.b) (hab : p.b / 2 ≤ p.a)
    (hclear : p.cStar + h + χ ≤ p.b / 2) :
    p.densityRaw / 4 - h / 2 - |r| / 2 ≤
      p.a / 4 + 9 * p.b / 8 - 3 / 4 + max (1 / 2 - p.b) 0 / 4 + h / 4 - |r| / 2 +
        5 * χ / 4 ∧
    p.diagonalRaw / 4 - h / 4 - |r| / 2 + χ / 2 ≤
      p.a / 4 + 5 * p.b / 8 - 1 / 2 + max (1 / 2 - p.b) 0 / 4 + h / 4 - |r| / 2 +
        (7 / 256) * p.b + 5 * χ / 4 ∧
    p.continuousRaw / 4 - h / 4 - |r| / 2 + χ / 2 ≤
      p.a / 4 + 5 * p.b / 8 - 1 / 2 + h / 4 - |r| / 2 + 3 * χ / 2 := by
  obtain ⟨_, hd, hg, hc⟩ :=
    spectralEndpointReduction (r := r) hp.j_nonneg hj ht hh hp.padding_nonneg hb hab hclear
  obtain ⟨hd', hg', hc'⟩ := rawSpectralPadded hp
  exact ⟨by linarith only [hd, hd'], by linarith only [hg, hg'],
    by linarith only [hc, hc']⟩

/-- The centered common diagonal bound retaining the short-factor gap. -/
theorem spectralRefinedDiagonal {a b j t h r : ℝ}
    (hj : j ≤ a + b - 1 + h) (ht : t ≤ b / 2) (hh : 0 ≤ h)
    (hclear : a + b - 1 + h ≤ b / 2) :
    diagonalRhs a b j t / 4 - h / 4 - |r| / 2 ≤
      a / 4 + 5 * b / 8 - 1 / 2 + max (1 / 2 - b) 0 / 4 + h / 4 - |r| / 2 +
        (7 / 128) * (b / 2 - (a + b - 1 + h)) := by
  have hg := (spectralAtCorners (a := a) hj ht).2.1
  have he0 : max (a + b - 1 - (a + b - 1 + h)) 0 = 0 :=
    max_eq_right (by linarith only [hh])
  have hscale : 1 / 2 - 2 * (b / 2) = (1 / 2 : ℝ) - b := by ring
  unfold diagonalRhs at hg ⊢
  rw [max_eq_right (sub_nonpos.mpr hclear), max_eq_left (sub_nonneg.mpr hclear), he0,
    hscale] at hg
  linarith only [hg]

/-- The sharper centered diagonal inequality (5.29) in the original scales. -/
theorem spectralRefinedDiagonalCancellation {k x y r δ j t : ℝ}
    (hh : 0 ≤ x - y + r)
    (hj : j ≤ (k - x - δ) + (k - y - δ) - 1 + (x - y + r))
    (ht : t ≤ (k - y - δ) / 2)
    (hclear : (k - x - δ) + (k - y - δ) - 1 + (x - y + r) ≤ (k - y - δ) / 2)
    (hpos : max (1 / 2 - (k - y - δ)) 0 ≤ δ) :
    diagonalRhs (k - x - δ) (k - y - δ) j t / 4 - (x - y + r) / 4 - |r| / 2 ≤
      (7 * k - 4) / 8 + (7 / 128) * (1 - 3 * k / 2) -
        (7 / 8 - 21 / 256) * y + (1 / 4 - 7 / 128) * r - |r| / 2 -
        (5 / 8 - 21 / 256) * δ := by
  have hb := spectralRefinedDiagonal (r := r) hj ht hh hclear
  linarith only [hb, hpos]

/-- Both delicate ranges occur simultaneously in the padded admissibility contract. -/
theorem rawPaddingAllowsNegativeK0AndHighJ :
    ∃ p : RawSpectralBox, RawSpectralAdmissible p 1 ∧ p.k0 < 0 ∧ p.t < p.j := by
  let p : RawSpectralBox := ⟨2, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · constructor <;> norm_num [p, RawSpectralBox.x0, RawSpectralBox.k0, RawSpectralBox.q]
  · norm_num [p, RawSpectralBox.k0]
  · norm_num [p]

end
end FareyGoldbach.TwistedMomentSixElevenths

namespace FareyGoldbach.TwistedMomentSixElevenths

noncomputable section

/-! ## Stability of raw spectral constraints -/

/-- The nine raw scales before removing the dyadic perturbations.
The level exponent Q is supplied separately because its defining equality
holds up to the geometric tolerance. -/
structure RawSpectralApprox (p : RawSpectralBox) (Q χ γ : ℝ) : Prop where
  gamma_nonneg : 0 ≤ γ
  padding_nonneg : 0 ≤ χ
  j_nonneg : 0 ≤ p.j
  s_nonneg : 0 ≤ p.s
  g_nonneg : 0 ≤ p.g
  short_le : p.s + p.g ≤ p.t + γ
  q0_nonneg : 0 ≤ p.q0
  u0_nonneg : 0 ≤ p.u0
  v0_nonneg : 0 ≤ p.v0
  rm_nonneg : 0 ≤ p.rm
  xv_nonneg : 0 ≤ p.xv
  xv_le : p.xv ≤ p.x0 + γ
  kv_nonneg : 0 ≤ p.kv
  kv_le : p.kv ≤ p.k0 + χ + γ
  level_eq : |Q - p.q| ≤ γ
  level_u : p.q0 + p.u0 ≤ Q + γ
  level_v : p.q0 + p.v0 ≤ Q + γ

private theorem clip_drop {x bound δ : ℝ} (hδ : 0 ≤ δ) (h : x ≤ bound + δ) :
    |min x bound - x| ≤ δ := by
  rw [abs_of_nonpos (sub_nonpos.mpr (min_le_left _ _))]
  have hlo : x - δ ≤ min x bound :=
    le_min (by linarith only [hδ]) (by linarith only [h])
  linarith only [hlo]

/-- Recenter the defining relations by clipping the nonnegative level and
fibre coordinates. The retained K_V is legal with χ + 12γ, even if K₀ < 0. -/
theorem rawGeometricRecentering {p : RawSpectralBox} {Q χ γ a b t : ℝ}
    (hp : RawSpectralApprox p Q χ γ) (ha : |a - p.a| ≤ γ)
    (hb : |b - p.b| ≤ γ) (ht : |t - p.t| ≤ 2 * γ) (ht₀ : 0 ≤ t) :
    ∃ p' : RawSpectralBox,
      p'.a = a ∧ p'.b = b ∧ p'.j = p.j ∧ p'.t = t ∧
      RawSpectralAdmissible p' (χ + 12 * γ) ∧
      |p'.q - Q| ≤ 11 * γ ∧
      |p'.a - p.a| ≤ 12 * γ ∧ |p'.b - p.b| ≤ 12 * γ ∧
      |p'.j - p.j| ≤ 12 * γ ∧ |p'.t - p.t| ≤ 12 * γ ∧
      |p'.s - p.s| ≤ 3 * γ ∧ |p'.g - p.g| ≤ 3 * γ ∧
      |p'.q0 - p.q0| ≤ 12 * γ ∧ |p'.u0 - p.u0| ≤ 12 * γ ∧
      |p'.v0 - p.v0| ≤ 12 * γ ∧ |p'.rm - p.rm| ≤ 12 * γ ∧
      |p'.xv - p.xv| ≤ 6 * γ ∧ |p'.kv - p.kv| ≤ 12 * γ ∧
      |p'.s - p.s| + |p'.g - p.g| ≤ 3 * γ := by
  let s' := min p.s t
  let g' := min p.g (t - s')
  let Q' := 2 * t - 2 * s' - g'
  let q0' := min p.q0 Q'
  let u0' := min p.u0 (Q' - q0')
  let v0' := min p.v0 (Q' - q0')
  let X' := p.j + t - s' - g'
  let xv' := min p.xv X'
  have hγ := hp.gamma_nonneg
  have hs₀ : 0 ≤ s' := le_min hp.s_nonneg ht₀
  have hst : s' ≤ t := min_le_right _ _
  have hg₀ : 0 ≤ g' := le_min hp.g_nonneg (sub_nonneg.mpr hst)
  have hsgt : s' + g' ≤ t := by
    have := min_le_right p.g (t - s')
    linarith only [this]
  have hsum : s' + g' = min (p.s + p.g) t := by
    by_cases hs : p.s ≤ t
    · dsimp only [s', g']
      rw [min_eq_left hs]
      by_cases hg : p.g ≤ t - p.s
      · rw [min_eq_left hg, min_eq_left (by linarith only [hg] : p.s + p.g ≤ t)]
      · rw [min_eq_right (le_of_not_ge hg),
          min_eq_right (by linarith only [le_of_not_ge hg] : t ≤ p.s + p.g)]
        ring
    · dsimp only [s', g']
      have hst' : t ≤ p.s := le_of_not_ge hs
      rw [min_eq_right hst', sub_self, min_eq_right hp.g_nonneg, add_zero,
        min_eq_right (by linarith only [hst', hp.g_nonneg] : t ≤ p.s + p.g)]
  have hsDrop : 0 ≤ p.s - s' := sub_nonneg.mpr (min_le_left _ _)
  have hgDrop : 0 ≤ p.g - g' := sub_nonneg.mpr (min_le_left _ _)
  have hsumDrop : p.s - s' + (p.g - g') ≤ 3 * γ := by
    have hs : p.s + p.g - 3 * γ ≤ s' + g' := by
      rw [hsum]
      exact le_min (by linarith only [hγ])
        (by linarith only [hp.short_le, (abs_le.mp ht).1])
    linarith only [hs]
  have hq₀ : 0 ≤ Q' := by dsimp [Q']; linarith only [hsgt, hg₀]
  have hq : |Q' - Q| ≤ 11 * γ := by
    apply abs_le.mpr
    have hQ := abs_le.mp hp.level_eq
    dsimp only [Q', RawSpectralBox.q] at hQ ⊢
    exact ⟨by linarith only [hQ.2, (abs_le.mp ht).1, hsDrop, hgDrop, hγ],
      by linarith only [hQ.1, (abs_le.mp ht).2, hsumDrop, hgDrop]⟩
  have hq0₀ : 0 ≤ q0' := le_min hp.q0_nonneg hq₀
  have hq0le : q0' ≤ Q' := min_le_right _ _
  have hq0red : q0' ≤ p.q0 := min_le_left _ _
  have hu₀ : 0 ≤ u0' := le_min hp.u0_nonneg (sub_nonneg.mpr hq0le)
  have hv₀ : 0 ≤ v0' := le_min hp.v0_nonneg (sub_nonneg.mpr hq0le)
  have hu : q0' + u0' ≤ Q' := by
    have := min_le_right p.u0 (Q' - q0')
    linarith only [this]
  have hv : q0' + v0' ≤ Q' := by
    have := min_le_right p.v0 (Q' - q0')
    linarith only [this]
  have hX₀ : 0 ≤ X' := by dsimp [X']; linarith only [hp.j_nonneg, hsgt]
  have hq0diff : |q0' - p.q0| ≤ 12 * γ :=
    clip_drop (by positivity) (by linarith only [hp.level_u, hp.u0_nonneg, (abs_le.mp hq).1])
  have hudiff : |u0' - p.u0| ≤ 12 * γ :=
    clip_drop (by positivity) (by linarith only [hp.level_u, (abs_le.mp hq).1, hq0red])
  have hvdiff : |v0' - p.v0| ≤ 12 * γ :=
    clip_drop (by positivity) (by linarith only [hp.level_v, (abs_le.mp hq).1, hq0red])
  have hxdiff : |xv' - p.xv| ≤ 6 * γ := by
    apply clip_drop (by positivity)
    have hx := hp.xv_le
    dsimp only [X', RawSpectralBox.x0] at hx ⊢
    linarith only [hx, (abs_le.mp ht).1, hsDrop, hgDrop, hγ]
  let p' : RawSpectralBox :=
    { a := a, b := b, j := p.j, t := t, s := s', g := g', q0 := q0',
      u0 := u0', v0 := v0', rm := p.rm, xv := xv', kv := p.kv }
  have hK : p'.kv ≤ p'.k0 + (χ + 12 * γ) := by
    have hOld := hp.kv_le
    unfold RawSpectralBox.k0 at hOld ⊢
    dsimp only [p']
    linarith only [hOld, (abs_le.mp ha).2, (abs_le.mp hb).1, (abs_le.mp ht).1,
      hsDrop, hgDrop, hγ]
  have hadm : RawSpectralAdmissible p' (χ + 12 * γ) :=
    ⟨by linarith only [hp.padding_nonneg, hγ], hp.j_nonneg, hs₀, hg₀, hsgt,
      hq0₀, hu₀, hv₀, hp.rm_nonneg, le_min hp.xv_nonneg hX₀, min_le_right _ _,
      hp.kv_nonneg, hK, hu, hv⟩
  have hγ12 : γ ≤ 12 * γ := by linarith only [hγ]
  have hγ12₀ : 0 ≤ 12 * γ := by positivity
  refine ⟨p', rfl, rfl, rfl, rfl, hadm, hq, ha.trans hγ12, hb.trans hγ12,
    ?_, ht.trans (by linarith only [hγ]), ?_, ?_, hq0diff, hudiff, hvdiff, ?_, hxdiff, ?_, ?_⟩
  · simpa [p'] using hγ12₀
  · change |s' - p.s| ≤ 3 * γ
    rw [abs_of_nonpos (by linarith only [hsDrop])]
    linarith only [hsDrop, hgDrop, hsumDrop, hγ]
  · change |g' - p.g| ≤ 3 * γ
    rw [abs_of_nonpos (by linarith only [hgDrop])]
    linarith only [hsDrop, hgDrop, hsumDrop, hγ]
  · simpa [p'] using hγ12₀
  · simpa [p'] using hγ12₀

  · change |s' - p.s| + |g' - p.g| ≤ 3 * γ
    rw [abs_of_nonpos (sub_nonpos.mpr (min_le_left _ _)),
      abs_of_nonpos (sub_nonpos.mpr (min_le_left _ _))]
    linarith only [hsumDrop]

/-! ## Stability under preliminary scale perturbations -/

structure RawSpectralDistance (p p' : RawSpectralBox) (d : ℝ) : Prop where
  a : |p'.a - p.a| ≤ d
  b : |p'.b - p.b| ≤ d
  j : |p'.j - p.j| ≤ d
  t : |p'.t - p.t| ≤ d
  s : |p'.s - p.s| ≤ d
  g : |p'.g - p.g| ≤ d
  q0 : |p'.q0 - p.q0| ≤ d
  u0 : |p'.u0 - p.u0| ≤ d
  v0 : |p'.v0 - p.v0| ≤ d
  rm : |p'.rm - p.rm| ≤ d
  xv : |p'.xv - p.xv| ≤ d
  kv : |p'.kv - p.kv| ≤ d

private theorem maxZeroDistance {x y d : ℝ} (h : |x - y| ≤ d) :
    |max x 0 - max y 0| ≤ d := by
  apply (abs_max_sub_max_le_max x 0 y 0).trans
  exact max_le h (by simpa using (abs_nonneg (x - y)).trans h)

theorem rawSpectralLipschitz {p p' : RawSpectralBox} {d : ℝ}
    (H : RawSpectralDistance p p' d) :
    |p'.densityRaw - p.densityRaw| ≤ 30 * d ∧
    |p'.diagonalRaw - p.diagonalRaw| ≤ 30 * d ∧
    |p'.continuousRaw - p.continuousRaw| ≤ 30 * d := by
  have hd : 0 ≤ d := (abs_nonneg _).trans H.t
  have ht := abs_le.mp H.t
  have hs := abs_le.mp H.s
  have hg := abs_le.mp H.g
  have hb := abs_le.mp H.b
  have hj := abs_le.mp H.j
  have hq0 := abs_le.mp H.q0
  have hu0 := abs_le.mp H.u0
  have hv0 := abs_le.mp H.v0
  have hrm := abs_le.mp H.rm
  have hxv := abs_le.mp H.xv
  have hkv := abs_le.mp H.kv
  have hq : |p'.q - p.q| ≤ 5 * d := by
    unfold RawSpectralBox.q
    exact abs_le.mpr ⟨by linarith only [ht.1, hs.2, hg.2],
      by linarith only [ht.2, hs.1, hg.1]⟩
  have hf : |p'.fibre - p.fibre| ≤ 4 * d := by
    unfold RawSpectralBox.fibre
    apply maxZeroDistance
    exact abs_le.mpr ⟨by linarith only [hj.1, ht.2, hs.1, hg.1],
      by linarith only [hj.2, ht.1, hs.2, hg.2]⟩
  have hm : |p'.m2 - p.m2| ≤ 9 * d := by
    unfold RawSpectralBox.m2
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    apply max_le
    · exact abs_le.mpr ⟨by linarith only [hj.1, (abs_le.mp hf).1, hd],
        by linarith only [hj.2, (abs_le.mp hf).2, hd]⟩
    · exact abs_le.mpr ⟨by linarith only [hxv.1, (abs_le.mp hf).1],
        by linarith only [hxv.2, (abs_le.mp hf).2]⟩
  have hD : |p'.d1 - p.d1| ≤ 3 * d / 2 := by
    unfold RawSpectralBox.d1
    apply maxZeroDistance
    exact abs_le.mpr ⟨by linarith only [hs.2, hq0.2], by linarith only [hs.1, hq0.1]⟩
  have hE : |p'.exceptional - p.exceptional| ≤ 17 * d := by
    unfold RawSpectralBox.exceptional
    apply maxZeroDistance
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hq).1, hb.1, ht.2, hs.1, hxv.2, hkv.2],
      by linarith only [(abs_le.mp hq).2, hb.2, ht.1, hs.2, hxv.1, hkv.1]⟩
  have hX : |max (p'.xv - p'.q) 0 - max (p.xv - p.q) 0| ≤ 6 * d := by
    apply maxZeroDistance
    exact abs_le.mpr ⟨by linarith only [hxv.1, (abs_le.mp hq).2],
      by linarith only [hxv.2, (abs_le.mp hq).1]⟩
  have hK : |max (p'.kv - p'.q) 0 - max (p.kv - p.q) 0| ≤ 6 * d := by
    apply maxZeroDistance
    exact abs_le.mpr ⟨by linarith only [hkv.1, (abs_le.mp hq).2],
      by linarith only [hkv.2, (abs_le.mp hq).1]⟩
  have dens (c : RawSpectralBox) :
      c.densityRaw = -2 * c.t - 2 * c.b + c.q0 - c.v0 - c.rm + c.d1 +
        (7 / 32) * c.exceptional + 2 * c.kv + c.xv + c.m2 := by
    unfold RawSpectralBox.densityRaw RawSpectralBox.arithmeticPrefix
      RawSpectralBox.discretePrefix RawSpectralBox.q
    ring
  have diag (c : RawSpectralBox) :
      c.diagonalRaw = -2 * c.t - 2 * c.b + 2 * c.q0 + c.u0 + c.d1 +
        (7 / 32) * c.exceptional + c.kv + c.m2 := by
    unfold RawSpectralBox.diagonalRaw RawSpectralBox.arithmeticPrefix
      RawSpectralBox.discretePrefix RawSpectralBox.q
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [dens p', dens p]
    exact abs_le.mpr
      ⟨by linarith only [hd, ht.2, hb.2, hq0.1, hv0.2, hrm.2,
          (abs_le.mp hD).1, (abs_le.mp hE).1, hkv.1, hxv.1, (abs_le.mp hm).1],
       by linarith only [hd, ht.1, hb.1, hq0.2, hv0.1, hrm.1,
          (abs_le.mp hD).2, (abs_le.mp hE).2, hkv.2, hxv.2, (abs_le.mp hm).2]⟩
  · rw [diag p', diag p]
    exact abs_le.mpr
      ⟨by linarith only [hd, ht.2, hb.2, hq0.1, hu0.1, (abs_le.mp hD).1,
          (abs_le.mp hE).1, hkv.1, (abs_le.mp hm).1],
       by linarith only [hd, ht.1, hb.1, hq0.2, hu0.2, (abs_le.mp hD).2,
          (abs_le.mp hE).2, hkv.2, (abs_le.mp hm).2]⟩
  · unfold RawSpectralBox.continuousRaw RawSpectralBox.arithmeticPrefix
    exact abs_le.mpr
      ⟨by linarith only [hd, ht.1, hb.2, hs.2, hg.2, hj.1, (abs_le.mp hf).1,
          hkv.1, (abs_le.mp hX).1, (abs_le.mp hK).1],
       by linarith only [hd, ht.2, hb.1, hs.1, hg.1, hj.2, (abs_le.mp hf).2,
          hkv.2, (abs_le.mp hX).2, (abs_le.mp hK).2]⟩

theorem rawGeometricPadding {p p' : RawSpectralBox} {γ h h' r r' : ℝ}
    (H : RawSpectralDistance p p' (12 * γ)) (hh : |h' - h| ≤ 4 * γ)
    (hr : |r' - r| ≤ 2 * γ) :
    |p'.densityRaw - p.densityRaw| ≤ 500 * γ ∧
    |p'.diagonalRaw - p.diagonalRaw| ≤ 500 * γ ∧
    |p'.continuousRaw - p.continuousRaw| ≤ 500 * γ ∧
    |(p'.densityRaw / 4 - h' / 2 - |r'| / 2) -
      (p.densityRaw / 4 - h / 2 - |r| / 2)| ≤ 500 * γ ∧
    |(p'.diagonalRaw / 4 - h' / 4 - |r'| / 2) -
      (p.diagonalRaw / 4 - h / 4 - |r| / 2)| ≤ 500 * γ ∧
    |(p'.continuousRaw / 4 - h' / 4 - |r'| / 2) -
      (p.continuousRaw / 4 - h / 4 - |r| / 2)| ≤ 500 * γ := by
  have hg : 0 ≤ γ := by linarith only [(abs_nonneg _).trans hr]
  have habs := (abs_abs_sub_abs_le_abs_sub r' r).trans hr
  obtain ⟨hD, hG, hC⟩ := rawSpectralLipschitz H
  refine ⟨hD.trans (by linarith), hG.trans (by linarith), hC.trans (by linarith),
    abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hg, (abs_le.mp hD).1, (abs_le.mp hh).2, (abs_le.mp habs).2]
  · linarith only [hg, (abs_le.mp hD).2, (abs_le.mp hh).1, (abs_le.mp habs).1]
  · linarith only [hg, (abs_le.mp hG).1, (abs_le.mp hh).2, (abs_le.mp habs).2]
  · linarith only [hg, (abs_le.mp hG).2, (abs_le.mp hh).1, (abs_le.mp habs).1]
  · linarith only [hg, (abs_le.mp hC).1, (abs_le.mp hh).2, (abs_le.mp habs).2]
  · linarith only [hg, (abs_le.mp hC).2, (abs_le.mp hh).1, (abs_le.mp habs).1]

/-! ## From the raw spectrum to the normalized residual bounds -/

/-- Relating the raw row calculation to the actual residual geometry keeps
the density saving and the two Bessel charges distinct. -/
theorem residualRawSpectralBudget {B : ResidualBox} {p : RawSpectralBox} {lam χ γ : ℝ}
    (H : ResidualHyp B lam χ γ) (hp : RawSpectralAdmissible p χ)
    (hpa : p.a = B.a') (hpb : p.b = B.b') (hpj : p.j = B.j) (hpt : p.t = B.t)
    (ht : B.t ≤ B.b' / 2) (hlam : lam ≤ 1 / 44) (hfreq : 4 * lam + χ ≤ 1 / 11)
    (hsep : lam + χ / 4 + γ ≤ 3 / 22) :
    p.densityRaw / 4 - B.h / 2 - |B.r| / 2 ≤
      (11 * B.k - 6) / 8 - 11 * B.y / 8 + B.r / 4 - |B.r| / 2 - 9 * B.dd / 8 +
        5 * χ / 4 ∧
    p.diagonalRaw / 4 - B.h / 4 - |B.r| / 2 + χ / 2 ≤
      (7 * B.k - 4) / 8 + spectralNu * B.k / 4 + 5 * χ / 4 ∧
    p.continuousRaw / 4 - B.h / 4 - |B.r| / 2 + χ / 2 ≤
      (7 * B.k - 4) / 8 + 3 * χ / 2 := by
  obtain ⟨_, _, _, hr, _, hb, ha, _, _, _, _, _⟩ := marginStability (ρ₀ := 0) H
  have he : B.e ≤ 1 / 44 := by
    unfold ResidualBox.e heightE
    linarith only [H.khi]
  have hbmax : B.b' ≤ 6 / 11 := by
    unfold ResidualBox.b' ResidualBox.b
    linarith only [H.hy, H.hdd, H.khi]
  have hid : p.cStar + B.h = 2 * B.b' - 1 + B.r := by
    unfold RawSpectralBox.cStar
    rw [hpa, hpb]
    unfold ResidualBox.a' ResidualBox.b' ResidualBox.a ResidualBox.b ResidualBox.h
    ring
  have hclear : p.cStar + B.h + χ ≤ p.b / 2 := by
    rw [hid, hpb]
    linarith only [hr, le_abs_self B.r, he, hbmax, hfreq]
  have hj : p.j ≤ p.cStar + B.h + χ := by
    rw [hpj]
    have h := H.hjhi
    unfold ResidualBox.cstar at h
    simpa [RawSpectralBox.cStar, hpa, hpb] using h
  have hb₀ : 0 ≤ p.b := by
    rw [hpb]
    linarith only [hb, hfreq]
  have hab : p.b / 2 ≤ p.a := by
    rw [hpa, hpb]
    linarith only [ha, hsep]
  obtain ⟨hd, hg, hc⟩ :=
    spectralRawEndpointReduction (r := B.r) hp hj (by rwa [hpt, hpb]) H.hh hb₀ hab hclear
  simp only [hpa, hpb] at hd hg hc
  have hpos := paddedPositivePart H hlam
  have hD := densityCancellation hpos
  have hG := diagonalCancellation hpos
  have hC := continuousCancellation B
  unfold ResidualBox.densityEndpoint at hD
  unfold ResidualBox.diagonalEndpoint spectralNu at hG
  unfold ResidualBox.continuousEndpoint at hC
  unfold spectralNu
  refine ⟨by linarith only [hd, hD], ?_, ?_⟩
  · linarith only [hg, hG, H.hy, H.hdd, le_abs_self B.r, abs_nonneg B.r]
  · linarith only [hc, hC, H.hy, H.hdd, le_abs_self B.r, abs_nonneg B.r]

/-- Raw affine rows at the independently measured level exponent. -/
def RawSpectralBox.exceptionalAtLevel (p : RawSpectralBox) (Q : ℝ) : ℝ :=
  max (2 * (Q + p.b - p.t) - (1 - p.s) - p.xv - p.kv) 0

def RawSpectralBox.densityRawAtLevel (p : RawSpectralBox) (Q : ℝ) : ℝ :=
  p.densityRaw + 2 * (p.q - Q) + (7/32) * (p.exceptionalAtLevel Q - p.exceptional)

def RawSpectralBox.diagonalRawAtLevel (p : RawSpectralBox) (Q : ℝ) : ℝ :=
  p.diagonalRaw + 2 * (p.q - Q) + (7/32) * (p.exceptionalAtLevel Q - p.exceptional)

def RawSpectralBox.continuousRawAtLevel (p : RawSpectralBox) (Q : ℝ) : ℝ :=
  p.continuousRaw + (max (p.xv - Q) 0 - max (p.xv - p.q) 0) +
    (max (p.kv - Q) 0 - max (p.kv - p.q) 0)

theorem rawLevelPerturbation {p : RawSpectralBox} {Q γ : ℝ}
    (hQ : |Q - p.q| ≤ γ) :
    |p.densityRawAtLevel Q - p.densityRaw| ≤ 3 * γ ∧
    |p.diagonalRawAtLevel Q - p.diagonalRaw| ≤ 3 * γ ∧
    |p.continuousRawAtLevel Q - p.continuousRaw| ≤ 2 * γ := by
  have hd := abs_le.mp hQ
  have hg : 0 ≤ γ := (abs_nonneg _).trans hQ
  have he : |p.exceptionalAtLevel Q - p.exceptional| ≤ 2 * γ := by
    unfold RawSpectralBox.exceptionalAtLevel RawSpectralBox.exceptional
    apply maxZeroDistance
    exact abs_le.mpr ⟨by linarith only [hd.1], by linarith only [hd.2]⟩
  have hc (X : ℝ) : |max (X - Q) 0 - max (X - p.q) 0| ≤ γ := by
    apply maxZeroDistance
    exact abs_le.mpr ⟨by linarith only [hd.2], by linarith only [hd.1]⟩
  unfold RawSpectralBox.densityRawAtLevel RawSpectralBox.diagonalRawAtLevel
    RawSpectralBox.continuousRawAtLevel
  exact ⟨abs_le.mpr ⟨by linarith only [hd.2, (abs_le.mp he).1, hg],
      by linarith only [hd.1, (abs_le.mp he).2, hg]⟩,
    abs_le.mpr ⟨by linarith only [hd.2, (abs_le.mp he).1, hg],
      by linarith only [hd.1, (abs_le.mp he).2, hg]⟩,
    abs_le.mpr ⟨by linarith only [(abs_le.mp (hc p.xv)).1, (abs_le.mp (hc p.kv)).1],
      by linarith only [(abs_le.mp (hc p.xv)).2, (abs_le.mp (hc p.kv)).2]⟩⟩

theorem rawRecenterAndControl {p : RawSpectralBox} {Q χ γ a b t h h' r r' : ℝ}
    (hp : RawSpectralApprox p Q χ γ) (ha : |a - p.a| ≤ γ)
    (hb : |b - p.b| ≤ γ) (ht : |t - p.t| ≤ 2 * γ) (ht₀ : 0 ≤ t)
    (hh : |h' - h| ≤ 4 * γ) (hr : |r' - r| ≤ 2 * γ) :
    ∃ p' : RawSpectralBox, p'.a = a ∧ p'.b = b ∧ p'.j = p.j ∧ p'.t = t ∧
      RawSpectralAdmissible p' (χ + 12 * γ) ∧ |p'.q - Q| ≤ 11 * γ ∧
      |(p'.densityRaw / 4 - h' / 2 - |r'| / 2) -
        (p.densityRawAtLevel Q / 4 - h / 2 - |r| / 2)| ≤ 500 * γ ∧
      |(p'.diagonalRaw / 4 - h' / 4 - |r'| / 2) -
        (p.diagonalRawAtLevel Q / 4 - h / 4 - |r| / 2)| ≤ 500 * γ ∧
      |(p'.continuousRaw / 4 - h' / 4 - |r'| / 2) -
        (p.continuousRawAtLevel Q / 4 - h / 4 - |r| / 2)| ≤ 500 * γ := by
  obtain ⟨p', ha', hb', hj', ht', hadm, hQ, da, db, dj, dt, ds, dg, dq, du, dv, dm, dx, dk, _⟩ :=
    rawGeometricRecentering hp ha hb ht ht₀
  have D : RawSpectralDistance p p' (12 * γ) :=
    ⟨da, db, dj, dt, ds.trans (by linarith only [hp.gamma_nonneg]),
      dg.trans (by linarith only [hp.gamma_nonneg]), dq, du, dv, dm,
      dx.trans (by linarith only [hp.gamma_nonneg]), dk⟩
  have ⟨hd,hg,hc⟩ := rawSpectralLipschitz D
  have ⟨h₁,h₂,h₃⟩ := rawLevelPerturbation hp.level_eq
  have hγ := hp.gamma_nonneg
  have hr' := (abs_abs_sub_abs_le_abs_sub r' r).trans hr
  refine ⟨p',ha',hb',hj',ht',hadm,hQ,abs_le.mpr ⟨?_,?_⟩,
    abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [(abs_le.mp hd).1, (abs_le.mp h₁).2, (abs_le.mp hh).2, (abs_le.mp hr').2, hγ]
  · linarith only [(abs_le.mp hd).2, (abs_le.mp h₁).1, (abs_le.mp hh).1, (abs_le.mp hr').1, hγ]
  · linarith only [(abs_le.mp hg).1, (abs_le.mp h₂).2, (abs_le.mp hh).2, (abs_le.mp hr').2, hγ]
  · linarith only [(abs_le.mp hg).2, (abs_le.mp h₂).1, (abs_le.mp hh).1, (abs_le.mp hr').1, hγ]
  · linarith only [(abs_le.mp hc).1, (abs_le.mp h₃).2, (abs_le.mp hh).2, (abs_le.mp hr').2, hγ]
  · linarith only [(abs_le.mp hc).2, (abs_le.mp h₃).1, (abs_le.mp hh).1, (abs_le.mp hr').1, hγ]

end
end FareyGoldbach.TwistedMomentSixElevenths

namespace FareyGoldbach.TwistedMomentSixElevenths
namespace Analysis

noncomputable section
def CompactWindow (w : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ Function.Even w

def EntireWindow (W : ℂ → ℂ) : Prop :=
  Differentiable ℂ W ∧ (∀ u : ℝ, (W (u : ℂ)).im = 0) ∧ Function.Even W

def StripBound (W : ℂ → ℂ) (B C_D : ℝ) (D : ℕ) : Prop :=
  ∀ u v : ℝ, ‖W ((u : ℂ) + (v : ℂ) * Complex.I)‖ ≤
    C_D * (1 + |v|)^D * Real.exp (B * |v|) / (1 + |u|)^D

def OddPrimeAtTop : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {q : ℕ | Nat.Prime q ∧ 2 < q}

def ell (q : ℕ) : ℝ := Real.log (q : ℝ)

def EntireWindowFamily (W : ℕ → ℂ → ℂ) (τ B : ℕ → ℝ) (D : ℕ) : Prop :=
  (∀ q, 0 < τ q ∧ τ q ≤ 1 ∧ 0 ≤ B q ∧ EntireWindow (W q)) ∧
  (∃ C_D : ℝ, 0 < C_D ∧ ∀ q, StripBound (W q) (B q) C_D D) ∧
  Tendsto (fun q => (τ q)⁻¹ / ell q) OddPrimeAtTop (𝓝 0) ∧
  Tendsto (fun q => (B q / τ q) / ell q) OddPrimeAtTop (𝓝 0)

def sinc (z : ℂ) : ℂ := if z = 0 then 1 else Complex.sin z / z

def envelope (K : ℕ) (z : ℂ) : ℂ :=
  sinc (z - (Real.pi : ℂ) / 4)^(2 * K) + sinc (z + (Real.pi : ℂ) / 4)^(2 * K)

def LowPassCutoff (ϑ : ℝ → ℝ) : Prop :=
  CompactWindow ϑ ∧ Function.support ϑ ⊆ Set.Icc (-2 : ℝ) 2 ∧
    ∀ u ∈ Set.Icc (-1 : ℝ) 1, ϑ u = 1

def IsLowPass (ϑ w : ℝ → ℝ) (L : ℝ) (W : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, W z = (1 / (2 * (Real.pi : ℂ))) *
    (∫ ξ : ℝ, (∫ u : ℝ, (w u : ℂ) * Complex.exp (-(u : ℂ) * (ξ : ℂ) * Complex.I)) *
      (ϑ (ξ / L) : ℂ) * Complex.exp (z * (ξ : ℂ) * Complex.I))

structure WindowTransferSpec (ϑ : ℝ → ℝ) (D : ℕ) : Prop where
  cutoff : LowPassCutoff ϑ
  positiveEnvelope : ∀ K : ℕ, 0 < K →
    EntireWindow (envelope K) ∧ (∀ u : ℝ, 0 < (envelope K (u : ℂ)).re) ∧
    (∃ C_D : ℝ, 0 < C_D ∧ StripBound (envelope K) (2 * (K : ℝ)) C_D (2 * K))
  envelopeComparable : ∀ K : ℕ, 0 < K → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ u : ℝ, c / (1 + |u|)^(2*K) ≤ (envelope K (u : ℂ)).re ∧
      (envelope K (u : ℂ)).re ≤ C / (1 + |u|)^(2*K)
  lowPass : ∀ (w : ℝ → ℝ), CompactWindow w → ∀ K : ℕ, 0 < K →
    ∃ W_L : ℝ → ℂ → ℂ,
      (∀ L : ℝ, 1 ≤ L → IsLowPass ϑ w L (W_L L) ∧ EntireWindow (W_L L)) ∧
      (∃ C_D : ℝ, 0 < C_D ∧ ∀ L : ℝ, 1 ≤ L → StripBound (W_L L) (2 * L) C_D D) ∧
      (∀ J : ℕ, ∃ C_J : ℝ, 0 < C_J ∧ ∀ L u : ℝ, 1 ≤ L →
        ‖(w u : ℂ) - W_L L (u : ℂ)‖ ≤ C_J / L^J * (envelope K (u : ℂ)).re)

def H (η : ℝ) : ℝ := 1 / 2 - η

def Orientation (ε : ℝ) : Prop := ε = 1 ∨ ε = -1

def ratioSign (r : ℝ) : ℝ := if 0 < r then 1 else if r < 0 then -1 else 0

def displacedHeight (η ε r u : ℝ) : ℂ :=
  (u : ℂ) + ((H η * ε * ratioSign r : ℝ) : ℂ) * Complex.I

def heightPhase (q ε r : ℝ) (t : ℂ) : ℂ :=
  Complex.exp (((Real.log q * ε * r : ℝ) : ℂ) * Complex.I * t)

theorem displacedHeight_im (η ε r u : ℝ) :
    (displacedHeight η ε r u).im = H η * ε * ratioSign r := by
  simp [displacedHeight, Complex.mul_im]

theorem displacedHeight_at_zero (η ε u : ℝ) : displacedHeight η ε 0 u = (u : ℂ) := by
  simp [displacedHeight, ratioSign]

theorem ratioSign_mul (r : ℝ) : r * ratioSign r = |r| := by
  by_cases hp : 0 < r
  · simp [ratioSign, hp, abs_of_pos hp]
  by_cases hn : r < 0
  · simp [ratioSign, hp, hn, abs_of_neg hn]
  · have hr : r = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
    subst r
    simp [ratioSign]

theorem orientedPhaseDecay (q η ε r u : ℝ) (hq : 0 < q) (hs : Orientation ε) :
    ‖heightPhase q ε r (displacedHeight η ε r u)‖ = q ^ (-H η * |r|) := by
  have square : ε * ε = 1 := by
    rcases hs with hs | hs <;> simp [hs]
  rw [heightPhase, Complex.norm_exp, Real.rpow_def_of_pos hq]
  congr 1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, zero_mul, sub_zero, zero_sub,
    Complex.mul_im, add_zero, displacedHeight_im]
  calc
    -(Real.log q * ε * r * (H η * ε * ratioSign r)) =
        Real.log q * (-H η * ((ε * ε) * (r * ratioSign r))) := by ring
    _ = Real.log q * (-H η * |r|) := by rw [square, one_mul, ratioSign_mul]

def gammaCenter (p : ℕ) : ℝ := (1 / 2 + (p : ℝ)) / 2

def gammaDirect (p : ℕ) (ε : ℝ) (z t s : ℂ) : ℂ :=
  (gammaCenter p : ℂ) + (z + (ε : ℂ) * Complex.I * t + s) / 2

def gammaReflected (p : ℕ) (ε : ℝ) (z t s : ℂ) : ℂ :=
  (gammaCenter p : ℂ) + (-z + (ε : ℂ) * Complex.I * t + s) / 2

def gammaDenominator (p : ℕ) (ε : ℝ) (z t : ℂ) : ℂ :=
  (gammaCenter p : ℂ) + (z + (ε : ℂ) * Complex.I * t) / 2

theorem gammaStripRe (p : Fin 2) (η l ε : ℝ) (z t s : ℂ)
    (hη : 0 < η) (_hη' : η < 1 / 8) (hl : 2 / η ≤ l)
    (hε : Orientation ε) (ht : |t.im| ≤ H η) (hz : ‖z‖ ≤ 1 / l) (hs : s.re = η) :
    η / 4 ≤ (gammaDirect p.val ε z t s).re ∧
    η / 4 ≤ (gammaReflected p.val ε z t s).re ∧
    η / 4 ≤ (gammaDenominator p.val ε z t).re := by
  have hl0 : 0 < l := (div_pos (by norm_num) hη).trans_le hl
  have hprod : 2 ≤ l * η := (div_le_iff₀ hη).mp hl
  have hinv : 1 / l ≤ η / 2 := by
    apply (div_le_iff₀ hl0).mpr
    nlinarith only [hprod]
  have hzre := Complex.abs_re_le_norm z
  have hz1 : -z.re ≤ η / 2 := (neg_le_abs z.re).trans (hzre.trans (hz.trans hinv))
  have hz2 : z.re ≤ η / 2 := (le_abs_self z.re).trans (hzre.trans (hz.trans hinv))
  have ht1 : t.im ≤ H η := (le_abs_self _).trans ht
  have ht2 : -t.im ≤ H η := (neg_le_abs _).trans ht
  have hp : (0 : ℝ) ≤ p.val := by positivity
  have hsign : ε * t.im ≤ H η := by
    rcases hε with h | h
    · simpa [h] using ht1
    · simpa [h] using ht2
  unfold H at hsign
  have hdiv (w : ℂ) : (w / 2).re = w.re / 2 := by
    norm_num [Complex.div_re, Complex.normSq_ofNat]
  simp only [gammaDirect, gammaReflected, gammaDenominator, gammaCenter,
    Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one,
    add_zero, zero_sub, hdiv, hs]
  constructor
  · linarith
  constructor <;> linarith


structure Mollifier where
  cutoff : ℕ → ℝ
  profile : ℕ → ℝ → ℂ

def Mollifier.Admissible (M : Mollifier) (k : ℝ) : Prop :=
  (∀ᶠ q : ℕ in atTop, 2 ≤ M.cutoff q ∧ M.cutoff q ≤ (q : ℝ)^k) ∧
  (∀ q, ContDiff ℝ ∞ (M.profile q)) ∧
  (∀ j : ℕ, ∃ C > (0 : ℝ), ∀ q t, t ∈ Set.Icc (-1 : ℝ) 2 →
    ‖iteratedDeriv j (M.profile q) t‖ ≤ C)

def Mollifier.fixedProfile (cutoff : ℕ → ℝ) (profile : ℝ → ℂ) : Mollifier :=
  ⟨cutoff, fun _ => profile⟩

def supportAt (M : Mollifier) (q : ℕ) : Finset ℕ := Finset.Icc 1 ⌊M.cutoff q⌋₊

def coefficient (M : Mollifier) (q n : ℕ) : ℂ :=
  if n ∈ supportAt M q then
    (ArithmeticFunction.moebius n : ℂ) *
      M.profile q (Real.log (M.cutoff q / n) / Real.log (M.cutoff q))
  else 0

/-- The hard support and logarithmic profile before inserting Möbius. -/
def coefficientProfile (M : Mollifier) (q n : ℕ) : ℂ :=
  if n ∈ supportAt M q then
    M.profile q (Real.log (M.cutoff q / n) / Real.log (M.cutoff q))
  else 0

theorem coefficient_eq_moebius_mul_profile (M : Mollifier) (q n : ℕ) :
    coefficient M q n = (ArithmeticFunction.moebius n : ℂ) * coefficientProfile M q n := by
  by_cases hn : n ∈ supportAt M q <;> simp [coefficient, coefficientProfile, hn]

def typeIDivisorWeight (R d f v_d : ℕ) : ℤ :=
  if Nat.Coprime d f then denominatorTypeIShort R f * ArithmeticFunction.moebius v_d else 0

theorem Mollifier.coefficientsBounded {M : Mollifier} {k : ℝ} (hM : M.Admissible k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop,
      ∀ n ∈ supportAt M q, ‖coefficient M q n‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := hM.2.2 0
  refine ⟨C, hC, ?_⟩
  filter_upwards [hM.1.filter_mono (inf_le_left : OddPrimeAtTop ≤ atTop)] with q hq
  intro n hn
  have hn₀ : 0 < n := by
    have := (Finset.mem_Icc.mp hn).1
    omega
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn₀
  have hnX : (n : ℝ) ≤ M.cutoff q := (Nat.le_floor_iff (by linarith [hq.1])).mp
    (Finset.mem_Icc.mp hn).2
  have hlog : 0 < Real.log (M.cutoff q) := Real.log_pos (by linarith [hq.1])
  have ht : Real.log (M.cutoff q / n) / Real.log (M.cutoff q) ∈ Set.Icc (-1 : ℝ) 2 := by
    refine ⟨?_, ?_⟩
    · have hw := Real.log_nonneg ((one_le_div (by positivity)).2 hnX)
      exact (by norm_num : (-1 : ℝ) ≤ 0).trans (div_nonneg hw hlog.le)
    · have hw := Real.log_le_log (div_pos (show 0 < M.cutoff q by linarith [hq.1])
          (show 0 < (n : ℝ) by exact_mod_cast hn₀))
        (div_le_self (by linarith [hq.1]) hn₁)
      exact ((div_le_one hlog).2 hw).trans (by norm_num)
  have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    simpa [Complex.norm_intCast] using
      (show (|(ArithmeticFunction.moebius n : ℤ)| : ℝ) ≤ 1 by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n)))
  rw [coefficient, ite_eq_left hn, norm_mul]
  calc
    _ ≤ 1 * ‖M.profile q (Real.log (M.cutoff q / n) / Real.log (M.cutoff q))‖ :=
      mul_le_mul_of_nonneg_right hμ (norm_nonneg _)
    _ ≤ C := by simpa only [one_mul, iteratedDeriv_zero] using hbound q _ ht

def mollifierValue (M : Mollifier) (q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ supportAt M q, coefficient M q n * χ (n : ZMod q) / (Real.sqrt n : ℂ)

def lValue (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ := by
  by_cases hq : q = 0
  · exact 0
  · letI : NeZero q := ⟨hq⟩
    exact χ.LFunction s

def parityFamily (q : ℕ) (p : Fin 2) : Finset (DirichletCharacter ℂ q) :=
  by
  classical
  exact Finset.univ.filter fun χ => χ.IsPrimitive ∧ χ (-1 : ZMod q) = (-1 : ℂ)^p.val

def sample (M : Mollifier) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  lValue q χ (1 / 2 + (t : ℂ) * Complex.I) * mollifierValue M q χ

def moment (p : Fin 2) (M₁ M₂ : Mollifier) (q : ℕ) (t : ℝ) : ℂ :=
  ((parityFamily q p).card : ℂ)⁻¹ *
    ∑ χ ∈ parityFamily q p, sample M₁ q χ t * star (sample M₂ q χ t)

def selfMoment (p : Fin 2) (M : Mollifier) (q : ℕ) (t : ℝ) : ℝ :=
  ((parityFamily q p).card : ℝ)⁻¹ * ∑ χ ∈ parityFamily q p, ‖sample M q χ t‖ ^ 2

def shiftedMoment (p : Fin 2) (M₁ M₂ : Mollifier) (q : ℕ) (α β : ℂ) : ℂ :=
  ((parityFamily q p).card : ℂ)⁻¹ * ∑ χ ∈ parityFamily q p,
    lValue q χ (1 / 2 + α) * lValue q (star χ) (1 / 2 + β) *
      mollifierValue M₁ q χ * star (mollifierValue M₂ q χ)

private theorem mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.sq_norm]
  exact Complex.mul_conj z

theorem selfMoment_nonneg (p : Fin 2) (M : Mollifier) (q : ℕ) (t : ℝ) :
    0 ≤ selfMoment p M q t := by
  unfold selfMoment
  positivity

theorem moment_self (p : Fin 2) (M : Mollifier) (q : ℕ) (t : ℝ) :
    moment p M M q t = (selfMoment p M q t : ℂ) := by
  simp only [moment, selfMoment, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum, mul_star_eq_norm_sq]

theorem moment_mixed_bound (p : Fin 2) (M₁ M₂ : Mollifier) (q : ℕ) (t : ℝ) :
    ‖moment p M₁ M₂ q t‖ ≤ (selfMoment p M₁ q t + selfMoment p M₂ q t) / 2 := by
  let S := parityFamily q p
  let f := fun χ => sample M₁ q χ t
  let g := fun χ => sample M₂ q χ t
  have hc : 0 ≤ (S.card : ℝ)⁻¹ := by positivity
  have pair : ∀ χ, ‖f χ * star (g χ)‖ ≤ (‖f χ‖ ^ 2 + ‖g χ‖ ^ 2) / 2 := by
    intro χ
    rw [norm_mul, norm_star]
    nlinarith only [sq_nonneg (‖f χ‖ - ‖g χ‖)]
  calc
    _ = (S.card : ℝ)⁻¹ * ‖∑ χ ∈ S, f χ * star (g χ)‖ := by
      simp [moment, S, f, g]
    _ ≤ (S.card : ℝ)⁻¹ * ∑ χ ∈ S, (‖f χ‖ ^ 2 + ‖g χ‖ ^ 2) / 2 := by
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun χ _ => pair χ)) hc
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      dsimp [selfMoment, S, f, g]
      ring

def gammaRatio (q : ℕ) (p : Fin 2) (α β : ℂ) : ℂ :=
  ((q : ℂ) / Real.pi)^(-α-β) *
  (Complex.Gamma (((1 / 2 : ℝ) + p.val) / 2 - α / 2) *
    Complex.Gamma (((1 / 2 : ℝ) + p.val) / 2 - β / 2)) /
  (Complex.Gamma (((1 / 2 : ℝ) + p.val) / 2 + α / 2) *
    Complex.Gamma (((1 / 2 : ℝ) + p.val) / 2 + β / 2))

def finiteDiagonal (M₁ M₂ : Mollifier) (q : ℕ) (α β : ℂ) : ℂ :=
  ∑ n ∈ supportAt M₁ q, ∑ m ∈ supportAt M₂ q,
    let d := n.gcd m
    coefficient M₁ q n * star (coefficient M₂ q m) /
      ((d : ℂ) * ((n / d : ℕ) : ℂ)^(1 + β) * ((m / d : ℕ) : ℂ)^(1 + α))

def unmergedMainTerm (p : Fin 2) (M₁ M₂ : Mollifier) (q : ℕ) (α β : ℂ) : ℂ :=
  riemannZeta (1 + α + β) * finiteDiagonal M₁ M₂ q α β +
    gammaRatio q p α β * riemannZeta (1 - α - β) * finiteDiagonal M₁ M₂ q (-β) (-α)

/-- The combined kernel of (1.2), in unreduced integer variables. -/
def mainKernel (p : Fin 2) (q n m : ℕ) (t : ℝ) : ℂ :=
  let d := n.gcd m
  let a := n / d
  let b := m / d
  (((a : ℂ) / b)^((t : ℂ) * Complex.I)) *
    ((Real.log ((q : ℝ) / Real.pi) +
      (Complex.digamma (((1 / 2 : ℝ) + p.val) / 2 + (t : ℂ) * Complex.I / 2)).re +
      2 * Real.eulerMascheroniConstant - Real.log ((a : ℝ) * b) : ℝ) : ℂ) /
    ((d : ℂ) * a * b)

def combinedMainTerm (p : Fin 2) (M₁ M₂ : Mollifier) (q : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ supportAt M₁ q, ∑ m ∈ supportAt M₂ q,
    coefficient M₁ q n * star (coefficient M₂ q m) * mainKernel p q n m t

def PrimeBound {E : Type*} [Norm E] (f : ℕ → E) (g : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop, ‖f q‖ ≤ C * g q

def PowerSaving {E : Type*} [Norm E] (f : ℕ → E) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ PrimeBound f (fun q => (q : ℝ)^(-Δ))

def LogSaving {E : Type*} [Norm E] (f : ℕ → E) : Prop :=
  ∀ A : ℝ, 0 < A → PrimeBound f (fun q => (ell q)^(-A))

theorem ell_tendsto : Tendsto ell OddPrimeAtTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).mono_left inf_le_left

theorem eventually_prime : ∀ᶠ q in OddPrimeAtTop, Nat.Prime q ∧ 2 < q :=
  Filter.mem_of_superset ((inf_le_right :
    OddPrimeAtTop ≤ Filter.principal {q : ℕ | Nat.Prime q ∧ 2 < q})
    (Filter.mem_principal_self _)) (fun _ h => h)

theorem eventually_ell_one : ∀ᶠ q in OddPrimeAtTop, 1 ≤ ell q :=
  ell_tendsto.eventually (eventually_ge_atTop 1)

theorem power_le_log (Δ A : ℝ) (hΔ : 0 < Δ) :
    ∀ᶠ q : ℕ in OddPrimeAtTop, (q : ℝ)^(-Δ) ≤ (ell q)^(-A) := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop hΔ (-A)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [ell_tendsto.eventually h, eventually_prime,eventually_ell_one] with q hq hp hl
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hp.1.pos
  have hn : 0 ≤ (ell q)^(-A) := Real.rpow_nonneg (zero_le_one.trans hl) _
  change ‖Real.exp (-Δ * ell q)‖ ≤ 1 * ‖(ell q)^(-A)‖ at hq
  rw [Real.rpow_def_of_pos hqpos]
  change Real.exp (ell q * (-Δ)) ≤ (ell q)^(-A)
  rw [mul_comm (ell q) (-Δ)]
  simpa only [one_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg hn] using hq

theorem powerSaving_logSaving {E : Type*} [Norm E] {f : ℕ → E}
    (hf : PowerSaving f) : LogSaving f := by
  rcases hf with ⟨Δ, hΔ, C, hC, h⟩
  intro A _
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, power_le_log Δ A hΔ] with q h₁ h₂
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ hC.le)

theorem powerSaving_tendsto {f : ℕ → ℂ} (hf : PowerSaving f) :
    Tendsto f OddPrimeAtTop (𝓝 0) := by
  rcases hf with ⟨Δ, hΔ, C, hC, h⟩
  have hq := (tendsto_natCast_atTop_atTop :
      Tendsto (fun q : ℕ => (q : ℝ)) atTop atTop).mono_left
      (inf_le_left : OddPrimeAtTop ≤ atTop)
  have hn := (tendsto_const_nhds (x := C)).mul ((tendsto_rpow_neg_atTop hΔ).comp hq)
  rw [mul_zero] at hn
  exact squeeze_zero_norm' h hn

def RowLedger {n : ℕ} (f : ℕ → ℂ) (rows : Fin n → ℝ) (loss : ℝ) : Prop :=
  ∃ terms : ℕ → Fin n → ℂ,
    (∀ᶠ q in OddPrimeAtTop, f q = ∑ i, terms q i) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop,
      ∀ i, ‖terms q i‖ ≤ C * (q : ℝ)^(rows i + loss)

theorem rowLedgerPowerSaving {n : ℕ} {f : ℕ → ℂ} {rows : Fin n → ℝ}
    {loss Δ : ℝ} (hΔ : 0 < Δ) (hrows : ∀ i, rows i + loss ≤ -Δ)
    (hf : RowLedger f rows loss) : PowerSaving f := by
  rcases hf with ⟨terms, heq, C, hC, hbound⟩
  refine ⟨Δ, hΔ, (n + 1 : ℝ) * C, by positivity, ?_⟩
  filter_upwards [heq, hbound, eventually_prime] with q heq hbound hp
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hp.1.one_lt.le
  rw [heq]
  calc
    ‖∑ i, terms q i‖ ≤ ∑ i, ‖terms q i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, C * (q : ℝ)^(-Δ) :=
      Finset.sum_le_sum fun i _ => (hbound i).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq (hrows i)) hC.le)
    _ ≤ (n + 1 : ℝ) * C * (q : ℝ)^(-Δ) := by
      simp
      nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ q) (-Δ)]

def scaledWeight (W : ℝ → ℂ) (τ t : ℝ) : ℂ :=
  (τ⁻¹ : ℝ) * W (t / τ)

def entireWeight (W : ℕ → ℂ → ℂ) (τ : ℕ → ℝ) (q : ℕ) (t : ℝ) : ℂ :=
  scaledWeight (fun u => W q (u : ℂ)) (τ q) t

def heightError (p : Fin 2) (M₁ M₂ : Mollifier) (W : ℕ → ℝ → ℂ)
    (τ : ℕ → ℝ) (q : ℕ) : ℂ :=
  ∫ t : ℝ, scaledWeight (W q) (τ q) t *
    (moment p M₁ M₂ q t - combinedMainTerm p M₁ M₂ q t)

def scaledEnvelope (K : ℕ) (τ t : ℝ) : ℝ := τ⁻¹ * (envelope K (t / τ : ℝ)).re

theorem scaledEnvelope_nonneg {ϑ : ℝ → ℝ} {D K : ℕ} (spec : WindowTransferSpec ϑ D)
    (hK : 0 < K) {τ : ℝ} (hτ : 0 < τ) (t : ℝ) : 0 ≤ scaledEnvelope K τ t :=
  mul_nonneg (inv_nonneg.mpr hτ.le) ((spec.positiveEnvelope K hK).2.1 _).le

theorem scaledEnvelope_eq {ϑ : ℝ → ℝ} {D K : ℕ} (spec : WindowTransferSpec ϑ D)
    (hK : 0 < K) (τ t : ℝ) :
    scaledWeight (fun u : ℝ => envelope K u) τ t = (scaledEnvelope K τ t : ℂ) := by
  have h := (spec.positiveEnvelope K hK).1.2.1 (t / τ)
  have hr : envelope K (t / τ : ℝ) = ((envelope K (t / τ : ℝ)).re : ℂ) :=
    Complex.ext (by simp) (by simpa using h)
  simp only [scaledWeight, scaledEnvelope, Complex.ofReal_mul]
  exact congrArg (fun z : ℂ => ((τ⁻¹ : ℝ) : ℂ) * z) hr


def logScale (q : ℕ) : ℝ := max 1 (ell q)

def compactWidth (b : ℝ) (q : ℕ) : ℝ := (logScale q)^(-b)

def lowPassLength (b : ℝ) (q : ℕ) : ℝ := (logScale q)^((1-b)/2)

theorem fixedWidth (q : ℕ) : compactWidth 0 q = 1 := by
  simp [compactWidth]

theorem compactWidth_eventually (b : ℝ) :
    ∀ᶠ q in OddPrimeAtTop, compactWidth b q = (ell q)^(-b) := by
  filter_upwards [eventually_ell_one] with q hq
  simp [compactWidth, logScale, max_eq_right hq]

theorem compactWidth_pos (b : ℝ) (q : ℕ) : 0 < compactWidth b q :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _

theorem compactWidth_le_one {b : ℝ} (hb : 0 ≤ b) (q : ℕ) : compactWidth b q ≤ 1 := by
  unfold compactWidth logScale
  simpa using Real.rpow_le_rpow_of_exponent_le (le_max_left 1 (ell q)) (neg_nonpos.mpr hb)

theorem lowPassLength_ge_one {b : ℝ} (hb : b ≤ 1) (q : ℕ) :
    1 ≤ lowPassLength b q := by
  exact Real.one_le_rpow (le_max_left _ _) (by linarith)

private theorem ell_rpow_tendsto_zero {v : ℝ} (hv : v < 0) :
    Tendsto (fun q => (ell q)^v) OddPrimeAtTop (𝓝 0) := by
  simpa only [neg_neg, Function.comp_def] using (tendsto_rpow_neg_atTop (neg_pos.mpr hv)).comp ell_tendsto

private theorem compactWidth_inverse_ratio {b : ℝ} (hb : b < 1) :
    Tendsto (fun q => (compactWidth b q)⁻¹ / ell q) OddPrimeAtTop (𝓝 0) := by
  apply (ell_rpow_tendsto_zero (show b - 1 < 0 by linarith)).congr'
  filter_upwards [eventually_ell_one] with q hq
  have hp : 0 < ell q := zero_lt_one.trans_le hq
  simp only [compactWidth, logScale, max_eq_right hq]
  rw [Real.rpow_neg hp.le, inv_inv]
  calc
    (ell q)^(b - 1) = (ell q)^b / (ell q)^(1 : ℝ) := Real.rpow_sub hp _ _
    _ = (ell q)^b / ell q := by rw [Real.rpow_one]

private theorem lowPass_type_ratio {b : ℝ} (hb : b < 1) :
    Tendsto (fun q => (2 * lowPassLength b q / compactWidth b q) / ell q)
      OddPrimeAtTop (𝓝 0) := by
  have hf := (tendsto_const_nhds (x := (2 : ℝ))).mul
    (ell_rpow_tendsto_zero (show (b-1)/2 < 0 by linarith))
  rw [mul_zero] at hf
  apply hf.congr'
  filter_upwards [eventually_ell_one] with q hq
  have hp : 0 < ell q := zero_lt_one.trans_le hq
  simp only [lowPassLength, compactWidth, logScale, max_eq_right hq]
  calc
    2 * (ell q)^((b - 1) / 2) =
        2 * ((ell q)^(((1 - b) / 2) - (-b)) / (ell q)^(1 : ℝ)) := by
      rw [← Real.rpow_sub hp]
      congr 2
      ring
    _ = (2 * (ell q)^((1 - b) / 2) / (ell q)^(-b)) / ell q := by
      rw [Real.rpow_one, Real.rpow_sub hp]
      ring

theorem lowPassFamily {D : ℕ} {b : ℝ} {WL : ℝ → ℂ → ℂ}
    (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hEntire : ∀ L : ℝ, 1 ≤ L → EntireWindow (WL L))
    (hStrip : ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → StripBound (WL L) (2*L) C D) :
    EntireWindowFamily (fun q => WL (lowPassLength b q)) (compactWidth b)
      (fun q => 2*lowPassLength b q) D := by
  refine ⟨?_, ?_, compactWidth_inverse_ratio hb₁, lowPass_type_ratio hb₁⟩
  · intro q
    have hL := lowPassLength_ge_one hb₁.le q
    exact ⟨compactWidth_pos b q, compactWidth_le_one hb₀ q, by linarith, hEntire _ hL⟩
  · rcases hStrip with ⟨C,hC,h⟩
    exact ⟨C,hC,fun q => h _ (lowPassLength_ge_one hb₁.le q)⟩

theorem positiveEnvelopeFamily {ϑ : ℝ → ℝ} {D K : ℕ} {b : ℝ}
    (ht : WindowTransferSpec ϑ D) (hK : 0 < K) (hb₀ : 0 ≤ b) (hb₁ : b < 1) :
    EntireWindowFamily (fun _ => envelope K) (compactWidth b) (fun _ => 2*(K : ℝ)) (2*K) := by
  have hk := ht.positiveEnvelope K hK
  refine ⟨?_, ?_, compactWidth_inverse_ratio hb₁, ?_⟩
  · exact fun q => ⟨compactWidth_pos b q, compactWidth_le_one hb₀ q, by positivity, hk.1⟩
  · rcases hk.2.2 with ⟨C,hC,h⟩
    exact ⟨C,hC,fun _ => h⟩
  · have hf := (tendsto_const_nhds (x := (2*(K : ℝ)))).mul
      (compactWidth_inverse_ratio hb₁)
    simpa only [mul_zero, div_eq_mul_inv, mul_assoc] using hf

def envelopeIntegral (p : Fin 2) (M₁ M₂ : Mollifier) (K : ℕ) (τ : ℕ → ℝ)
    (q : ℕ) : ℝ :=
  ∫ t : ℝ, scaledEnvelope K (τ q) t * ‖moment p M₁ M₂ q t‖

def envelopeMainIntegral (p : Fin 2) (M₁ M₂ : Mollifier) (K : ℕ) (τ : ℕ → ℝ)
    (q : ℕ) : ℝ :=
  ∫ t : ℝ, scaledEnvelope K (τ q) t * ‖combinedMainTerm p M₁ M₂ q t‖

structure MainTermKernelSpec (p : Fin 2) (M₁ M₂ : Mollifier) (K : ℕ)
    (τ : ℕ → ℝ) : Prop where
  pointwiseKernel : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop,
    ∀ n ∈ supportAt M₁ q, ∀ m ∈ supportAt M₂ q, ∀ t : ℝ,
      ‖mainKernel p q n m t‖ ≤
        C * ((n.gcd m : ℕ) : ℝ) / ((n : ℝ) * m) * (ell q + Real.log (2+|t|))
  integrableAbsolute : ∀ᶠ q in OddPrimeAtTop,
    Integrable (fun t => scaledEnvelope K (τ q) t * ‖combinedMainTerm p M₁ M₂ q t‖)
  integrableComplex : ∀ᶠ q in OddPrimeAtTop,
    Integrable (fun t => (scaledEnvelope K (τ q) t : ℂ) * combinedMainTerm p M₁ M₂ q t)
  coeffBounds : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop,
    (∀ n ∈ supportAt M₁ q, ‖coefficient M₁ q n‖ ≤ C) ∧
    (∀ m ∈ supportAt M₂ q, ‖coefficient M₂ q m‖ ≤ C)
  gcdHarmonics : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop,
    (∑ n ∈ supportAt M₁ q, ∑ m ∈ supportAt M₂ q,
      ((n.gcd m : ℕ) : ℝ) / ((n : ℝ) * m)) ≤ C * (ell q)^3

private theorem envelopeLogMass {ϑ : ℝ → ℝ} {D K : ℕ}
    (ht : WindowTransferSpec ϑ D) (hK : 2 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (τ l : ℝ), 0 < τ → τ ≤ 1 → 1 ≤ l →
      ∃ g : ℝ → ℝ, Integrable g ∧
        (∀ t, scaledEnvelope K τ t * (l + Real.log (2 + |t|)) ≤ g t) ∧
        (∫ t, g t) ≤ C * l := by
  have hk : 0 < K := by omega
  obtain ⟨_, C, _, hC, hE⟩ := ht.envelopeComparable K hk
  let f := fun t : ℝ => (1 + |t|)⁻¹ ^ (2 : ℕ)
  have hfi : Integrable f := by
    have hh := (integrable_one_add_norm (E := ℝ) (μ := volume)
      (r := (2 : ℝ)) (by simp : (Module.finrank ℝ ℝ : ℝ) < 2))
    simpa [f, Real.norm_eq_abs, Real.rpow_neg, Real.rpow_ofNat, inv_pow] using hh
  have hfn (t : ℝ) : 0 ≤ f t := by unfold f; positivity
  have hfi₀ : 0 ≤ ∫ t, f t := integral_nonneg hfn
  refine ⟨3 * C * (1 + ∫ t, f t), by positivity, ?_⟩
  intro τ l hτ hτ₁ hl
  let g := fun t : ℝ => (3 * C * l / τ) * f (t / τ)
  have hg : Integrable g := ((integrable_comp_div_iff f hτ.ne').2 hfi).const_mul _
  refine ⟨g, hg, ?_, ?_⟩
  · intro t
    let X := 1 + |t / τ|
    have hX : 1 ≤ X := by dsimp [X]; linarith [abs_nonneg (t / τ)]
    have hX₀ : 0 < X := zero_lt_one.trans_le hX
    have ha : |t| ≤ |t / τ| := by
      rw [abs_div, abs_of_pos hτ]
      exact (le_div_iff₀ hτ).2 (mul_le_of_le_one_right (abs_nonneg _) hτ₁)
    have hlog : Real.log (2 + |t|) ≤ 2 * X := by
      have h := Real.log_le_sub_one_of_pos (show 0 < 2 + |t| by positivity)
      dsimp [X]
      linarith [abs_nonneg (t / τ)]
    have hL : 0 ≤ l + Real.log (2 + |t|) :=
      add_nonneg (by linarith) (Real.log_nonneg (by linarith [abs_nonneg t]))
    have hL' : l + Real.log (2 + |t|) ≤ 3 * l * X := by
      nlinarith only [hlog, hX, hl, mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hl)]
    have hpow : X^3 ≤ X^(2*K) := pow_le_pow_right₀ hX (by omega)
    have he : (envelope K ((t / τ : ℝ) : ℂ)).re ≤ C / X^3 :=
      (hE (t / τ)).2.trans (div_le_div_of_nonneg_left hC.le (by positivity) hpow)
    have hn : 0 ≤ (envelope K ((t / τ : ℝ) : ℂ)).re := (ht.positiveEnvelope K hk).2.1 _ |>.le
    calc
      _ = τ⁻¹ * ((envelope K ((t / τ : ℝ) : ℂ)).re * (l + Real.log (2 + |t|))) := by
        unfold scaledEnvelope
        ring
      _ ≤ τ⁻¹ * ((C / X^3) * (3 * l * X)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul he hL' hL (by positivity)) (inv_nonneg.mpr hτ.le)
      _ = g t := by
        change τ⁻¹ * (C / X^3 * (3 * l * X)) = (3*C*l/τ) * X⁻¹ ^ (2 : ℕ)
        field_simp
  · unfold g
    rw [integral_const_mul, Measure.integral_comp_div, abs_of_pos hτ, smul_eq_mul]
    have hx : (3 * C * l / τ) * (τ * ∫ t, f t) = (3 * C * l) * (∫ t, f t) := by
      field_simp
    rw [hx]
    nlinarith only [mul_nonneg hC.le (show 0 ≤ l by linarith)]

/-- Integrate the termwise kernel estimate against the envelope. The only
arithmetic input here is the gcd harmonic sum of order ell³. -/
theorem MainTermKernelSpec.integratedAbsolute {p : Fin 2} {M₁ M₂ : Mollifier} {K D : ℕ}
    {τ : ℕ → ℝ} {ϑ : ℝ → ℝ} (hm : MainTermKernelSpec p M₁ M₂ K τ)
    (ht : WindowTransferSpec ϑ D) (hK : 2 ≤ K) (hτ : ∀ q, 0 < τ q) (hτ₁ : ∀ q, τ q ≤ 1) :
    PrimeBound (envelopeMainIntegral p M₁ M₂ K τ) (fun q => (ell q)^4) := by
  obtain ⟨C, hC, hkernel⟩ := hm.pointwiseKernel
  obtain ⟨M, hM, hcoeff⟩ := hm.coeffBounds
  obtain ⟨G, hG, hgcd⟩ := hm.gcdHarmonics
  obtain ⟨Q, hQ, hmass⟩ := envelopeLogMass ht hK
  have hK₀ : 0 < K := by omega
  refine ⟨C*M^2*G*Q, by positivity, ?_⟩
  filter_upwards [hkernel, hcoeff, hgcd, hm.integrableAbsolute, eventually_ell_one]
    with q hkernel hcoef hgcd hi hl
  obtain ⟨g, hgi, hgg, hg⟩ := hmass (τ q) (ell q) (hτ q) (hτ₁ q) hl
  let S := ∑ n ∈ supportAt M₁ q, ∑ m ∈ supportAt M₂ q,
    ((n.gcd m : ℕ) : ℝ) / ((n : ℝ) * m)
  have hs : 0 ≤ S := by unfold S; positivity
  have hw := scaledEnvelope_nonneg ht hK₀ (hτ q)
  have hn (t : ℝ) : 0 ≤ ell q + Real.log (2 + |t|) :=
    add_nonneg (by linarith) (Real.log_nonneg (by linarith [abs_nonneg t]))
  have hpoint (t : ℝ) : ‖combinedMainTerm p M₁ M₂ q t‖ ≤
      C*M^2*S*(ell q + Real.log (2 + |t|)) := by
    unfold combinedMainTerm
    calc
      _ ≤ ∑ n ∈ supportAt M₁ q, ∑ m ∈ supportAt M₂ q,
          ‖coefficient M₁ q n * star (coefficient M₂ q m) * mainKernel p q n m t‖ := by
        apply (norm_sum_le _ _).trans
        exact Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ n ∈ supportAt M₁ q, ∑ m ∈ supportAt M₂ q,
          (C*M^2*(ell q + Real.log (2 + |t|))) *
            (((n.gcd m : ℕ) : ℝ) / ((n : ℝ) * m)) := by
        apply Finset.sum_le_sum
        intro n hn'
        apply Finset.sum_le_sum
        intro m hm'
        rw [norm_mul, norm_mul, norm_star]
        have he := hkernel n hn' m hm' t
        calc
          _ ≤ (M*M) * (C * ((n.gcd m : ℕ) : ℝ) / ((n : ℝ) * m) *
              (ell q + Real.log (2 + |t|))) :=
            mul_le_mul (mul_le_mul (hcoef.1 n hn') (hcoef.2 m hm') (norm_nonneg _) hM.le)
              he (norm_nonneg _) (by positivity)
          _ = _ := by ring
      _ = _ := by
        simp_rw [← Finset.mul_sum]
        unfold S
        ring
  have hb (t : ℝ) : scaledEnvelope K (τ q) t * ‖combinedMainTerm p M₁ M₂ q t‖ ≤
      (C*M^2*S) * g t := by
    calc
      _ ≤ scaledEnvelope K (τ q) t * (C*M^2*S*(ell q + Real.log (2 + |t|))) :=
        mul_le_mul_of_nonneg_left (hpoint t) (hw t)
      _ = (C*M^2*S) * (scaledEnvelope K (τ q) t * (ell q + Real.log (2 + |t|))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hgg t) (by positivity)
  have hnn : 0 ≤ envelopeMainIntegral p M₁ M₂ K τ q :=
    integral_nonneg (fun t => mul_nonneg (hw t) (norm_nonneg _))
  rw [Real.norm_of_nonneg hnn]
  calc
    _ ≤ ∫ t, (C*M^2*S) * g t := integral_mono hi (hgi.const_mul _) hb
    _ = (C*M^2*S) * ∫ t, g t := integral_const_mul _ _
    _ ≤ (C*M^2*(G*(ell q)^3)) * (Q*ell q) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hgcd (by positivity)) hg
        (integral_nonneg (fun t => (mul_nonneg (hw t) (hn t)).trans (hgg t))) (by positivity)
    _ = _ := by ring

def EnvelopeIntegrable (p : Fin 2) (M₁ M₂ : Mollifier) (K : ℕ) (τ : ℕ → ℝ) : Prop :=
  ∀ᶠ q in OddPrimeAtTop,
    Integrable (fun t => scaledEnvelope K (τ q) t * ‖moment p M₁ M₂ q t‖)

private theorem envelopeSelfBound {ϑ : ℝ → ℝ} {D K : ℕ} {p : Fin 2} {M : Mollifier} {τ : ℕ → ℝ}
    (ht : WindowTransferSpec ϑ D) (hK : 2 ≤ K) (hτ : ∀ q, 0 < τ q)
    (hτ₁ : ∀ q, τ q ≤ 1) (hm : MainTermKernelSpec p M M K τ) (hi : EnvelopeIntegrable p M M K τ)
    (hPower : PowerSaving (heightError p M M (fun _ u => envelope K u) τ)) :
    PrimeBound (envelopeIntegral p M M K τ) (fun q => (ell q)^4) := by
  rcases powerSaving_logSaving hPower 1 one_pos with ⟨E,hE,herr⟩
  rcases hm.integratedAbsolute ht hK hτ hτ₁ with ⟨C,hC,hmain⟩
  refine ⟨E+C, by positivity, ?_⟩
  filter_upwards [herr,hmain,hi,hm.integrableComplex,hm.integrableAbsolute,eventually_ell_one]
    with q herr hmain hi hci hai hlog
  have hK₀ : 0 < K := by omega
  let weight := scaledEnvelope K (τ q)
  let A : ℝ → ℂ := fun t => (weight t : ℂ) * moment p M M q t
  let B : ℝ → ℂ := fun t => (weight t : ℂ) * combinedMainTerm p M M q t
  have nonnegW := scaledEnvelope_nonneg ht hK₀ (hτ q)
  have hn (t : ℝ) : 0 ≤ weight t * ‖moment p M M q t‖ :=
    mul_nonneg (nonnegW t) (norm_nonneg _)
  have ha (t : ℝ) : A t = (weight t * ‖moment p M M q t‖ : ℝ) := by
    dsimp [A]
    rw [moment_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (selfMoment_nonneg ..)]
    push_cast
    rfl
  have hAi : Integrable A := by
    convert Complex.ofRealCLM.integrable_comp hi using 1
    funext t
    exact ha t
  have hint : (∫ t, A t) = (envelopeIntegral p M M K τ q : ℂ) := by
    simp_rw [ha]
    exact integral_ofReal
  have hIntE : heightError p M M (fun _ u => envelope K u) τ q = (∫ t, A t) - ∫ t, B t := by
    rw [← integral_sub hAi hci]
    unfold heightError
    congr 1
    funext t
    rw [scaledEnvelope_eq ht hK₀]
    exact mul_sub _ _ _
  have hB : ‖∫ t, B t‖ ≤ envelopeMainIntegral p M M K τ q := by
    apply norm_integral_le_of_norm_le hai
    filter_upwards with t
    simp [B, weight, abs_of_nonneg (nonnegW t)]
  have he : ‖heightError p M M (fun _ u => envelope K u) τ q‖ ≤ E * (ell q)^4 := by
    refine herr.trans (mul_le_mul_of_nonneg_left ?_ hE.le)
    norm_num [Real.rpow_neg (zero_lt_one.trans_le hlog).le]
    exact by calc
      (ell q)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlog
      _ ≤ (ell q)^4 := one_le_pow₀ hlog
  calc
    _ = ‖∫ t, A t‖ := by rw [hint, Complex.norm_real]
    _ ≤ ‖heightError p M M (fun _ u => envelope K u) τ q‖ + ‖∫ t, B t‖ := by
      rw [hIntE]
      have h := norm_add_le ((∫ t, A t) - ∫ t, B t) (∫ t, B t)
      rwa [sub_add_cancel] at h
    _ ≤ (E+C) * (ell q)^4 := by
      rw [add_mul]
      exact add_le_add he (hB.trans ((le_abs_self _).trans hmain))

theorem envelopeMomentBound {ϑ : ℝ → ℝ} {D K : ℕ} {p : Fin 2} {M₁ M₂ : Mollifier}
    {τ : ℕ → ℝ} (ht : WindowTransferSpec ϑ D) (hK : 2 ≤ K) (hτ : ∀ q, 0 < τ q)
    (hτ₁ : ∀ q, τ q ≤ 1) (hm₁ : MainTermKernelSpec p M₁ M₁ K τ) (hm₂ : MainTermKernelSpec p M₂ M₂ K τ)
    (hi₁ : EnvelopeIntegrable p M₁ M₁ K τ) (hi₂ : EnvelopeIntegrable p M₂ M₂ K τ)
    (hi₁₂ : EnvelopeIntegrable p M₁ M₂ K τ)
    (he₁ : PowerSaving (heightError p M₁ M₁ (fun _ u => envelope K u) τ))
    (he₂ : PowerSaving (heightError p M₂ M₂ (fun _ u => envelope K u) τ)) :
    PrimeBound (envelopeIntegral p M₁ M₂ K τ) (fun q => (ell q)^4) := by
  rcases envelopeSelfBound ht hK hτ hτ₁ hm₁ hi₁ he₁ with ⟨C₁,hC₁,h₁⟩
  rcases envelopeSelfBound ht hK hτ hτ₁ hm₂ hi₂ he₂ with ⟨C₂,hC₂,h₂⟩
  refine ⟨(C₁+C₂)/2, by positivity, ?_⟩
  filter_upwards [h₁,h₂,hi₁,hi₂,hi₁₂] with q h₁ h₂ hi₁ hi₂ hi₁₂
  have hW := scaledEnvelope_nonneg ht (show 0 < K by omega) (hτ q)
  have hn (M₁ M₂ : Mollifier) : 0 ≤ envelopeIntegral p M₁ M₂ K τ q :=
    integral_nonneg fun t => mul_nonneg (hW t) (norm_nonneg _)
  have hpair (t : ℝ) :
      scaledEnvelope K (τ q) t * ‖moment p M₁ M₂ q t‖ ≤
        (scaledEnvelope K (τ q) t * ‖moment p M₁ M₁ q t‖ +
          scaledEnvelope K (τ q) t * ‖moment p M₂ M₂ q t‖)/2 := by
    rw [moment_self p M₁, moment_self p M₂, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (selfMoment_nonneg ..),
      abs_of_nonneg (selfMoment_nonneg ..)]
    have h := mul_le_mul_of_nonneg_left (moment_mixed_bound p M₁ M₂ q t) (hW t)
    exact h.trans (le_of_eq (by ring))
  have hInt := integral_mono hi₁₂ ((hi₁.add hi₂).div_const 2) hpair
  rw [integral_div, integral_add' hi₁ hi₂] at hInt
  change envelopeIntegral p M₁ M₂ K τ q ≤
    (envelopeIntegral p M₁ M₁ K τ q + envelopeIntegral p M₂ M₂ K τ q) / 2 at hInt
  rw [Real.norm_of_nonneg (hn _ _)]
  rw [Real.norm_of_nonneg (hn _ _)] at h₁ h₂
  linarith


/-- The integrand before vertical Mellin integration, including the Gaussian. -/
def mellinIntegrand (q : ℕ) (p : Fin 2) (z t : ℂ) (σ y v : ℝ)
    (reflected : Bool) : ℂ :=
  let s : ℂ := (σ : ℂ) + v * Complex.I
  let w := if reflected then -z else z
  let conductor := if reflected then ((q : ℂ) / Real.pi)^(-2*z) else 1
  conductor * Complex.exp (s^2) * (1 - s^2/z^2) *
    Complex.Gamma (gammaDirect p.val 1 w t s) *
    Complex.Gamma (gammaDirect p.val (-1) w t s) /
    (Complex.Gamma (gammaDenominator p.val 1 z t) *
      Complex.Gamma (gammaDenominator p.val (-1) z t)) * (y : ℂ)^(-s) / s

def mellinWeight (q : ℕ) (p : Fin 2) (z t : ℂ) (η y : ℝ) (reflected : Bool) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    ∫ v : ℝ, mellinIntegrand q p z t η y v reflected

def afeSeriesTerm (q : ℕ) (p : Fin 2) (χ : DirichletCharacter ℂ q) (z : ℂ)
    (t η : ℝ) (reflected : Bool) (m n : ℕ) : ℂ :=
  let w := if reflected then -z else z
  χ ((m + 1 : ℕ) : ZMod q) * star (χ ((n + 1 : ℕ) : ZMod q)) *
    mellinWeight q p z t η (Real.pi * (m+1) * (n+1) / q) reflected /
    (((m+1 : ℕ) : ℂ)^(1/2+w+(t : ℂ)*Complex.I) *
      ((n+1 : ℕ) : ℂ)^(1/2+w-(t : ℂ)*Complex.I))

def afeSeries (q : ℕ) (p : Fin 2) (χ : DirichletCharacter ℂ q) (z : ℂ)
    (t η : ℝ) (reflected : Bool) : ℂ :=
  ∑' m : ℕ, ∑' n : ℕ, afeSeriesTerm q p χ z t η reflected m n

/-- The discarded part of each actual AFE series, at the stated product cutoff. -/
def afeProductTailTerm (q : ℕ) (p : Fin 2) (χ : DirichletCharacter ℂ q) (z : ℂ)
    (t η : ℝ) (reflected : Bool) (cutoff : ℝ) (m n : ℕ) : ℂ :=
  if cutoff < ((m + 1 : ℕ) : ℝ) * (n + 1 : ℕ) then
    afeSeriesTerm q p χ z t η reflected m n else 0

def afeProductTail (q : ℕ) (p : Fin 2) (χ : DirichletCharacter ℂ q) (z : ℂ)
    (t η : ℝ) (reflected : Bool) (cutoff : ℝ) : ℂ :=
  ∑' m : ℕ, ∑' n : ℕ, afeProductTailTerm q p χ z t η reflected cutoff m n

def RealHeightGrowth (p : Fin 2) (M₁ M₂ : Mollifier) (growth : ℕ) : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ = 1/ell q → ∀ t : ℝ,
    ‖shiftedMoment p M₁ M₂ q (z+(t : ℂ)*Complex.I) (z-(t : ℂ)*Complex.I) -
      unmergedMainTerm p M₁ M₂ q (z+(t : ℂ)*Complex.I) (z-(t : ℂ)*Complex.I)‖ ≤
      C * (q : ℝ)^growth * (1 + |t|)^growth

def StripMellinGrowth (a : ℕ) (η : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ q in OddPrimeAtTop, ∀ (p : Fin 2) (z t : ℂ),
    ‖z‖ = 1/ell q → |t.im| ≤ H η → ∀ y : ℝ,
      ((q : ℝ) ^ (2 : ℕ))⁻¹ ≤ y → ∀ reflected : Bool,
      ‖mellinWeight q p z t η y reflected‖ ≤ C * (q : ℝ)^a * (1 + |t.re|)^a

structure ProductAFESpec : Prop where
  realIdentity : ∀ (q : ℕ) (p : Fin 2) (χ : DirichletCharacter ℂ q),
    q.Prime → 5 ≤ q → χ ∈ parityFamily q p → ∀ (z : ℂ) (t η : ℝ),
    ‖z‖ = 1 / ell q → 0 < η → η < 1/8 → (ell q)⁻¹ < min η (1/2) →
      lValue q χ (1/2+z+t*Complex.I) * lValue q (star χ) (1/2+z-t*Complex.I) =
        afeSeries q p χ z t η false + afeSeries q p χ z t η true
  stripHolomorphy : ∀ (q : ℕ) (p : Fin 2) (z : ℂ) (η y : ℝ) (reflected : Bool),
    q.Prime → 0 < η → η < 1/8 → 2/η ≤ ell q → ‖z‖ = 1/ell q → 0 < y →
      DifferentiableOn ℂ (fun t => mellinWeight q p z t η y reflected)
        {t : ℂ | |t.im| < H η + η/8}
  profileBounds : ∀ (η : ℝ) (j : ℕ), 0 < η → η < 1/8 →
    ∃ A : ℕ, ∀ σ : ℝ, η ≤ σ → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (p : Fin 2) (z t : ℂ) (y : ℝ) (reflected : Bool),
      q.Prime → 2/η ≤ ell q → ‖z‖ = 1/ell q → |t.im| ≤ H η → 0 < y →
      y^j * ‖iteratedDeriv j (fun u => mellinWeight q p z t σ u reflected) y‖ ≤
        C * (ell q)^2 * (1+|t.re|)^A * (((1+|t.re|)/y)^σ)
  mellinGaussian : ∀ (η : ℝ) (j : ℕ), 0 < η → η < 1/8 →
    ∃ A : ℕ, ∀ σ : ℝ, η ≤ σ → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (p : Fin 2) (z t : ℂ) (y v : ℝ) (reflected : Bool),
      q.Prime → 2/η ≤ ell q → ‖z‖ = 1/ell q → |t.im| ≤ H η → 0 < y →
      y^j * ‖iteratedDeriv j (fun u => mellinIntegrand q p z t σ u v reflected) y‖ ≤
        C * (ell q)^2 * (1+|t.re|)^A * (((1+|t.re|)/y)^σ) * Real.exp (-v^2/2)

  lGrowth : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ),
    q.Prime → χ.IsPrimitive → 1/4 ≤ s.re → s.re ≤ 3/4 →
      ‖lValue q χ s‖ ≤ C * q * (1+|s.im|)

  stripKernelGrowth : ∃ a : ℕ, ∀ η : ℝ, 0 < η → η < 1/8 → StripMellinGrowth a η
  realKernelGrowth : ∀ (k : ℝ) (p : Fin 2) (M₁ M₂ : Mollifier),
    0 < k → k < 6/11 → M₁.Admissible k → M₂.Admissible k →
    ∃ growth : ℕ, RealHeightGrowth p M₁ M₂ growth

def poissonCoefficient (F : ℂ → ℝ → ℂ) (t : ℂ) (g : ℤ) : ℂ :=
  ∫ x : ℝ, F t x * Complex.exp (-2 * Real.pi * Complex.I * (g : ℂ) * (x : ℂ))

def poissonZero (F : ℂ → ℝ → ℂ) (t : ℂ) : ℂ := ∫ x : ℝ, F t x

def poissonLine (F : ℂ → ℝ → ℂ) (v : ℝ) (t : ℂ) : ℂ :=
  ∑' n : ℤ, F t ((n : ℝ) + v)

/-- Exact subtraction (4.1), prior to truncation. -/
def poissonRemainder (q ε r v : ℝ) (F : ℂ → ℝ → ℂ) (t : ℂ) : ℂ :=
  heightPhase q ε r t * (poissonLine F v t - poissonZero F t)

theorem poissonRemainder_add {q ε r shift : ℝ} {F G : ℂ → ℝ → ℂ} {t : ℂ}
    (hsF : Summable fun n : ℤ => F t ((n : ℝ) + shift))
    (hsG : Summable fun n : ℤ => G t ((n : ℝ) + shift))
    (hiF : Integrable (F t)) (hiG : Integrable (G t)) :
    poissonRemainder q ε r shift (fun z x => F z x + G z x) t =
      poissonRemainder q ε r shift F t + poissonRemainder q ε r shift G t := by
  unfold poissonRemainder poissonLine poissonZero
  rw [hsF.tsum_add hsG, integral_add hiF hiG]
  ring

theorem poissonRemainder_displaced_norm (q η ε r v u : ℝ) (F : ℂ → ℝ → ℂ)
    (hq : 0 < q) (hs : Orientation ε) :
    let t := displacedHeight η ε r u
    ‖poissonRemainder q ε r v F t‖ =
      q^(-H η * |r|) * ‖poissonLine F v t - poissonZero F t‖ := by
  simp only [poissonRemainder, norm_mul, orientedPhaseDecay q η ε r u hq hs]

/-- The positive integer slots and the residue class on the oriented
congruence line. The height parameter is independent of the displacement. -/
structure PoissonLineData where
  prime : ℕ
  aInt : ℕ
  bInt : ℕ
  d : ℕ
  u : ℕ
  v : ℕ
  σ : ℤ
  displacement : ℤ
  inverseU : ℤ
  residue : ℤ

def PoissonLineData.Valid (L : PoissonLineData) (q shift : ℝ) : Prop :=
  L.prime.Prime ∧ (L.prime : ℝ) = q ∧ 0 < L.d ∧
    1 ≤ L.u ∧ 1 ≤ L.v ∧ Nat.Coprime L.u L.v ∧ Nat.Coprime L.d L.prime ∧
    L.aInt = L.d * L.u ∧ L.bInt = L.d * L.v ∧ L.d = L.aInt.gcd L.bInt ∧
    (L.σ = 1 ∨ L.σ = -1) ∧ L.displacement ≠ 0 ∧
    Int.ModEq (L.v : ℤ) ((L.u : ℤ) * L.inverseU) 1 ∧
    Int.ModEq (L.v : ℤ) L.residue ((L.prime : ℤ) * L.displacement * L.inverseU) ∧
    shift = (L.residue : ℝ) / L.v

def PoissonLineData.m (L : PoissonLineData) (x : ℝ) : ℝ := L.v * x

def PoissonLineData.n (L : PoissonLineData) (x : ℝ) : ℝ :=
  (L.σ : ℝ) * ((L.u : ℝ) * x - (L.prime : ℝ) * (L.displacement : ℝ) / L.v)

/-- The two normalized measures coincide on each fixed integer line. -/
theorem poissonIntegerLineMeasure {L : PoissonLineData} {q shift : ℝ}
    (hL : L.Valid q shift) (x y : ℝ) :
    |L.m y - L.m x| / L.v = |y - x| ∧
    |L.n y - L.n x| / L.u = |y - x| := by
  rcases hL with ⟨_, _, _, hu, hv, _, _, _, _, _, hσ, _⟩
  have hu' : 0 < (L.u : ℝ) := by exact_mod_cast (show 0 < L.u by omega)
  have hv' : 0 < (L.v : ℝ) := by exact_mod_cast (show 0 < L.v by omega)
  have hs' : |(L.σ : ℝ)| = 1 := by rcases hσ with h | h <;> norm_num [h]
  have hm : L.m y - L.m x = (L.v : ℝ) * (y - x) := by unfold PoissonLineData.m; ring
  have hn : L.n y - L.n x = (L.σ : ℝ) * ((L.u : ℝ) * (y - x)) := by
    unfold PoissonLineData.n
    ring
  constructor
  · rw [hm, abs_mul, abs_of_pos hv']
    field_simp
  · rw [hn, abs_mul, abs_mul, hs', one_mul, abs_of_pos hu']
    field_simp

def poissonMode (F : ℂ → ℝ → ℂ) (shift : ℝ) (t : ℂ) (g : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (g : ℂ) * (shift : ℂ)) * poissonCoefficient F t g

def poissonRetained (F : ℂ → ℝ → ℂ) (shift : ℝ) (t : ℂ) (G : ℕ) : ℂ :=
  ∑ g ∈ (Finset.Icc (-(G : ℤ)) (G : ℤ)).erase 0, poissonMode F shift t g

def poissonFrequencyTail (F : ℂ → ℝ → ℂ) (shift : ℝ) (t : ℂ) (G : ℕ) : ℂ :=
  ∑' g : ℤ, if G < g.natAbs then poissonMode F shift t g else 0

/-- The moment normalization in (2.12), with the external gcd weight. -/
theorem poissonMomentNormalization (q A B M N : ℝ) (d : ℕ) (h r : ℝ)
    (hq : 0 < q) (hA : 0 < A) (hB : 0 < B) (hM : 0 < M)
    (hN : 0 < N) (hd : 0 < d) (hh : B * N / (A * M) = q ^ h) :
    (((((d : ℝ) * M / B) * (A / d) * (B / d)) / Real.sqrt (A * B * M * N))) *
      q ^ (-|r| / 2) = (d : ℝ)⁻¹ * q ^ (-h / 2 - |r| / 2) :=
  FareyGoldbach.TwistedMoment1528.spectralScaleMomentNormalization q A B M N d h r
    hq hA hB hM hN (by exact_mod_cast hd) hh

structure PoissonAnalyticSpec (q η ε r shift : ℝ) (F : ℂ → ℝ → ℂ) : Prop where
  orientation : Orientation ε
  spatialProfile : ∀ t : ℂ, |t.im| ≤ H η →
    ContDiff ℝ ∞ (F t) ∧ HasCompactSupport (F t)
  sampleSummable : ∀ t : ℂ, |t.im| ≤ H η →
    Summable (fun n : ℤ => F t ((n : ℝ) + shift))
  dualSummable : ∀ t : ℂ, |t.im| ≤ H η →
    Summable (poissonMode F shift t)
  absoluteDualSummable : ∀ t : ℂ, |t.im| ≤ H η →
    Summable (fun g : ℤ => ‖poissonMode F shift t g‖)
  poissonIdentity : ∀ t : ℂ, |t.im| ≤ H η →
    poissonLine F shift t = ∑' g : ℤ, poissonMode F shift t g
  zeroIdentity : ∀ t, poissonCoefficient F t 0 = poissonZero F t
  frequencyTruncation : ∀ t : ℂ, |t.im| ≤ H η → ∀ G : ℕ,
    poissonRemainder q ε r shift F t = heightPhase q ε r t *
      (poissonRetained F shift t G + poissonFrequencyTail F shift t G)
  frequencyTailBound : ∀ (t : ℂ), |t.im| ≤ H η → ∀ (G : ℕ) (X C : ℝ), 0 < X → 0 ≤ C →
    ∀ j : ℕ, 2 ≤ j →
    (∀ g : ℤ, g ≠ 0 → ‖poissonCoefficient F t g‖ ≤
      C * X / (2 * Real.pi * |(g : ℝ)| * X)^j) →
    ‖poissonFrequencyTail F shift t G‖ ≤
      ∑' g : ℤ, if G < g.natAbs then C * X / (2 * Real.pi * |(g : ℝ)| * X)^j else 0
  holomorphic : DifferentiableOn ℂ (poissonRemainder q ε r shift F)
    {t : ℂ | |t.im| < H η + η/8}
  contour : ∀ (W : ℂ → ℂ), EntireWindow W → ∀ T : ℝ, 0 < T →
    let R := fun t => W t * poissonRemainder q ε r shift F t
    let Y := H η * ε * ratioSign r
    (∫ u in (-T)..T, R (u : ℂ)) =
      (∫ u in (-T)..T, R (displacedHeight η ε r u)) +
      Complex.I * (∫ y in 0..Y, R ((-T : ℝ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in 0..Y, R ((T : ℝ) + (y : ℂ) * Complex.I))
  integrationByParts : ∀ (X C : ℝ) (j : ℕ), 0 < X → 0 ≤ C →
    (∀ t : ℂ, |t.im| ≤ H η → ContDiff ℝ ∞ (F t)) →
    (∀ t : ℂ, |t.im| ≤ H η → ∀ x : ℝ,
      ‖iteratedDeriv j (F t) x‖ ≤ C / X^j) →
    (∀ t : ℂ, |t.im| ≤ H η →
      Function.support (F t) ⊆ Set.Icc 0 X) →
    ∀ t : ℂ, |t.im| ≤ H η → ∀ g : ℤ, g ≠ 0 →
      ‖poissonCoefficient F t g‖ ≤ C * X / (2 * Real.pi * |(g : ℝ)| * X)^j

/-- An individual first-Poisson source is attached to its actual integer line. -/
structure PoissonRemainderSpec (q η ε r shift : ℝ) (F : ℂ → ℝ → ℂ) (d : ℕ)
    (L : PoissonLineData) : Prop extends PoissonAnalyticSpec q η ε r shift F where
  integerLine : L.Valid q shift ∧ L.d = d

/-- The normalization uses the gcd of the integer line carried by the
contract, rather than a new freely chosen divisor. -/
theorem PoissonRemainderSpec.momentNormalization {q η ε r shift : ℝ}
    {F : ℂ → ℝ → ℂ} {d : ℕ} {L : PoissonLineData} (spec : PoissonRemainderSpec q η ε r shift F d L)
    {A B M N h : ℝ} (hA : 0 < A) (hB : 0 < B) (hM : 0 < M) (hN : 0 < N)
    (hh : B*N/(A*M)=q^h) :
    (((d : ℝ)*M/B)*(A/d)*(B/d) / Real.sqrt (A*B*M*N))*q^(-|r|/2) =
      (d : ℝ)⁻¹*q^(-h/2-|r|/2) := by
  obtain ⟨hValid, rfl⟩ := spec.integerLine
  obtain ⟨hprime, rfl, hd, _⟩ := hValid
  exact poissonMomentNormalization _ _ _ _ _ _ _ _
    (by exact_mod_cast hprime.pos) hA hB hM hN hd hh

structure DyadicScales where
  A : ℝ
  B : ℝ
  M : ℝ
  N : ℝ

def DyadicScales.volume (s : DyadicScales) : ℝ := s.A*s.B*s.M*s.N

/-- Coefficients and partitions of unity for the two easy off-diagonal regions. -/
structure EasyBlockData where
  aSupport : Finset ℕ
  bSupport : Finset ℕ
  mSupport : Finset ℕ
  nSupport : Finset ℕ
  aCoeff : ℕ → ℂ
  bCoeff : ℕ → ℂ
  aWindow : ℝ → ℝ
  bWindow : ℝ → ℝ
  mWeight : ℝ → ℂ
  nWeight : ℝ → ℂ
  amplitude : ℝ → ℝ → ℂ
  sign : ℤ

/-- The two hard supports and their normalized coefficients on the actual
coefficient scales. The right slot carries complex conjugation. -/
structure EasyBlockData.Localized (D : EasyBlockData) (S : DyadicScales)
    (M₁ M₂ : Mollifier) (q : ℕ) (R : ℝ) : Prop where
  positiveScales : 0 < S.A ∧ 0 < S.B ∧ 0 < S.M ∧ 0 < S.N
  leftSupport : D.aSupport = supportAt M₁ q
  rightSupport : D.bSupport = supportAt M₂ q
  leftCoefficient : ∀ a,
    D.aCoeff a = coefficient M₁ q a * D.aWindow ((a : ℝ) / S.A) *
      ((Real.sqrt S.A : ℂ) / Real.sqrt a)
  rightCoefficient : ∀ b,
    D.bCoeff b = star (coefficient M₂ q b) * D.bWindow ((b : ℝ) / S.B) *
      ((Real.sqrt S.B : ℂ) / Real.sqrt b)
  coefficientWindows : ∀ x ∉ Set.Icc R⁻¹ R, D.aWindow x = 0 ∧ D.bWindow x = 0
  momentWindows : ∀ x ∉ Set.Icc R⁻¹ R, D.mWeight x = 0 ∧ D.nWeight x = 0
  leftMoments : ∀ m, m ∈ D.mSupport ↔ 0 < m ∧ (m : ℝ)/S.M ∈ Set.Icc R⁻¹ R
  rightMoments : ∀ n, n ∈ D.nSupport ↔ 0 < n ∧ (n : ℝ)/S.N ∈ Set.Icc R⁻¹ R

def EasyBlockData.momentWeight (D : EasyBlockData) (S : DyadicScales)
    (m n : ℝ) : ℂ :=
  D.mWeight (m / S.M) * D.nWeight (n / S.N) * D.amplitude m n

def EasyBlockData.weighted (D : EasyBlockData) (S : DyadicScales)
    (a b m n : ℕ) : ℂ :=
  D.aCoeff a * D.bCoeff b * D.momentWeight S m n

/-- The signed off-diagonal, with the true equality class omitted before
the elementary Poisson summation. -/
def EasyBlockData.signedSum (D : EasyBlockData) (q : ℕ) (S : DyadicScales) : ℂ :=
  (Real.sqrt S.volume : ℂ)⁻¹ *
    ∑ a ∈ D.aSupport, ∑ b ∈ D.bSupport, ∑ m ∈ D.mSupport, ∑ n ∈ D.nSupport,
      if (a : ℤ) * m ≠ D.sign * b * n ∧
          (q : ℤ) ∣ (a : ℤ) * m - D.sign * b * n
        then D.weighted S a b m n else 0

/-- The unrestricted zero mode. At the exchanged end the sampled M-variable
becomes continuous, while at the original end the N-variable is integrated. -/
def EasyBlockData.continuumZero (D : EasyBlockData) (q : ℕ) (S : DyadicScales)
    (exchanged : Bool) : ℂ :=
  ((q : ℂ) * (Real.sqrt S.volume : ℂ))⁻¹ *
    (∑ a ∈ D.aSupport, D.aCoeff a) * (∑ b ∈ D.bSupport, D.bCoeff b) *
    (if exchanged then
        ∑ n ∈ D.nSupport, ∫ m : ℝ, D.momentWeight S m n
      else
        ∑ m ∈ D.mSupport, ∫ n : ℝ, D.momentWeight S m n)

structure EasyBlocksSpec {ι : Type} (M₁ M₂ : Mollifier)
    (S : ℕ → ι → DyadicScales) (D : ℕ → ι → EasyBlockData)
    (block : ℕ → ι → ℂ) (zero : ℕ → ι → Bool → ℂ) : Prop where
  localization : ∃ R : ℝ, 1 < R ∧ ∀ᶠ q in OddPrimeAtTop, ∀ i : ι,
    (D q i).Localized (S q i) M₁ M₂ q R
  exactLocal : ∀ᶠ q in OddPrimeAtTop, ∀ i : ι,
    ((D q i).sign = 1 ∨ (D q i).sign = -1) ∧
    ContDiff ℝ ∞ (D q i).mWeight ∧ HasCompactSupport (D q i).mWeight ∧
    ContDiff ℝ ∞ (D q i).nWeight ∧ HasCompactSupport (D q i).nWeight ∧
    block q i = (D q i).signedSum q (S q i) ∧
    ∀ exchanged, zero q i exchanged = (D q i).continuumZero q (S q i) exchanged
  small : ∀ δ ε : ℝ, 0 < δ → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop, ∀ i : ι,
      (S q i).volume ≤ (q : ℝ)^(2-2*δ) →
      ‖block q i‖ ≤ C * (q : ℝ)^(-1+ε) * Real.sqrt (S q i).volume
  unbalanced : ∀ δ η ε : ℝ, 0 < δ → 0 < η → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop, ∀ i : ι,
      let d := S q i
      (d.B*d.M ≤ (q : ℝ)^(1-6*δ+η) ∧
        d.A ≤ (q : ℝ)^(-2*δ)*d.N ∧ d.M ≤ (q : ℝ)^(-2*δ)*d.B) →
      ‖block q i-zero q i false‖ ≤ C * (q : ℝ)^ε *
        (((q : ℝ)/(d.B*d.M))^(-1/6+ε) + Real.sqrt (d.A/d.N) + Real.sqrt (d.M/d.B))
  unbalancedExchanged : ∀ δ η ε : ℝ, 0 < δ → 0 < η → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop, ∀ i : ι,
      let d := S q i
      (d.A*d.N ≤ (q : ℝ)^(1-6*δ+η) ∧
        d.B ≤ (q : ℝ)^(-2*δ)*d.M ∧ d.N ≤ (q : ℝ)^(-2*δ)*d.A) →
      ‖block q i-zero q i true‖ ≤ C * (q : ℝ)^ε *
        (((q : ℝ)/(d.A*d.N))^(-1/6+ε) + Real.sqrt (d.B/d.M) + Real.sqrt (d.N/d.A))

def logFourier (F : ℝ → ℂ) (v : ℝ) : ℂ :=
  ∫ x : ℝ, F x * Complex.exp (-(2*Real.pi*v*x : ℝ) * Complex.I)

structure NumeratorCompletionSpec {ι : Type} (S : ℕ → ι → DyadicScales)
    (fourth weil ramanujan : ℕ → ι → ℂ) (raw : ℕ → ι → ℝ → ℝ → ℝ → ℝ → ℂ)
    (c : ℕ → ι → ℝ) : Prop where
  sharpInterpolation : ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (P : ℝ), 0 < K → 0 < P →
    ∃ F : ℝ → ℂ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ n : ℕ, 0 < n → Real.log ((n : ℝ)/P) ∈ Set.Icc (-1 : ℝ) 1 →
        F (Real.log ((n : ℝ)/P)) = if n ≤ K then 1 else 0) ∧
      (∀ v : ℝ, v ≠ 0 → ‖logFourier F v‖ ≤
        C * min 1 (min (1/|v|) ((K+1 : ℝ)/v^2))) ∧
      (Integrable (logFourier F) ∧ (∫ v : ℝ, ‖logFourier F v‖) ≤ C * Real.log (2*(K+1)))
  fourthMoment : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop, ∀ i : ι,
    let d := S q i
    ‖fourth q i‖ ≤ C * (q : ℝ)^(-3/4+ε+c q i/4) *
      (d.A^(1/4 : ℝ)*d.B + d.B^(5/4 : ℝ)) * (d.N/d.M)^(1/4 : ℝ)
  weilCompletion : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop, ∀ i : ι,
    let d := S q i
    ‖weil q i‖ ≤ C * (q : ℝ)^(-1+ε-c q i) * Real.sqrt d.A * d.B^2 * Real.sqrt (d.N/d.M)
  ramanujanCompletion : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop, ∀ i : ι,
    let d := S q i
    ‖ramanujan q i‖ ≤ C * (q : ℝ)^(-1+ε) * Real.sqrt (d.A*d.B) * Real.sqrt (d.N/d.M)
  /-- The moving dyadic scales are quantified after the eventual prime.
  The threshold and constant are uniform over retained blocks. -/
  rawFourthMoment : ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop,
      ∀ (i : ι) (u j s t : ℝ), 1 ≤ u → 1 ≤ j → 1 ≤ s → 1 ≤ t →
        ‖raw q i u j s t‖ ^ 4 ≤ C * (q : ℝ)^ε *
          (u*j*s)^2 * (u*j*s+j^2*s^2) * (u*t^4+u^2*t^2)
  moebiusGrouping : ∀ Y n : ℕ, n ≤ Y*Y →
    ArithmeticFunction.moebius n =
      2 * FareyGoldbach.N2QCoverageResidual.Exponents.moebiusBelow Y n -
        ((FareyGoldbach.N2QCoverageResidual.Exponents.moebiusBelow Y *
          FareyGoldbach.N2QCoverageResidual.Exponents.moebiusBelow Y) *
          (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n
  /-- The collision estimate uses the U, J, S, T of the fourth moment. -/
  collisionRatio : ∀ (k χ loss C₀ : ℝ), 0 < C₀ →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop, ∀ i : ι,
      let g := S q i
      ∀ (d : ℕ) (u j s t : ℝ), 0 < d → 1 ≤ u → 1 ≤ j → 1 ≤ s → s ≤ t →
      0 < g.A → 0 < g.B → 0 < g.M → 0 < g.N →
      g.A ≤ (q : ℝ)^k → g.B ≤ (q : ℝ)^k →
      g.N / g.M ≤ C₀ * (q : ℝ)^(4*k-2+loss) →
      g.B / d ≤ C₀*u → s ≤ C₀ * Real.sqrt (g.A/d) →
      j ≤ C₀ * (q : ℝ)^χ * (g.B^2*g.N/((d : ℝ)^2*q*g.M)) →
      j*s/u ≤ C * (d : ℝ)^(-3/2 : ℝ) * (q : ℝ)^(11*k/2-3+χ+loss)

theorem orientationMeasure (a b dm dn σ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : Orientation σ) (he : a*dm = σ*b*dn) :
    |dm|/b = |dn|/a := by
  have habs : |σ| = 1 := by rcases hs with h | h <;> simp [h]
  have h := congrArg (fun x : ℝ => |x|) he
  simp only [abs_mul, abs_of_pos ha, abs_of_pos hb, habs, one_mul] at h
  exact (div_eq_div_iff hb.ne' ha.ne').mpr (by nlinarith only [h])

theorem powerSaving_add {f g : ℕ → ℂ} (hf : PowerSaving f) (hg : PowerSaving g) :
    PowerSaving (fun q => f q + g q) := by
  rcases hf with ⟨d,hd,C,hC,hf⟩
  rcases hg with ⟨e,he,D,hD,hg⟩
  refine ⟨min d e, lt_min hd he, C+D, by positivity, ?_⟩
  filter_upwards [hf,hg,eventually_prime] with q hf hg hp
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hp.1.one_lt.le
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (hf.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq (by linarith [min_le_left d e])) hC.le))
    (hg.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq (by linarith [min_le_right d e])) hD.le)))

theorem powerSaving_congr {f g : ℕ → ℂ} (hEq : f =ᶠ[OddPrimeAtTop] g)
    (h : PowerSaving g) : PowerSaving f := by
  rcases h with ⟨Δ,hΔ,C,hC,h⟩
  refine ⟨Δ,hΔ,C,hC,?_⟩
  filter_upwards [hEq,h] with q hEq h
  simpa only [hEq] using h

private theorem fixedExponentSaving (f : ℕ → ℂ) (e : ℝ) (he : e < 0)
    (hf : ∀ ε : ℝ, 0 < ε → PrimeBound f (fun q => (q : ℝ)^(e+ε))) : PowerSaving f := by
  have hp : 0 < -e/2 := by linarith
  refine ⟨-e/2,hp,?_⟩
  convert hf (-e/2) hp using 3
  ring


theorem oddPrimeAtTop_neBot : NeBot OddPrimeAtTop := by
  rw [OddPrimeAtTop, inf_principal_neBot_iff]
  intro U hU
  obtain ⟨N, hN⟩ := eventually_atTop.1 hU
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (max 3 N)
  exact ⟨q, hN q ((le_max_right _ _).trans hq), hp, by omega⟩


theorem eventually_five_le : ∀ᶠ q in OddPrimeAtTop, 5 ≤ q :=
  (eventually_ge_atTop (5 : ℕ)).filter_mono (inf_le_left : OddPrimeAtTop ≤ atTop)

theorem eventually_inv_log_lt (η : ℝ) (hη : 0 < η) :
    ∀ᶠ q in OddPrimeAtTop, (ell q)⁻¹ < min η (1/2) := by
  have hmin : 0 < min η (1/2) := lt_min hη (by norm_num)
  filter_upwards [ell_tendsto.eventually (eventually_gt_atTop ((min η (1/2))⁻¹))]
    with q hq
  have he : 0 < ell q := (inv_pos.mpr hmin).trans hq
  have ht := (div_lt_iff₀ he).mpr (by
    have h := mul_lt_mul_of_pos_left hq hmin
    rw [mul_inv_cancel₀ hmin.ne'] at h
    simpa [mul_comm] using h)
  simpa [one_div] using ht

/-- The two weighted integrals are separately integrable throughout the shift disk. -/
def HeightIntegrable (weight : ℕ → ℝ → ℂ) (I K : ℕ → ℂ → ℝ → ℂ)
    (radius : ℕ → ℝ) : Prop :=
  ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ < radius q →
    Integrable (fun t : ℝ => weight q t * I q z t) ∧
    Integrable (fun t : ℝ => weight q t * K q z t)

def reciprocalOscillatoryIntegral (A : ℝ → ℂ) (θ ξ : ℝ) : ℂ :=
  ∫ x : ℝ, A x * Complex.exp ((2 * Real.pi * (θ / x - ξ * x) : ℝ) * Complex.I)

def oscillatorySample (u : ℕ) (L θ : ℝ) (A : ℝ → ℂ) (a : ZMod u) (n : ℤ) : ℂ :=
  A ((n : ℝ)/L) *
    Complex.exp ((2*Real.pi*(θ/((n : ℝ)/L) - (n : ℝ)*(a.val : ℝ)/u) : ℝ)*Complex.I)

def residueAlias (u : ℕ) (I : ℤ → ℂ) (a : ZMod u) (n : ℤ) : ℂ :=
  if (n : ZMod u) = a then I n else 0

def oscillatoryCompletionCoeff (u : ℕ) (L θ : ℝ) (A : ℝ → ℂ) (a : ZMod u) : ℂ :=
  (∑' n : ℤ, oscillatorySample u L θ A a n) / (u : ℂ)

/-- The continuous estimates and Poisson identities for the sharp interpolation. -/
structure OscillatoryCompletionSpec : Prop where
  interpolation : ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ →
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℕ) (L P : ℝ) (m₁ m₂ : ℤ) (F : ℝ → ℂ),
      1 ≤ u → 0 < L → 0 < P → m₁ ≤ m₂ →
      ContDiff ℝ ∞ F → Function.support F ⊆ Set.Icc c₁ c₂ →
      (∀ x : ℝ, ‖F x‖ ≤ P ∧ ‖deriv F x‖ ≤ P ∧ ‖iteratedDeriv 2 F x‖ ≤ P) →
      ∃ A : ℝ → ℂ, ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
        Function.support A ⊆ Set.Icc c₁ c₂ ∧
        (∀ n : ℤ, A ((n : ℝ)/L) = if m₁ ≤ n ∧ n ≤ m₂ then F ((n : ℝ)/L) else 0) ∧
        (∀ x, ‖A x‖ ≤ C*P) ∧ (∫ x, ‖deriv A x‖) ≤ C*P ∧
        (∫ x, ‖iteratedDeriv 2 A x‖) ≤ C*P*(1+L)
  nearFar : ∀ (c₁ c₂ : ℝ), 0 < c₁ → c₁ < c₂ → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (A : ℝ → ℂ) (θ ξ L P : ℝ), 0 < L → 0 < P →
      ContDiff ℝ ∞ A → Function.support A ⊆ Set.Icc c₁ c₂ →
      (∀ x, ‖A x‖ ≤ P) → (∫ x, ‖deriv A x‖) ≤ P →
      (∫ x, ‖iteratedDeriv 2 A x‖) ≤ P * (1+L) →
      (|ξ| ≤ C*(1+|θ|) →
        ‖reciprocalOscillatoryIntegral A θ ξ‖ ≤ C*P / Real.sqrt (1+|θ|)) ∧
      (C*(1+|θ|) < |ξ| →
        ‖reciprocalOscillatoryIntegral A θ ξ‖ ≤ C*P*min (1/|ξ|) ((1+L)/ξ^2))
  aliasIdentity : ∀ (u : ℕ) (L θ : ℝ) (A : ℝ → ℂ) (a : ZMod u),
    1 ≤ u → 0 < L → ContDiff ℝ ∞ A → HasCompactSupport A →
    (∃ c > (0 : ℝ), Function.support A ⊆ Set.Ici c) →
    let I := fun n : ℤ => reciprocalOscillatoryIntegral A θ (n*(L/u))
    Summable (oscillatorySample u L θ A a) ∧
    Summable (residueAlias u I a) ∧ Summable (fun n => ‖I n‖) ∧
    oscillatoryCompletionCoeff u L θ A a = ((L/u : ℝ) : ℂ) * ∑' n : ℤ, residueAlias u I a n

/-- Every nonzero integer alias is used at most once after taking the sum of
absolute values over the nonzero residue classes. -/
theorem nonzeroResidues_le_signedAliases {u : ℕ} [NeZero u] {H : ℝ}
    (hH : 0 ≤ H) (I : ℤ → ℂ) (hI : Summable (fun n => ‖I n‖)) :
    (∑ a ∈ (Finset.univ : Finset (ZMod u)).erase 0,
      ‖(H : ℂ) * ∑' n : ℤ, residueAlias u I a n‖) ≤
        H * ∑' i : ℕ, (‖I ((i : ℤ)+1)‖ + ‖I (-((i : ℤ)+1))‖) := by
  classical
  let s := (Finset.univ : Finset (ZMod u)).erase 0
  let g := fun (a : ZMod u) (n : ℤ) => if (n : ZMod u) = a then ‖I n‖ else 0
  let f := fun n : ℤ => if n = 0 then 0 else ‖I n‖
  have hg₀ (a : ZMod u) (n : ℤ) : 0 ≤ g a n := by dsimp only [g]; split_ifs <;> positivity
  have hfg (a : ZMod u) : Summable (g a) :=
    Summable.of_nonneg_of_le (hg₀ a) (fun n => by
      dsimp [g]; split_ifs <;> simp [norm_nonneg]) hI
  have hf : Summable f := Summable.of_nonneg_of_le (fun n => by
      dsimp [f]; split_ifs <;> positivity) (fun n => by
      dsimp [f]; split_ifs <;> simp [norm_nonneg]) hI
  have hpoint (n : ℤ) : (∑ a ∈ s, g a n) ≤ f n := by
    dsimp only [g, f]
    rw [Finset.sum_ite_eq]
    by_cases h : n = 0
    · subst n
      simp [s]
    · simp only [ite_eq_right h]
      split_ifs <;> simp [norm_nonneg]
  have hsum : Summable (fun n => ∑ a ∈ s, g a n) :=
    Summable.of_nonneg_of_le (fun n => Finset.sum_nonneg fun a _ => hg₀ a n) hpoint hf
  have hsl (a : ZMod u) (n : ℤ) : ‖residueAlias u I a n‖ = g a n := by
    dsimp only [residueAlias, g]
    split_ifs <;> simp
  have hres' (a : ZMod u) : ‖(H : ℂ) * ∑' n, residueAlias u I a n‖ ≤ H * ∑' n, g a n := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hH]
    have hs : Summable (fun n => ‖residueAlias u I a n‖) := by simp_rw [hsl]; exact hfg a
    have hle := norm_tsum_le_tsum_norm hs
    simp_rw [hsl] at hle
    exact mul_le_mul_of_nonneg_left hle hH
  have hsplit : (∑' n : ℤ, f n) =
        ∑' i : ℕ, (‖I ((i : ℤ)+1)‖ + ‖I (-((i : ℤ)+1))‖) := by
    rw [tsum_int_eq_zero_add_tsum_pnat hf]
    have hp : (∑' n : ℕ+, f (n : ℕ)) = ∑' i : ℕ, ‖I ((i : ℤ)+1)‖ := by
      rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => f (n : ℤ))]
      apply tsum_congr
      intro i
      have hi : (i : ℤ)+1 ≠ 0 := by omega
      simp only [f, Nat.cast_succ, ite_eq_right hi]
    have hn : (∑' n : ℕ+, f (-(n : ℕ))) = ∑' i : ℕ, ‖I (-((i : ℤ)+1))‖ := by
      rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => f (-(n : ℤ)))]
      apply tsum_congr
      intro i
      have hi : -((i : ℤ)+1) ≠ 0 := by omega
      simp only [f, Nat.cast_succ, ite_eq_right hi]
    rw [hp, hn, show f 0 = 0 by simp [f], zero_add]
    symm
    exact Summable.tsum_add
      (hI.comp_injective (show Function.Injective (fun i : ℕ => (i : ℤ)+1) by
        intro i j h; change (i : ℤ)+1 = (j : ℤ)+1 at h; omega))
      (hI.comp_injective (show Function.Injective (fun i : ℕ => -((i : ℤ)+1)) by
        intro i j h; change -((i : ℤ)+1) = -((j : ℤ)+1) at h; omega))
  change (∑ a ∈ s, _) ≤ _
  calc
    _ ≤ ∑ a ∈ s, H * ∑' n, g a n := Finset.sum_le_sum fun a _ => hres' a
    _ = H * (∑' n, ∑ a ∈ s, g a n) := by
      rw [← Finset.mul_sum, Summable.tsum_finsetSum (fun a _ => hfg a)]
    _ ≤ H * (∑' n, f n) := mul_le_mul_of_nonneg_left (hsum.tsum_le_tsum hpoint hf) hH
    _ = _ := by rw [hsplit]

/-- The discrete estimate (4.7), with explicit one- and two-integration
majorants on the far aliases. The zero residue does not enter this sum. -/
theorem oscillatoryNonzeroResidueMass {u : ℕ} [NeZero u] {H T C P : ℝ}
    (hH : 0 < H) (hT : 0 < T) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (I : ℤ → ℂ) (hI : Summable (fun n => ‖I n‖)) (n : ℕ)
    (hcount : (n : ℝ) ≤ C*T/H)
    (hnear : ∀ i : ℕ, i < n →
      ‖I ((i : ℤ)+1)‖ + ‖I (-((i : ℤ)+1))‖ ≤ 2*P/Real.sqrt T)
    (hfar : ∀ i : ℕ, n ≤ i →
      H * (‖I ((i : ℤ)+1)‖ + ‖I (-((i : ℤ)+1))‖) ≤
        2*P * (if i < u then ((i : ℝ)+1)⁻¹ else (u : ℝ)*(((i : ℝ)+1)^2)⁻¹)) :
    (∑ a ∈ (Finset.univ : Finset (ZMod u)).erase 0,
      ‖(H : ℂ) * ∑' k : ℤ, residueAlias u I a k‖) ≤
        P * (2*C*Real.sqrt T+20*Real.log (2*u)) := by
  let f := fun i : ℕ => ‖I ((i : ℤ)+1)‖ + ‖I (-((i : ℤ)+1))‖
  let g := fun i : ℕ => if i < u then ((i : ℝ)+1)⁻¹ else (u : ℝ)*(((i : ℝ)+1)^2)⁻¹
  have hu : 0 < u := Nat.pos_of_ne_zero (NeZero.ne u)
  have hf : Summable f :=
    (hI.comp_injective (show Function.Injective (fun i : ℕ => (i : ℤ)+1) by
      intro i j h; change (i : ℤ)+1 = (j : ℤ)+1 at h; omega)).add
      (hI.comp_injective (show Function.Injective (fun i : ℕ => -((i : ℤ)+1)) by
        intro i j h; change -((i : ℤ)+1) = -((j : ℤ)+1) at h; omega))
  have hsq : Summable (fun i : ℕ => (((i : ℝ)+1)^2)⁻¹) := by
    have h := Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h
  have hg : Summable g := by
    apply (summable_nat_add_iff u).mp
    simpa only [g, Nat.not_lt.mpr (Nat.le_add_left u _), ite_false] using
      (((summable_nat_add_iff u).mpr hsq).mul_left (u : ℝ))
  have hgn (i : ℕ) : 0 ≤ g i := by dsimp only [g]; split_ifs <;> positivity
  have hgtsum : (∑' i : ℕ, g i) =
      (∑ i ∈ range u, ((i : ℝ)+1)⁻¹) +
      (u : ℝ)*∑' i : ℕ, ((u+i+1 : ℝ)^2)⁻¹ := by
    rw [← hg.sum_add_tsum_nat_add u]
    have hpre : (∑ i ∈ range u, g i) = ∑ i ∈ range u, ((i : ℝ)+1)⁻¹ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [g, Finset.mem_range.mp hi]
    have htail (i : ℕ) : g (i+u) = (u : ℝ)*((u+i+1 : ℝ)^2)⁻¹ := by
      simp [g, Nat.not_lt.mpr (Nat.le_add_left u i), Nat.cast_add, add_comm (i : ℝ)]
    simp_rw [hpre, htail, tsum_mul_left]
  have htail : H*(∑' i : ℕ, f (i+n)) ≤ (2*P)*(∑' i : ℕ, g (i+n)) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    exact Summable.tsum_le_tsum
      (fun i => hfar (i+n) (Nat.le_add_left n i))
      (((summable_nat_add_iff n).mpr hf).mul_left H)
      (((summable_nat_add_iff n).mpr hg).mul_left (2*P))
  have htail' : (∑' i : ℕ, g (i+n)) ≤ ∑' i : ℕ, g i := by
    rw [← hg.sum_add_tsum_nat_add n]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hgn i)
  have hfarbound : H*(∑' i : ℕ, f (i+n)) ≤ P*(10*Real.log (2*u)) := by
    refine htail.trans ((mul_le_mul_of_nonneg_left htail' (by positivity)).trans ?_)
    rw [hgtsum, mul_comm 2 P, mul_assoc]
    exact mul_le_mul_of_nonneg_left (farAliasInfiniteSum u hu) hP
  have hnearbound : H*(∑ i ∈ range n, f i) ≤ P*(2*C*Real.sqrt T+10*Real.log (2*u)) := by
    have hh := oscillatoryCompletionMass hH hT hC hP hu n 0 f hcount hnear
    refine le_trans (le_add_of_nonneg_right ?_) hh
    positivity
  refine (nonzeroResidues_le_signedAliases hH.le I hI).trans ?_
  change H*(∑' i : ℕ, f i) ≤ _
  rw [← hf.sum_add_tsum_nat_add n, mul_add]
  calc
    _ ≤ _ := add_le_add hnearbound hfarbound
    _ = _ := by ring

/-- Apply the alias identity to the original sampled reciprocal phase.
The near and far hypotheses are on the two signed integral aliases,
after rescaling by L/u. -/
theorem oscillatoryCompletionMass47 {u : ℕ} [NeZero u] {L θ C P : ℝ} {A : ℝ → ℂ}
    (spec : OscillatoryCompletionSpec) (hL : 0 < L) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hA : ContDiff ℝ ∞ A) (hcompact : HasCompactSupport A)
    (hsupport : ∃ c > (0 : ℝ), Function.support A ⊆ Set.Ici c) (n : ℕ)
    (hcount : (n : ℝ) ≤ C*(1+|θ|)/(L/u))
    (hnear : ∀ i : ℕ, i < n →
      ‖reciprocalOscillatoryIntegral A θ (((i : ℤ)+1 : ℤ)*(L/u))‖ +
      ‖reciprocalOscillatoryIntegral A θ ((-((i : ℤ)+1))*(L/u))‖ ≤
        2*P/Real.sqrt (1+|θ|))
    (hfar : ∀ i : ℕ, n ≤ i →
      (L/u) * (‖reciprocalOscillatoryIntegral A θ (((i : ℤ)+1 : ℤ)*(L/u))‖ +
      ‖reciprocalOscillatoryIntegral A θ ((-((i : ℤ)+1))*(L/u))‖) ≤
        2*P * (if i < u then ((i : ℝ)+1)⁻¹ else (u : ℝ)*(((i : ℝ)+1)^2)⁻¹)) :
    (∑ a ∈ (Finset.univ : Finset (ZMod u)).erase 0,
      ‖oscillatoryCompletionCoeff u L θ A a‖) ≤
        P * (2*C*Real.sqrt (1+|θ|)+20*Real.log (2*u)) := by
  let I := fun v : ℤ => reciprocalOscillatoryIntegral A θ (v*(L/u))
  have hu : 0 < u := Nat.pos_of_ne_zero (NeZero.ne u)
  have hH : 0 < L/(u : ℝ) := div_pos hL (by exact_mod_cast hu)
  have hT : 0 < 1+|θ| := by positivity
  have hid (a : ZMod u) :
      oscillatoryCompletionCoeff u L θ A a = ((L/u : ℝ) : ℂ) * ∑' v : ℤ, residueAlias u I a v :=
    (spec.aliasIdentity u L θ A a hu hL hA hcompact hsupport).2.2.2
  have hI : Summable (fun v => ‖I v‖) :=
    (spec.aliasIdentity u L θ A 0 hu hL hA hcompact hsupport).2.2.1
  simp_rw [hid]
  apply oscillatoryNonzeroResidueMass hH hT hC hP I hI n hcount
  · simpa only [I, Int.cast_add, Int.cast_one, Int.cast_neg] using hnear
  · simpa only [I, Int.cast_add, Int.cast_one, Int.cast_neg] using hfar

/-- The analytic near/far estimates imply the complete nonzero Fourier mass
bound, uniformly in the modulus, the reciprocal phase and the interval length. -/
theorem OscillatoryCompletionSpec.nonzeroMass (spec : OscillatoryCompletionSpec)
    (c₀ c₁ c₂ : ℝ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : c₁ < c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℕ) [NeZero u] (L θ P : ℝ) (A : ℝ → ℂ),
      c₀ ≤ L → 0 < P → ContDiff ℝ ∞ A → HasCompactSupport A →
      Function.support A ⊆ Set.Icc c₁ c₂ →
      (∀ x, ‖A x‖ ≤ P) →
      (∫ x, ‖deriv A x‖) ≤ P →
      (∫ x, ‖iteratedDeriv 2 A x‖) ≤ P*(1+L) →
      (∑ a ∈ (Finset.univ : Finset (ZMod u)).erase 0, ‖oscillatoryCompletionCoeff u L θ A a‖) ≤
        C*P*(Real.sqrt (1+|θ|) + Real.log (2*u)) := by
  obtain ⟨C, hC₁, hest⟩ := spec.nearFar c₁ c₂ hc₁ hc₂
  refine ⟨C*(1+c₀⁻¹)*(2*C+20), by positivity, ?_⟩
  intro u hNe L θ P A hL₀ hP hA hcomp hsupp hsup hd hdd
  have hL : 0 < L := hc₀.trans_le hL₀
  have hu : 0 < u := Nat.pos_of_ne_zero hNe.ne
  have hur : 0 < (u : ℝ) := by exact_mod_cast hu
  have hC : 0 ≤ C := by linarith
  let H := L/(u : ℝ)
  let T := 1+|θ|
  let M := C*P*(1+c₀⁻¹)
  let n := ⌊C*T/H⌋₊
  have hH : 0 < H := div_pos hL hur
  have hT : 0 < T := by dsimp [T]; positivity
  have hCP : 0 ≤ C*P := mul_nonneg hC hP.le
  have hm : C*P ≤ M := by
    dsimp [M]
    exact le_mul_of_one_le_right hCP (by linarith [inv_nonneg.mpr hc₀.le])
  have hM : 0 ≤ M := hCP.trans hm
  have hc : (n : ℝ) ≤ C*T/H := Nat.floor_le (by positivity)
  have h1 i (hi : i < n) : (((i : ℝ)+1)*H) ≤ C*T := by
    apply (le_div_iff₀ hH).mp
    have hs : i + 1 ≤ n := Nat.succ_le_of_lt hi
    have hi' : (i : ℝ)+1 ≤ (n : ℝ) := by exact_mod_cast hs
    exact hi'.trans hc
  have h2 i (hi : n ≤ i) : C*T < (((i : ℝ)+1)*H) := by
    apply (div_lt_iff₀ hH).mp
    have hi' : (n : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    exact (Nat.lt_floor_add_one (C*T/H)).trans_le
      (show (n : ℝ)+1 ≤ (i : ℝ)+1 by linarith only [hi'])
  have doNear (i : ℕ) (hi : i < n) :
      ‖reciprocalOscillatoryIntegral A θ (((i : ℤ)+1 : ℤ)*(L/u))‖ +
      ‖reciprocalOscillatoryIntegral A θ ((-((i : ℤ)+1))*(L/u))‖ ≤ 2*M/Real.sqrt T := by
    let z := (((i : ℝ)+1)*H)
    have hz : 0 < z := by dsimp [z]; positivity
    have hp₁ := (hest A θ z L P hL hP hA hsupp hsup hd hdd).1
      (by rw [abs_of_pos hz]; exact h1 i hi)
    have hp₂ := (hest A θ (-z) L P hL hP hA hsupp hsup hd hdd).1
      (by rw [abs_neg, abs_of_pos hz]; exact h1 i hi)
    push_cast
    rw [neg_mul]
    change ‖reciprocalOscillatoryIntegral A θ z‖ + ‖reciprocalOscillatoryIntegral A θ (-z)‖ ≤ _
    have hs : ‖reciprocalOscillatoryIntegral A θ z‖ +
        ‖reciprocalOscillatoryIntegral A θ (-z)‖ ≤
          (C*P+C*P) / Real.sqrt T := by
      rw [add_div]
      exact add_le_add hp₁ hp₂
    exact hs.trans (div_le_div_of_nonneg_right (by linarith only [hm]) (Real.sqrt_nonneg T))
  have doFar (i : ℕ) (hi : n ≤ i) :
      H * (‖reciprocalOscillatoryIntegral A θ (((i : ℤ)+1 : ℤ)*(L/u))‖ +
      ‖reciprocalOscillatoryIntegral A θ ((-((i : ℤ)+1))*(L/u))‖) ≤
        2*M * (if i < u then ((i : ℝ)+1)⁻¹ else (u : ℝ)*(((i : ℝ)+1)^2)⁻¹) := by
    let m := (i : ℝ)+1
    let z := m*H
    have hm₀ : 0 < m := by dsimp [m]; positivity
    have hz : 0 < z := mul_pos hm₀ hH
    have hp₁ := (hest A θ z L P hL hP hA hsupp hsup hd hdd).2
      (by rw [abs_of_pos hz]; exact h2 i hi)
    have hp₂ := (hest A θ (-z) L P hL hP hA hsupp hsup hd hdd).2
      (by rw [abs_neg, abs_of_pos hz]; exact h2 i hi)
    rw [abs_of_pos hz] at hp₁
    rw [abs_neg, abs_of_pos hz, neg_sq] at hp₂
    push_cast
    rw [neg_mul]
    change H*(‖reciprocalOscillatoryIntegral A θ z‖ + ‖reciprocalOscillatoryIntegral A θ (-z)‖) ≤ _
    have hadd := mul_le_mul_of_nonneg_left (add_le_add hp₁ hp₂) hH.le
    have hb : H*(‖reciprocalOscillatoryIntegral A θ z‖ +
        ‖reciprocalOscillatoryIntegral A θ (-z)‖) ≤
        H*(2*C*P*min (1/z) ((1+L)/z^2)) := by
      linarith only [hadd]
    split_ifs
    · refine hb.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) hH.le).trans ?_)
      have he : H*(2*C*P*(1/z)) = 2*C*P*m⁻¹ := by
        dsimp only [z]
        field_simp [hH.ne', hm₀.ne']
      rw [he]
      exact mul_le_mul_of_nonneg_right (by linarith only [hm]) (by positivity)
    · refine hb.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) hH.le).trans ?_)
      have he : H*(2*C*P*((1+L)/z^2)) =
          2*(C*P*(1+L⁻¹))*((u : ℝ)*(m^2)⁻¹) := by
        dsimp only [z,H]
        field_simp [hm₀.ne', hL.ne', hur.ne']
        ring
      have hInv : L⁻¹ ≤ c₀⁻¹ := (inv_le_inv₀ hL hc₀).mpr hL₀
      rw [he]
      exact mul_le_mul_of_nonneg_right (by
        dsimp [M]
        linarith only [mul_le_mul_of_nonneg_left (add_le_add_left hInv 1) hCP]) (by positivity)
  have hm₄₇ := oscillatoryCompletionMass47 spec hL hC hM hA hcomp
    (show ∃ c > (0 : ℝ), Function.support A ⊆ Set.Ici c from
      ⟨c₁, hc₁, fun _ hx => (hsupp hx).1⟩) n hc doNear doFar
  refine hm₄₇.trans ?_
  have hs : 0 ≤ Real.sqrt (1+|θ|) := Real.sqrt_nonneg _
  have hh : 0 ≤ Real.log (2*u) := Real.log_nonneg (by
    have hu₁ : (1 : ℝ) ≤ u := by exact_mod_cast hu
    linarith)
  dsimp [M]
  have hb : 2*C*Real.sqrt (1+|θ|)+20*Real.log (2*u) ≤
      (2*C+20)*(Real.sqrt (1+|θ|)+Real.log (2*u)) := by nlinarith [mul_nonneg hC hh]
  calc
    _ ≤ C*P*(1+c₀⁻¹)*_ := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

def typeIIFiber (α β J : ℕ) (a b : ℤ → ℂ) (v : ℤ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), ∑ n ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
    if (β : ℤ)*m-(α : ℤ)*n = v then a m * star (b n) else 0

def typeIIBesselScale (C P V K' : ℝ) : ℝ := 4 * Real.pi * Real.sqrt (P*V*K')/C

def classicalKloosterman (c : ℕ) (m n : ℤ) : ℂ := by
  by_cases hc : c = 0
  · exact 0
  · letI : NeZero c := ⟨hc⟩
    exact ∑ x : (ZMod c)ˣ, Complex.exp
      ((2 * Real.pi * ((m : ℝ) * ((x : ZMod c).val : ℝ) +
        (n : ℝ) * (((x⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℝ)) / c : ℝ) * Complex.I)

def kuzGeometric (Q : ℕ) (m n : ℤ) (φ : ℝ → ℂ) : ℂ :=
  ∑' c : ℕ, if c ≠ 0 ∧ Q ∣ c then
    classicalKloosterman c m n / (c : ℂ) *
      φ (4 * Real.pi * Real.sqrt (|(m : ℝ)| * |(n : ℝ)|) / c)
    else 0

/-- A test function separated in the two Fourier slots after rescaling by Y. -/
def typeIISeparatedProfile (Y : ℝ) (Wsharp : ℝ → ℝ → ℝ → ℂ)
    (ξ ξ' y : ℝ) : ℂ :=
  ∫ x : ℝ, ∫ x' : ℝ,
    Wsharp x x' (y / Y) *
      Complex.exp (-(2 * Real.pi * (ξ * x + ξ' * x') : ℝ) * Complex.I)

/-- The Poisson slots left after fixing a short-factor pair. Divisors s and
g are represented by the resulting level Q and numerator factor P. -/
structure TypeIIPairData where
  Q : ℕ
  P : ℕ
  longSupport : Finset ℕ
  longWeight : ℕ → ℂ
  deltaSupport : Finset ℤ
  deltaWeight : ℤ → ℂ

def typeIIPeriodized (Q : ℕ) (m : ℤ) (F : ℝ → ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 0 (Q-1),
    (∑' j : ℤ, F ((n : ℝ)+(j : ℝ)*Q)) *
    (if Nat.Coprime n Q then
       Complex.exp ((2*Real.pi*(m : ℝ)*
         (((n : ZMod Q)⁻¹).val : ℝ)/Q : ℝ)*Complex.I) else 0)

def typeIIMode (Q : ℕ) (m k : ℤ) (F : ℝ → ℂ) : ℂ :=
  (Q : ℂ)⁻¹ * classicalKloosterman Q k m *
    (∫ u : ℝ, F u * Complex.exp (-(2*Real.pi*(k : ℝ)*u/Q : ℝ)*Complex.I))

def TypeIIPairData.full (P : TypeIIPairData) (F : ℝ → ℂ) : ℂ :=
  ∑ m₀ ∈ P.longSupport, P.longWeight m₀ *
    ∑ Δ ∈ P.deltaSupport, P.deltaWeight Δ *
      typeIIPeriodized (P.Q * m₀) ((P.P : ℤ) * Δ) F

def TypeIIPairData.equalDifference (P : TypeIIPairData) (F : ℝ → ℂ) : ℂ :=
  ∑ m₀ ∈ P.longSupport, P.longWeight m₀ *
    (if 0 ∈ P.deltaSupport then P.deltaWeight 0 * typeIIPeriodized (P.Q * m₀) 0 F else 0)

def TypeIIPairData.secondZero (P : TypeIIPairData) (F : ℝ → ℂ) : ℂ :=
  ∑ m₀ ∈ P.longSupport, P.longWeight m₀ *
    ∑ Δ ∈ P.deltaSupport.erase 0, P.deltaWeight Δ *
      typeIIMode (P.Q * m₀) ((P.P : ℤ) * Δ) 0 F

def TypeIIPairData.nonzeroModes (P : TypeIIPairData) (F : ℝ → ℂ) : ℂ :=
  ∑ m₀ ∈ P.longSupport, P.longWeight m₀ *
    ∑ Δ ∈ P.deltaSupport.erase 0, P.deltaWeight Δ *
      ∑' k : ℤ, if k = 0 then 0 else typeIIMode (P.Q * m₀) ((P.P : ℤ) * Δ) k F

structure TypeIICompletionSpec : Prop where
  fiberBound : ∃ C : ℝ, 0 < C ∧ ∀ (α β J V : ℕ) (T : ℝ) (a b : ℤ → ℂ),
    Nat.Coprime α β → 1 ≤ J → 1 ≤ V → 1 ≤ T →
    T ≤ α → (α : ℝ) ≤ 2*T → T ≤ β → (β : ℝ) ≤ 2*T →
    (∀ n : ℤ, ‖a n‖ ≤ 1 ∧ ‖b n‖ ≤ 1) →
    (∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), ‖typeIIFiber α β J a b v‖^2) ≤
      C * min ((J : ℝ)^2*(1+J/T)) (V*(1+J/T)^2)
  separatedWeight : ∀ (A C P V K' : ℝ), 0 < A → 0 < C → 0 < P →
    0 < V → 0 < K' → ∀ (G : ℝ → ℝ → ℝ → ℂ),
    (∀ x y, ContDiff ℝ ∞ (G x y) ∧ HasCompactSupport (G x y)) →
    ∃ Φ : ℝ → ℝ → ℝ → ℂ, ∀ x y z,
      Φ x y z = (typeIIBesselScale C P V K' : ℂ) *
        (∫ w : ℝ, G x y w * Complex.exp (-(2*Real.pi*z*w : ℝ)*Complex.I))
  /-- The two-frequency inversion controls all fixed scaled derivatives. -/
  separatedFourierSeminorm : ∀ (c₁ c₂ : ℝ) (L j : ℕ), 0 < c₁ → c₁ < c₂ →
    ∃ C : ℝ, 0 < C ∧ ∀ (Y P : ℝ) (Wsharp : ℝ → ℝ → ℝ → ℂ),
      0 < Y → 0 ≤ P →
      (∀ x x' s : ℝ, (x ∉ Set.Icc c₁ c₂ ∨ x' ∉ Set.Icc c₁ c₂ ∨
        s ∉ Set.Icc c₁ c₂) → Wsharp x x' s = 0) →
      (∀ x x', ContDiff ℝ ∞ (Wsharp x x')) →
      (∀ x' s, ContDiff ℝ ∞ (fun x => Wsharp x x' s)) →
      (∀ x s, ContDiff ℝ ∞ (fun x' => Wsharp x x' s)) →
      (∀ a b : ℕ, a ≤ L → b ≤ L → ∀ x x' s,
        ‖iteratedDeriv a (fun v =>
          iteratedDeriv b (fun w => iteratedDeriv j (Wsharp v w) s) x') x‖ ≤ P) →
      ∀ ξ ξ' y : ℝ,
        Y^j * ‖iteratedDeriv j (typeIISeparatedProfile Y Wsharp ξ ξ') y‖ ≤
          C * P * (1 + |ξ|)⁻¹ ^ L * (1 + |ξ'|)⁻¹ ^ L
  secondPoisson : ∀ (Q : ℕ) (m : ℤ) (F : ℝ → ℂ), Q ≠ 0 →
    ContDiff ℝ ∞ F → HasCompactSupport F →
    (∑ n ∈ Finset.Icc 0 (Q-1),
      (∑' j : ℤ, F ((n : ℝ)+(j : ℝ)*Q)) *
      (if Nat.Coprime n Q then
          Complex.exp ((2*Real.pi*(m : ℝ)*
            (((n : ZMod Q)⁻¹).val : ℝ)/Q : ℝ)*Complex.I) else 0)) =
      (Q : ℂ)⁻¹ * ∑' k : ℤ, classicalKloosterman Q k m *
        (∫ u : ℝ, F u * Complex.exp (-(2*Real.pi*(k : ℝ)*u/Q : ℝ)*Complex.I))

/-- The first Poisson identity retains exactly the frequencies used by the
factorized Type II sum, with the original residue and the discarded tail. -/
theorem typeIIFirstPoissonInput {q η ε r shift : ℝ} {F : ℂ → ℝ → ℂ}
    {L : PoissonLineData} (hL : L.Valid q shift)
    (h : PoissonRemainderSpec q η ε r shift F L.d L) {t : ℂ} (ht : |t.im| ≤ H η) (G : ℕ) :
    poissonRemainder q ε r shift F t = heightPhase q ε r t *
      ((∑ g ∈ (Finset.Icc (-(G : ℤ)) (G : ℤ)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I * (g : ℂ) *
          ((L.residue : ℝ) / L.v : ℝ)) * poissonCoefficient F t g) +
        poissonFrequencyTail F shift t G) := by
  rcases hL with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hs⟩
  simpa only [poissonRetained, poissonMode, ← hs] using h.frequencyTruncation t ht G

/-- Split off the equal-difference contribution before the second Poisson
summation, and then split its exact zero mode off the completed series. -/
theorem typeIISplitCompletedPair (h : TypeIICompletionSpec)
    {D : TypeIIPairData} {F : ℝ → ℂ} (hQ : 0 < D.Q)
    (hpositive : ∀ m₀ ∈ D.longSupport, 0 < m₀)
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (hSum : ∀ m₀ ∈ D.longSupport, ∀ Δ ∈ D.deltaSupport.erase 0,
      Summable (fun k => typeIIMode (D.Q * m₀) ((D.P : ℤ) * Δ) k F)) :
    D.full F = D.equalDifference F + D.secondZero F + D.nonzeroModes F := by
  have hcomplete (m₀ : ℕ) (hm : m₀ ∈ D.longSupport) (Δ : ℤ) (hΔ : Δ ∈ D.deltaSupport.erase 0) :
      typeIIPeriodized (D.Q*m₀) ((D.P : ℤ)*Δ) F =
        typeIIMode (D.Q*m₀) ((D.P : ℤ)*Δ) 0 F +
        ∑' k : ℤ, if k = 0 then 0 else typeIIMode (D.Q*m₀) ((D.P : ℤ)*Δ) k F := by
    calc
      _ = ∑' k : ℤ, typeIIMode (D.Q*m₀) ((D.P : ℤ)*Δ) k F := by
        unfold typeIIPeriodized
        rw [h.secondPoisson (D.Q*m₀) ((D.P : ℤ)*Δ) F
          (mul_ne_zero hQ.ne' (hpositive m₀ hm).ne') hF hc]
        simp only [typeIIMode, mul_assoc, tsum_mul_left]
      _ = _ := (hSum m₀ hm Δ hΔ).tsum_eq_add_tsum_ite 0
  have hsplit (m₀ : ℕ) (hm : m₀ ∈ D.longSupport) :
      (∑ Δ ∈ D.deltaSupport, D.deltaWeight Δ *
        typeIIPeriodized (D.Q*m₀) ((D.P : ℤ)*Δ) F) =
      (if 0 ∈ D.deltaSupport then D.deltaWeight 0 * typeIIPeriodized (D.Q*m₀) 0 F else 0) +
      (∑ Δ ∈ D.deltaSupport.erase 0, D.deltaWeight Δ *
        typeIIMode (D.Q*m₀) ((D.P : ℤ)*Δ) 0 F) +
      (∑ Δ ∈ D.deltaSupport.erase 0, D.deltaWeight Δ *
        ∑' k : ℤ, if k = 0 then 0 else typeIIMode (D.Q*m₀) ((D.P : ℤ)*Δ) k F) := by
    let f := fun Δ : ℤ => D.deltaWeight Δ * typeIIPeriodized (D.Q*m₀) ((D.P : ℤ)*Δ) F
    have hzero : (∑ Δ ∈ D.deltaSupport, f Δ) =
        (if 0 ∈ D.deltaSupport then f 0 else 0) + ∑ Δ ∈ D.deltaSupport.erase 0, f Δ := by
      by_cases hz : 0 ∈ D.deltaSupport
      · simpa only [ite_eq_left hz] using (Finset.add_sum_erase D.deltaSupport f hz).symm
      · simp [hz, Finset.erase_eq_of_notMem]
    have hnz :
        (∑ Δ ∈ D.deltaSupport.erase 0, f Δ) =
          (∑ Δ ∈ D.deltaSupport.erase 0, D.deltaWeight Δ *
            typeIIMode (D.Q*m₀) ((D.P : ℤ)*Δ) 0 F) +
          (∑ Δ ∈ D.deltaSupport.erase 0, D.deltaWeight Δ *
            ∑' k : ℤ, if k = 0 then 0 else typeIIMode (D.Q*m₀) ((D.P : ℤ)*Δ) k F) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun Δ hΔ => by
        rw [← mul_add, ← hcomplete m₀ hm Δ hΔ]
    change (∑ Δ ∈ D.deltaSupport, f Δ) = _
    rw [hzero, hnz, add_assoc]
    simp only [f, mul_zero]
  unfold TypeIIPairData.full TypeIIPairData.equalDifference TypeIIPairData.secondZero
    TypeIIPairData.nonzeroModes
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m₀ hm => by rw [hsplit m₀ hm, mul_add, mul_add]

/-- The actual test function fixes its Bessel scale and its scaled derivative cost. -/
def spectralTestScale (φ : ℝ → ℂ) : ℝ :=
  if 0 < sSup (Function.support φ) then sSup (Function.support φ) else 1

theorem spectralTestScale_pos (φ : ℝ → ℂ) : 0 < spectralTestScale φ := by
  unfold spectralTestScale
  split_ifs with h
  · exact h
  · norm_num

def spectralTestNorm (φ : ℝ → ℂ) : ℝ :=
  ∑ j ∈ Finset.range 6, spectralTestScale φ ^ j *
    |sSup (Set.range (fun x : ℝ => ‖iteratedDeriv j φ x‖))|

theorem spectralTestNorm_nonneg (φ : ℝ → ℂ) : 0 ≤ spectralTestNorm φ := by
  unfold spectralTestNorm
  exact Finset.sum_nonneg (fun j _ => mul_nonneg
    (pow_nonneg (spectralTestScale_pos φ).le _) (abs_nonneg _))

/-- Parameters of a retained spectral dyad. The oldform multiplier is recovered
from the two dilation factors and the primitive and original levels. -/
structure SpectralLocalData where
  Y : ℝ
  eps : ℝ
  D₁ : ℝ
  D₂ : ℝ
  continuousLength₁ : ℝ
  continuousLength₂ : ℝ
  P : ℕ
  Q₀ : ℕ
  u₀ : ℕ
  v₀ : ℕ
  heckeDivisor : ℕ
  leftLift : ℂ
  rightLift : ℂ

def SpectralLocalData.Valid (d : SpectralLocalData) (Q : ℕ) (m n : ℤ)
    (φ : ℝ → ℂ) : Prop :=
  0 < d.Y ∧ 0 ≤ d.eps ∧ d.eps ≤ 1 ∧ 0 ≤ d.D₁ ∧ 0 ≤ d.D₂ ∧
  0 < d.continuousLength₁ ∧ 0 < d.continuousLength₂ ∧
  0 < d.P ∧ 0 < d.Q₀ ∧ 0 < d.u₀ ∧ 0 < d.v₀ ∧ 0 < d.heckeDivisor ∧
  d.Q₀ ∣ Q ∧ d.u₀ ∣ Q/d.Q₀ ∧ d.v₀ ∣ Q/d.Q₀ ∧
  ‖d.leftLift‖ ≤ Real.sqrt d.u₀ ∧ ‖d.rightLift‖ ≤ Real.sqrt d.v₀ ∧
  d.Y = spectralTestScale φ ∧ d.eps = 0 ∧ d.P ∣ m.natAbs ∧ d.heckeDivisor ∣ d.P ∧
  d.continuousLength₁ = (m.natAbs : ℝ) / d.P ∧ d.continuousLength₂ = n.natAbs ∧
  d.D₁ = Real.sqrt ((d.P : ℝ)/d.heckeDivisor)/d.Q₀ ∧
  d.D₂ = d.continuousLength₁ * d.continuousLength₂ /
    ((d.u₀ : ℝ) * d.v₀ * d.heckeDivisor * d.Q₀)

/-- The index in the first trace slot is `P * Δ`. Once the Hecke numerator
is separated, the singleton lengths in (5.13)–(5.14) are `|Δ|` and `|k|`. -/
theorem SpectralLocalData.completedLengths {d : SpectralLocalData} {Q P : ℕ}
    {Δ k : ℤ} {φ : ℝ → ℂ} (h : d.Valid Q ((P : ℤ) * Δ) k φ) (hP : d.P = P) :
    d.continuousLength₁ = Δ.natAbs ∧ d.continuousLength₂ = k.natAbs ∧
    d.D₂ = (Δ.natAbs : ℝ) * k.natAbs / ((d.u₀ : ℝ) * d.v₀ * d.heckeDivisor * d.Q₀) := by
  obtain ⟨_, _, _, _, _, _, _, hPos, _, _, _, _, _, _, _, _, _, _, _, _, _, h₁, h₂, _, hD₂⟩ := h
  have hPosP : 0 < P := hP ▸ hPos
  have hP₀ : (P : ℝ) ≠ 0 := by
    exact_mod_cast hPosP.ne'
  have hUnramified : d.continuousLength₁ = Δ.natAbs := by
    rw [h₁, hP, Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul, mul_div_cancel_left₀ _ hP₀]
  exact ⟨hUnramified, h₂, by rw [hD₂, hUnramified, h₂]⟩

/-- Changing the separated numerator at fixed completed indices and
fixed normalization leaves both lengths and the second sieve density unchanged. -/
theorem spectralLengths_numeratorInvariant {d e : SpectralLocalData}
    {Q Q' P P' : ℕ} {Δ k : ℤ} {φ ψ : ℝ → ℂ}
    (hd : d.Valid Q ((P : ℤ) * Δ) k φ) (he : e.Valid Q' ((P' : ℤ) * Δ) k ψ)
    (hP : d.P = P) (hP' : e.P = P')
    (hu : d.u₀ = e.u₀) (hv : d.v₀ = e.v₀)
    (hr : d.heckeDivisor = e.heckeDivisor) (hQ : d.Q₀ = e.Q₀) :
    d.continuousLength₁ = e.continuousLength₁ ∧
      d.continuousLength₂ = e.continuousLength₂ ∧ d.D₂ = e.D₂ := by
  obtain ⟨hd₁, hd₂, hdD⟩ := SpectralLocalData.completedLengths hd hP
  obtain ⟨he₁, he₂, heD⟩ := SpectralLocalData.completedLengths he hP'
  exact ⟨hd₁.trans he₁.symm, hd₂.trans he₂.symm, by rw [hdD, heD, hu, hv, hr, hQ]⟩

/-- Regression for a trace slot `m = 15` carrying the Hecke numerator 5. -/
theorem spectralUnramifiedLengthsExample {d : SpectralLocalData} {Q : ℕ} {φ : ℝ → ℂ}
    (h : d.Valid Q 15 7 φ) (hP : d.P = 5) (hu : d.u₀ = 1) (hv : d.v₀ = 1)
    (hr : d.heckeDivisor = 1) (hQ : d.Q₀ = 1) :
    d.continuousLength₁ = 3 ∧ d.D₂ = 21 := by
  have h' : d.Valid Q ((5 : ℤ) * 3) 7 φ := h
  obtain ⟨h₁, _, hD₂⟩ := SpectralLocalData.completedLengths h' hP
  norm_num [hu, hv, hr, hQ] at h₁ hD₂
  exact ⟨h₁, hD₂⟩

/-- Realize the numerical regression inside the validity contract itself. -/
theorem spectralUnramifiedLengthsWitness (φ : ℝ → ℂ) :
    ∃ d : SpectralLocalData, d.Valid 1 15 7 φ ∧ d.P = 5 ∧
      d.u₀ = 1 ∧ d.v₀ = 1 ∧ d.heckeDivisor = 1 ∧ d.Q₀ = 1 ∧
      d.continuousLength₁ = 3 ∧ d.D₂ = 21 := by
  let d : SpectralLocalData :=
    { Y := spectralTestScale φ, eps := 0, D₁ := Real.sqrt 5, D₂ := 21,
      continuousLength₁ := 3, continuousLength₂ := 7, P := 5, Q₀ := 1,
      u₀ := 1, v₀ := 1, heckeDivisor := 1, leftLift := 0, rightLift := 0 }
  have hd : d.Valid 1 15 7 φ := by
    norm_num [SpectralLocalData.Valid, d, spectralTestScale_pos, Real.sqrt_nonneg]
  exact ⟨d, hd, rfl, rfl, rfl, rfl, rfl, spectralUnramifiedLengthsExample hd rfl rfl rfl rfl rfl⟩

def SpectralLocalData.liftNorm (d : SpectralLocalData) (Q : ℕ) : ℝ :=
  ‖((d.Q₀ : ℂ)/Q)*d.leftLift*d.rightLift‖

def SpectralLocalData.z (d : SpectralLocalData) : ℝ := 1 + d.Y

def SpectralLocalData.upper (d : SpectralLocalData) (i : ℕ) : ℝ :=
  d.z * (2 : ℝ)^i

def SpectralInput (Q : ℕ) (m n : ℤ) (φ : ℝ → ℂ) : Prop :=
  0 < Q ∧ m ≠ 0 ∧ n ≠ 0 ∧ ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
  Function.support φ ⊆ Set.Ioi 0 ∧
  ∃ a > (0 : ℝ), Function.support φ ⊆ Set.Ici a

/-- A discrete trace summand keeps its own primitive level, two dilation
indices, and the divisor in the unramified Hecke expansion. -/
structure SpectralArithmeticComponent where
  Q₀ : ℕ
  u₀ : ℕ
  v₀ : ℕ
  heckeDivisor : ℕ
  deriving DecidableEq

abbrev SpectralArithmeticDyad := ℕ × ℕ × ℕ × ℕ

def SpectralArithmeticComponent.dyad (c : SpectralArithmeticComponent) : SpectralArithmeticDyad :=
  (c.Q₀.log2, c.u₀.log2, c.v₀.log2, c.heckeDivisor.log2)

/-- The allowable discrete summands of a trace are indexed by actual divisors.
Vanishing terms can take the value zero at their prescribed indices. -/
def spectralArithmeticComponents (Q P : ℕ) : Finset SpectralArithmeticComponent :=
  Q.divisors.biUnion fun Q₀ =>
    ((Q / Q₀).divisors.product ((Q / Q₀).divisors.product P.divisors)).image
      fun a => ⟨Q₀, a.1, a.2.1, a.2.2⟩

theorem mem_spectralArithmeticComponents {Q P : ℕ} {c : SpectralArithmeticComponent} :
    c ∈ spectralArithmeticComponents Q P ↔ c.Q₀ ∈ Q.divisors ∧ c.u₀ ∈ (Q/c.Q₀).divisors ∧
      c.v₀ ∈ (Q/c.Q₀).divisors ∧ c.heckeDivisor ∈ P.divisors := by
  unfold spectralArithmeticComponents
  constructor
  · intro h
    obtain ⟨Q₀,hQ,hT⟩ := Finset.mem_biUnion.mp h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨hu,hrest⟩ := Finset.mem_product.mp ha
    obtain ⟨hv,hr⟩ := Finset.mem_product.mp hrest
    exact ⟨hQ,hu,hv,hr⟩
  · rintro ⟨hQ,hu,hv,hr⟩
    exact Finset.mem_biUnion.mpr ⟨c.Q₀,hQ,Finset.mem_image.mpr
      ⟨(c.u₀,c.v₀,c.heckeDivisor),Finset.mem_product.mpr ⟨hu,Finset.mem_product.mpr ⟨hv,hr⟩⟩,rfl⟩⟩

/-- `none` is the single continuous contribution at the original level. -/
def spectralAllComponents (Q P : ℕ) : Finset (Option SpectralArithmeticComponent) :=
  insert none ((spectralArithmeticComponents Q P).image some)

theorem mem_spectralAllComponents_some {Q P : ℕ} {c : SpectralArithmeticComponent} :
    some c ∈ spectralAllComponents Q P ↔ c ∈ spectralArithmeticComponents Q P := by
  simp [spectralAllComponents]

theorem none_mem_spectralAllComponents (Q P : ℕ) : none ∈ spectralAllComponents Q P :=
  Finset.mem_insert_self _ _

/-- The two coefficient slots surviving the oldform and Hecke dilations. -/
def SpectralArithmeticComponent.supportedAt (P : ℕ) (m n : ℤ)
    (c : SpectralArithmeticComponent) : Prop :=
  c.u₀ * c.heckeDivisor ∣ m.natAbs / P ∧ c.v₀ ∣ n.natAbs

instance (P : ℕ) (m n : ℤ) (c : SpectralArithmeticComponent) :
    Decidable (c.supportedAt P m n) := by
  unfold SpectralArithmeticComponent.supportedAt
  infer_instance

/-- The continuous contribution remains present. The discrete candidates
are filtered by the two exact divisibility conditions of (5.11). -/
def spectralSupportedComponents (Q P : ℕ) (m n : ℤ) :
    Finset (Option SpectralArithmeticComponent) :=
  letI : DecidablePred (fun c : Option SpectralArithmeticComponent =>
    c.elim True (fun d => d.supportedAt P m n)) := fun c =>
      match c with
      | none => isTrue True.intro
      | some d => inferInstanceAs (Decidable (d.supportedAt P m n))
  (spectralAllComponents Q P).filter fun c => c.elim True fun d => d.supportedAt P m n

@[simp] theorem mem_spectralSupportedComponents_some {Q P : ℕ} {m n : ℤ}
    {c : SpectralArithmeticComponent} :
    some c ∈ spectralSupportedComponents Q P m n ↔
      c ∈ spectralArithmeticComponents Q P ∧ c.supportedAt P m n := by
  simp [spectralSupportedComponents, mem_spectralAllComponents_some]

@[simp] theorem none_mem_spectralSupportedComponents (Q P : ℕ) (m n : ℤ) :
    none ∈ spectralSupportedComponents Q P m n := by
  simp [spectralSupportedComponents, none_mem_spectralAllComponents]

theorem spectralSupportedComponents_subset (Q P : ℕ) (m n : ℤ) :
    spectralSupportedComponents Q P m n ⊆ spectralAllComponents Q P := by
  intro c hc
  cases c with
  | none => exact none_mem_spectralAllComponents Q P
  | some c =>
    exact mem_spectralAllComponents_some.mpr (mem_spectralSupportedComponents_some.mp hc).1

def spectralComponentDyad (c : Option SpectralArithmeticComponent) : Option SpectralArithmeticDyad :=
  c.map SpectralArithmeticComponent.dyad

def spectralComponentIndices (Q P : ℕ) (tag : Option SpectralArithmeticDyad) :
    Finset (Option SpectralArithmeticComponent) :=
  (spectralAllComponents Q P).filter fun c => spectralComponentDyad c = tag

theorem mem_spectralComponentIndices {Q P : ℕ} {tag : Option SpectralArithmeticDyad}
    {c : Option SpectralArithmeticComponent} :
    c ∈ spectralComponentIndices Q P tag ↔
      c ∈ spectralAllComponents Q P ∧ spectralComponentDyad c = tag := Finset.mem_filter

def SpectralLocalData.arithmeticComponent (d : SpectralLocalData) : SpectralArithmeticComponent :=
  ⟨d.Q₀,d.u₀,d.v₀,d.heckeDivisor⟩

def SpectralComponentInput (Q P : ℕ) (m n : ℤ) (φ : ℝ → ℂ)
    (c : Option SpectralArithmeticComponent) : Prop :=
  SpectralInput Q m n φ ∧ 0 < P ∧ Nat.Coprime P Q ∧
    P ∣ m.natAbs ∧ c ∈ spectralAllComponents Q P

abbrev SpectralComponentsValue :=
  ℕ → ℕ → ℤ → ℤ → (ℝ → ℂ) → Option SpectralArithmeticComponent → Fin 3 → ℂ

abbrev SpectralComponentsData :=
  ℕ → ℕ → ℤ → ℤ → (ℝ → ℂ) → Option SpectralArithmeticComponent → SpectralLocalData

/-- Both primitive levels occur in the exact divisor index at level 17.
Their dyadic labels differ and a single factor-two interval cannot cover both. -/
theorem spectralPrimitiveLevelsAtSeventeen :
    some (⟨1,1,1,1⟩ : SpectralArithmeticComponent) ∈ spectralAllComponents 17 1 ∧
    some (⟨17,1,1,1⟩ : SpectralArithmeticComponent) ∈ spectralAllComponents 17 1 ∧
    spectralComponentDyad (some ⟨1,1,1,1⟩) ≠ spectralComponentDyad (some ⟨17,1,1,1⟩) ∧
    (∀ X : ℝ, ¬ ((1 : ℝ) ∈ Set.Icc (X/2) (2*X) ∧ (17 : ℝ) ∈ Set.Icc (X/2) (2*X))) := by
  refine ⟨?_,?_,by decide,?_⟩
  · rw [mem_spectralAllComponents_some, mem_spectralArithmeticComponents]
    decide
  · rw [mem_spectralAllComponents_some, mem_spectralArithmeticComponents]
    decide
  · rintro X ⟨h₁,h₁₇⟩
    linarith only [h₁.1,h₁₇.2]

def discreteLayer (regular : ℕ → ℝ → ℝ → ℂ) (s₁ s₂ : ℝ → ℝ → ℝ)
    (d : SpectralLocalData) (B : ℕ) (U : ℝ) : ℝ :=
  U ^ d.eps * ‖regular B d.Y U‖ * (Real.sqrt (s₁ U d.D₁) * Real.sqrt (s₂ U d.D₂))

def continuousLayer (regular : ℕ → ℝ → ℝ → ℂ) (s₁ s₂ : ℝ → ℝ → ℝ)
    (d : SpectralLocalData) (Q B : ℕ) (U : ℝ) : ℝ :=
  U ^ d.eps * ‖regular B d.Y U‖ *
    (Real.sqrt (s₁ U (d.continuousLength₁ / Q)) *
      Real.sqrt (s₂ U (d.continuousLength₂ / Q)))

/-- The coefficient in the two singleton large-sieve slots is one. The only
remaining profile multiplier is the canonical seminorm of the given test. -/
def spectralDiagonalCost (d : SpectralLocalData) (Q : ℕ) (φ : ℝ → ℂ) : ℝ :=
  ((d.Q₀ : ℝ)/Q) * Real.sqrt ((d.u₀ : ℝ)*d.v₀) * spectralTestNorm φ *
    (1+|Real.log d.Y|) * Real.sqrt (1+d.D₁) * d.z^(1+d.eps)

def spectralDensityCost (d : SpectralLocalData) (Q : ℕ) (φ : ℝ → ℂ) : ℝ :=
  ((d.Q₀ : ℝ)/Q) * Real.sqrt ((d.u₀ : ℝ)*d.v₀) * spectralTestNorm φ *
    (1+|Real.log d.Y|) * Real.sqrt (1+d.D₁) * Real.sqrt d.D₂ * d.z^d.eps

def spectralExceptionalCost (exceptional : ℝ → ℂ) (s₁ s₂ : ℝ → ℝ → ℝ)
    (d : SpectralLocalData) (Q : ℕ) (φ : ℝ → ℂ) : ℝ :=
  d.liftNorm Q * spectralTestNorm φ * ‖exceptional d.Y‖ *
    (Real.sqrt (s₁ 1 d.D₁) * Real.sqrt (s₂ 1 d.D₂))

/-- The exceptional unit contribution in (5.18) has no regular-layer factor Z. -/
def spectralExceptionalUnitCost (d : SpectralLocalData) (Q : ℕ) (φ : ℝ → ℂ) : ℝ :=
  d.liftNorm Q * spectralTestNorm φ * (1+|Real.log d.Y|) *
    (1+d.Y^(-7/32 : ℝ)) * Real.sqrt (1+d.D₁)

/-- The exceptional length contribution enters the density budget. -/
def spectralExceptionalLengthCost (d : SpectralLocalData) (Q : ℕ) (φ : ℝ → ℂ) : ℝ :=
  spectralExceptionalUnitCost d Q φ * Real.sqrt d.D₂

def spectralContinuousCost (regular : ℕ → ℝ → ℝ → ℂ) (c₁ c₂ : ℝ → ℝ → ℝ)
    (d : SpectralLocalData) (Q : ℕ) (φ : ℝ → ℂ) : ℝ :=
  spectralTestNorm φ * Real.sqrt d.continuousLength₂ *
    (continuousLayer regular c₁ c₂ d Q 0 d.z +
      ∑' i : ℕ, continuousLayer regular c₁ c₂ d Q 4 (d.upper i))

/-- Exact inverse Kuznetsov on the finite arithmetic components and the
single continuous term at the original level. Each estimate is imposed
at the component's own arithmetic data. -/
structure FullSpectrumSpec (regular : ℕ → ℝ → ℝ → ℂ)
    (exceptional : ℝ → ℂ) (sieveOne sieveTwo continuousOne continuousTwo : ℝ → ℝ → ℝ)
    (spectral : SpectralComponentsValue) (localData : SpectralComponentsData) : Prop where
  inverseKuznetsov : ∀ (Q P : ℕ) (m n : ℤ) (φ : ℝ → ℂ),
    SpectralInput Q m n φ → 0 < P → Nat.Coprime P Q → P ∣ m.natAbs →
    kuzGeometric Q m n φ = ∑ c ∈ spectralAllComponents Q P, ∑ i : Fin 3, spectral Q P m n φ c i
  discreteSupportVanishing : ∀ (Q P : ℕ) (m n : ℤ) (φ : ℝ → ℂ)
    (c : SpectralArithmeticComponent) (i : Fin 3),
    SpectralComponentInput Q P m n φ (some c) →
    ¬ c.supportedAt P m n → spectral Q P m n φ (some c) i = 0
  continuousOnlyAtOriginalLevel : ∀ Q P m n φ c, spectral Q P m n φ (some c) 2 = 0
  discreteOnlyAtPrimitiveLevels : ∀ Q P m n φ,
    spectral Q P m n φ none 0 = 0 ∧ spectral Q P m n φ none 1 = 0
  regularKernel : ∀ B : ℕ, B = 0 ∨ B = 4 → ∃ C : ℝ, 0 < C ∧
    ∀ Y U : ℝ, 0 < Y → 1 ≤ U →
      ‖regular B Y U‖ ≤ C * ((1+|Real.log Y|)/(1+Y)) * min 1 (((1+Y)/U)^B)
  exceptionalFactor : ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 0 < Y →
    ‖exceptional Y‖ ≤ C * (1+|Real.log Y|) * (1+Y^(-7/32 : ℝ))
  sieveSquares : ∃ C : ℝ, 0 < C ∧ ∀ U D₁ D₂ : ℝ, 1 ≤ U → 0 ≤ D₁ → 0 ≤ D₂ →
    0 ≤ sieveOne U D₁ ∧ sieveOne U D₁ ≤ C*(U^2+D₁) ∧
    0 ≤ sieveTwo U D₂ ∧ sieveTwo U D₂ ≤ C*(U^2+D₂)
  sequenceSquare : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (U D N : ℝ), 5 ≤ q → 1 ≤ U → 0 ≤ D → 0 ≤ N →
      sieveTwo U D * N^2 ≤ C * (q : ℝ)^ε * U^ε * (U^2+D) * N^2
  oldformLift : ∃ C : ℝ, 0 < C ∧ ∀ P Q₀ Q u₀ v₀ rₘ : ℕ,
    0 < P → 0 < Q₀ → 0 < Q → 0 < rₘ → Q₀ ∣ Q → u₀ ∣ Q/Q₀ → v₀ ∣ Q/Q₀ →
    ∀ (a b : ℂ), ‖a‖ ≤ (u₀ : ℝ).sqrt → ‖b‖ ≤ (v₀ : ℝ).sqrt →
    ‖((Q₀ : ℂ)/Q)*a*b‖ ≤ C * ((Q₀ : ℝ)/Q) * Real.sqrt ((u₀ : ℝ)*v₀)
  continuousSquares : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q Q : ℕ) (U V K N : ℝ),
      5 ≤ q → 0 < Q → 1 ≤ U → 0 < V → 0 < K → 0 ≤ N →
      0 ≤ continuousOne U (V/Q) ∧
      continuousOne U (V/Q) * N^2 ≤
        C * (q : ℝ)^ε * U^(2+ε) * (1+V/Q) * N^2 ∧
      0 ≤ continuousTwo U (K/Q) ∧
      continuousTwo U (K/Q) * K ≤ C * (q : ℝ)^ε * U^(2+ε) * (1+K/Q) * K

  localDataValid : ∀ Q P m n φ c, SpectralComponentInput Q P m n φ c →
    (localData Q P m n φ c).Valid Q m n φ
  localDataMatches : ∀ Q P m n φ c, SpectralComponentInput Q P m n φ c →
    let d := localData Q P m n φ c
    d.P = P ∧ d.arithmeticComponent = c.getD ⟨Q,1,1,1⟩
  regularBranch : ∀ Q P m n φ c, SpectralComponentInput Q P m n φ c →
    let d := localData Q P m n φ c
    ‖spectral Q P m n φ c 0‖ ≤ d.liftNorm Q * spectralTestNorm φ *
      (discreteLayer regular sieveOne sieveTwo d 0 d.z +
        ∑' i : ℕ, discreteLayer regular sieveOne sieveTwo d 4 (d.upper i))
  exceptionalBranch : ∀ Q P m n φ c, SpectralComponentInput Q P m n φ c →
    let d := localData Q P m n φ c
    ‖spectral Q P m n φ c 1‖ ≤ spectralExceptionalCost exceptional sieveOne sieveTwo d Q φ
  continuousBranch : ∀ Q P m n φ c, SpectralComponentInput Q P m n φ c →
    let d := localData Q P m n φ c
    Summable (fun i : ℕ => continuousLayer regular continuousOne continuousTwo d Q 4
      (d.upper i)) ∧
    ‖spectral Q P m n φ c 2‖ ≤ spectralContinuousCost regular continuousOne continuousTwo d Q φ

/-- A candidate outside the exact support contributes zero in each branch. -/
theorem FullSpectrumSpec.spectralSummand_eq_zero_of_not_mem_supported
    {regular : ℕ → ℝ → ℝ → ℂ} {exceptional : ℝ → ℂ} {s₁ s₂ c₁ c₂ : ℝ → ℝ → ℝ}
    {spectral : SpectralComponentsValue} {data : SpectralComponentsData}
    (H : FullSpectrumSpec regular exceptional s₁ s₂ c₁ c₂ spectral data)
    {Q P : ℕ} {m n : ℤ} {φ : ℝ → ℂ} {c : Option SpectralArithmeticComponent}
    (h : SpectralComponentInput Q P m n φ c)
    (hc : c ∉ spectralSupportedComponents Q P m n) (i : Fin 3) :
    spectral Q P m n φ c i = 0 := by
  cases c with
  | none => exact (hc (none_mem_spectralSupportedComponents Q P m n)).elim
  | some c =>
    apply H.discreteSupportVanishing Q P m n φ c i h
    intro hs
    exact hc (mem_spectralSupportedComponents_some.mpr
      ⟨mem_spectralAllComponents_some.mp h.2.2.2.2, hs⟩)

/-- Restrict any candidate group to the exact support without changing its sum. -/
theorem FullSpectrumSpec.spectralComponentSum_supported
    {regular : ℕ → ℝ → ℝ → ℂ} {exceptional : ℝ → ℂ} {s₁ s₂ c₁ c₂ : ℝ → ℝ → ℝ}
    {spectral : SpectralComponentsValue} {data : SpectralComponentsData}
    (H : FullSpectrumSpec regular exceptional s₁ s₂ c₁ c₂ spectral data)
    (Q P : ℕ) (m n : ℤ) (φ : ℝ → ℂ) (h : SpectralInput Q m n φ)
    (hP : 0 < P) (hcop : Nat.Coprime P Q) (hdiv : P ∣ m.natAbs)
    (candidates : Finset (Option SpectralArithmeticComponent))
    (hsubset : candidates ⊆ spectralAllComponents Q P) (i : Fin 3) :
    (∑ c ∈ candidates, spectral Q P m n φ c i) =
      ∑ c ∈ candidates.filter (· ∈ spectralSupportedComponents Q P m n), spectral Q P m n φ c i := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro c hc hout
  exact H.spectralSummand_eq_zero_of_not_mem_supported ⟨h,hP,hcop,hdiv,hsubset hc⟩
    (fun hs => hout (Finset.mem_filter.mpr ⟨hc,hs⟩)) i

/-- Inverse Kuznetsov can be restricted to components supported by the indices. -/
theorem FullSpectrumSpec.inverseKuznetsov_supported
    {regular : ℕ → ℝ → ℝ → ℂ} {exceptional : ℝ → ℂ} {s₁ s₂ c₁ c₂ : ℝ → ℝ → ℝ}
    {spectral : SpectralComponentsValue} {data : SpectralComponentsData}
    (H : FullSpectrumSpec regular exceptional s₁ s₂ c₁ c₂ spectral data)
    (Q P : ℕ) (m n : ℤ) (φ : ℝ → ℂ) (h : SpectralInput Q m n φ)
    (hP : 0 < P) (hcop : Nat.Coprime P Q) (hdiv : P ∣ m.natAbs) :
    kuzGeometric Q m n φ =
      ∑ c ∈ spectralSupportedComponents Q P m n, ∑ i : Fin 3, spectral Q P m n φ c i := by
  rw [H.inverseKuznetsov Q P m n φ h hP hcop hdiv]
  symm
  apply Finset.sum_subset (spectralSupportedComponents_subset Q P m n)
  intro c hc hout
  exact Finset.sum_eq_zero (fun i _ =>
    H.spectralSummand_eq_zero_of_not_mem_supported ⟨h,hP,hcop,hdiv,hc⟩ hout i)

private theorem spectralSieveProduct {U D₁ D₂ S a b : ℝ}
    (hU : 1 ≤ U) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hS : 0 ≤ S)
    (ha : a ≤ S * (U ^ 2 + D₁)) (hb : b ≤ S * (U ^ 2 + D₂)) :
    Real.sqrt a * Real.sqrt b ≤
      S * Real.sqrt (1 + D₁) * (U ^ 2 + U * Real.sqrt D₂) := by
  calc
    _ ≤ Real.sqrt (S * (U ^ 2 + D₁)) * Real.sqrt (S * (U ^ 2 + D₂)) :=
      mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = S * (Real.sqrt (U ^ 2 + D₁) * Real.sqrt (U ^ 2 + D₂)) := by
      rw [Real.sqrt_mul hS, Real.sqrt_mul hS]
      calc
        _ = (Real.sqrt S)^2 * (Real.sqrt (U ^ 2 + D₁) * Real.sqrt (U ^ 2 + D₂)) := by ring
        _ = _ := by rw [Real.sq_sqrt hS]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (constantOneSieveSplit hU hD₁ hD₂) hS

private theorem discreteLayerMajorant (regular : ℕ → ℝ → ℝ → ℂ) (s₁ s₂ : ℝ → ℝ → ℝ)
    (d : SpectralLocalData) (B : ℕ) {U S M F : ℝ}
    (hU : 1 ≤ U) (hZ : 0 < d.z) (hD₁ : 0 ≤ d.D₁) (hD₂ : 0 ≤ d.D₂)
    (hS : 0 ≤ S) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hs₁ : s₁ U d.D₁ ≤ S * (U^2+d.D₁)) (hs₂ : s₂ U d.D₂ ≤ S * (U^2+d.D₂))
    (hK : ‖regular B d.Y U‖ ≤ M / d.z * F) :
    discreteLayer regular s₁ s₂ d B U ≤
      (M*S*Real.sqrt (1+d.D₁)/d.z) *
        (U^(2+d.eps)*F + Real.sqrt d.D₂*(U^(1+d.eps)*F)) := by
  have h₀ : 0 ≤ U := by linarith
  have hp₂ : U ^ d.eps * U ^ (2 : ℕ) = U ^ (2+d.eps) := by
    rw [← Real.rpow_ofNat, ← Real.rpow_add (by linarith : 0 < U), add_comm]
  have hp₁ : U ^ d.eps * U = U ^ (1+d.eps) := by
    rw [show U ^ d.eps * U = U ^ d.eps * U ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add (by linarith : 0 < U), add_comm]
  have hb : 0 ≤ M / d.z * F := by positivity
  unfold discreteLayer
  calc
    _ ≤ (U ^ d.eps * (M / d.z * F)) *
        (S * Real.sqrt (1+d.D₁) * (U^2+U*Real.sqrt d.D₂)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg h₀ _))
        (spectralSieveProduct hU hD₁ hD₂ hS hs₁ hs₂) (by positivity)
        (mul_nonneg (Real.rpow_nonneg h₀ _) hb)
    _ = _ := by rw [← hp₁, ← hp₂]; ring

/-- The regular branch receives the two distinct dyadic scale factors of
Paper 21 (5.16). The claimed branch value is controlled through the actual
spectral kernel, dilation weight, and both sieve squares. -/
theorem regularSpectrumSplit {regular : ℕ → ℝ → ℝ → ℂ} {exceptional : ℝ → ℂ}
    {s₁ s₂ c₁ c₂ : ℝ → ℝ → ℝ} {spectral : SpectralComponentsValue}
    {data : SpectralComponentsData}
    (H : FullSpectrumSpec regular exceptional s₁ s₂ c₁ c₂ spectral data) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q P m n φ c, SpectralComponentInput Q P m n φ c →
      let d := data Q P m n φ c
      Summable (fun i : ℕ => discreteLayer regular s₁ s₂ d 4 (d.upper i)) ∧
      ‖spectral Q P m n φ c 0‖ ≤ C *
        (spectralDensityCost d Q φ + spectralDiagonalCost d Q φ) := by
  obtain ⟨K₀,hK₀,hKlow⟩ := H.regularKernel 0 (Or.inl rfl)
  obtain ⟨K₄,hK₄,hKhigh⟩ := H.regularKernel 4 (Or.inr rfl)
  obtain ⟨S,hS,hSieve⟩ := H.sieveSquares
  obtain ⟨L,hL,hLift⟩ := H.oldformLift
  let K := max K₀ K₄
  have hK : 0 < K := hK₀.trans_le (le_max_left _ _)
  refine ⟨3 * L * K * S, by positivity, ?_⟩
  intro Q P m n φ c hinput
  let d := data Q P m n φ c
  obtain ⟨hY,_,hε,hD₁,hD₂,_,_,hP,hQ₀,_,_,hr,hdiv,hu,hv,hla,hlb,_⟩ :=
    H.localDataValid Q P m n φ c hinput
  have hN := spectralTestNorm_nonneg φ
  have hZ : 0 < d.z := by unfold SpectralLocalData.z; positivity
  have hZ₁ : 1 ≤ d.z := by unfold SpectralLocalData.z; linarith
  let M := K * (1+|Real.log d.Y|)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let A := M*S*Real.sqrt (1+d.D₁)/d.z
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hU (i : ℕ) : 1 ≤ d.upper i := by
    calc
      1 ≤ d.z := hZ₁
      _ ≤ d.upper i := by
        unfold SpectralLocalData.upper
        exact le_mul_of_one_le_right hZ.le (one_le_pow₀ (by norm_num))
  have hlowK : ‖regular 0 d.Y d.z‖ ≤ M/d.z*1 := by
    have hbound := hKlow d.Y d.z hY hZ₁
    simp only [pow_zero, min_self, mul_one] at hbound
    have hfac : 0 ≤ (1+|Real.log d.Y|)/d.z := by positivity
    unfold SpectralLocalData.z at hZ ⊢
    dsimp only [M]
    rw [mul_one, mul_div_assoc]
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left K₀ K₄) hfac)
  have hhighK (i : ℕ) : ‖regular 4 d.Y (d.upper i)‖ ≤
      M/d.z * (d.z/d.upper i)^(4 : ℕ) := by
    have hbound := hKhigh d.Y (d.upper i) hY (hU i)
    have hf : 0 ≤ (d.z/d.upper i)^(4 : ℕ) := by positivity
    have hfac : 0 ≤ (1+|Real.log d.Y|)/d.z := by positivity
    have h1 : min 1 ((d.z / d.upper i)^(4 : ℕ)) ≤
        (d.z / d.upper i)^(4 : ℕ) := min_le_right _ _
    refine hbound.trans ?_
    dsimp only [M]
    rw [mul_div_assoc]
    apply mul_le_mul _ h1 (by positivity) (mul_nonneg hK.le hfac)
    exact mul_le_mul_of_nonneg_right (le_max_right K₀ K₄) hfac
  have hs₀ := hSieve d.z d.D₁ d.D₂ hZ₁ hD₁ hD₂
  have hlow : discreteLayer regular s₁ s₂ d 0 d.z ≤
      A * (d.z^(2+d.eps)+Real.sqrt d.D₂*d.z^(1+d.eps)) := by
    simpa only [mul_one] using discreteLayerMajorant regular s₁ s₂ d 0 hZ₁ hZ hD₁ hD₂
      hS.le hM zero_le_one hs₀.2.1 hs₀.2.2.2 hlowK
  let f (i : ℕ) := discreteLayer regular s₁ s₂ d 4 (d.upper i)
  let f₂ := dyadicUpperLayer d.z (2 + d.eps)
  let f₁ := dyadicUpperLayer d.z (1 + d.eps)
  have hhi (i : ℕ) : f i ≤ A * (f₂ i + Real.sqrt d.D₂ * f₁ i) := by
    have hs := hSieve (d.upper i) d.D₁ d.D₂ (hU i) hD₁ hD₂
    exact discreteLayerMajorant regular s₁ s₂ d 4 (hU i) hZ hD₁ hD₂ hS.le hM
      (by positivity) hs.2.1 hs.2.2.2 (hhighK i)
  obtain ⟨hs₂,hsum₂⟩ := dyadicLayerSummationInfinite (p := 2) hZ le_rfl hε
  obtain ⟨hs₁,hsum₁⟩ := dyadicLayerSummationInfinite (p := 1) hZ (by norm_num) hε
  have hsMix : Summable (fun i => f₂ i + Real.sqrt d.D₂ * f₁ i) :=
    hs₂.add (hs₁.mul_left _)
  have hf₀ (i : ℕ) : 0 ≤ f i := by
    unfold f discreteLayer
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hU i)) _)
      (norm_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hsF : Summable f := Summable.of_nonneg_of_le hf₀ hhi (hsMix.mul_left A)
  have hhiSum := hsF.tsum_le_tsum hhi (hsMix.mul_left A)
  rw [tsum_mul_left, hs₂.tsum_add (hs₁.mul_left _), tsum_mul_left] at hhiSum
  have hsum : discreteLayer regular s₁ s₂ d 0 d.z + ∑' i : ℕ, f i ≤
      3*M*S*Real.sqrt (1+d.D₁)*(d.z^(1+d.eps)+Real.sqrt d.D₂*d.z^d.eps) := by
    refine (add_le_add hlow hhiSum).trans ?_
    have hA' : 0 ≤ M*S*Real.sqrt (1+d.D₁) := by positivity
    have ha₂ := mul_le_mul_of_nonneg_left hsum₂ hA'
    have ha₁ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum₁ hA') (Real.sqrt_nonneg d.D₂)
    simp only [sub_self, show (2 : ℝ)-1 = 1 by norm_num, zero_add] at ha₂ ha₁
    have halg : A * (d.z^(2+d.eps) + Real.sqrt d.D₂*d.z^(1+d.eps)) +
        A * ((∑' i : ℕ, f₂ i) + Real.sqrt d.D₂*(∑' i : ℕ, f₁ i)) =
        M*S*Real.sqrt (1+d.D₁)*((d.z^(2+d.eps)+(∑' i : ℕ, f₂ i))/d.z) +
        Real.sqrt d.D₂*(M*S*Real.sqrt (1+d.D₁)*
          ((d.z^(1+d.eps)+(∑' i : ℕ, f₁ i))/d.z)) := by dsimp only [A]; ring
    rw [halg]
    exact (add_le_add ha₂ ha₁).trans_eq (by ring)
  have hFnonneg : 0 ≤ discreteLayer regular s₁ s₂ d 0 d.z + ∑' i : ℕ, f i :=
    add_nonneg (by unfold discreteLayer; positivity) (tsum_nonneg hf₀)
  have hlift := hLift d.P d.Q₀ Q d.u₀ d.v₀ d.heckeDivisor hP hQ₀ hinput.1.1 hr hdiv hu hv
    d.leftLift d.rightLift hla hlb
  change d.liftNorm Q ≤ _ at hlift
  refine ⟨hsF, (H.regularBranch Q P m n φ c hinput).trans ?_⟩
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hlift hN) hsum hFnonneg
    (by positivity)).trans_eq ?_
  dsimp only [M, spectralDensityCost, spectralDiagonalCost]
  ring

/-- A zero family of Bessel kernels forces the whole inverse trace to vanish. -/
theorem zeroSpectrumKernelsForceGeometricZero {regular : ℕ → ℝ → ℝ → ℂ}
    {exceptional : ℝ → ℂ} {s₁ s₂ c₁ c₂ : ℝ → ℝ → ℝ}
    {spectral : SpectralComponentsValue} {data : SpectralComponentsData}
    (H : FullSpectrumSpec regular exceptional s₁ s₂ c₁ c₂ spectral data)
    (hReg : ∀ B Y U, regular B Y U = 0) (hExc : ∀ Y, exceptional Y = 0)
    {Q P : ℕ} {m n : ℤ} {φ : ℝ → ℂ} (h : SpectralInput Q m n φ)
    (hP : 0 < P) (hcop : Nat.Coprime P Q) (hdiv : P ∣ m.natAbs) : kuzGeometric Q m n φ = 0 := by
  rw [H.inverseKuznetsov Q P m n φ h hP hcop hdiv]
  apply Finset.sum_eq_zero
  intro c hc
  have hinput : SpectralComponentInput Q P m n φ c := ⟨h,hP,hcop,hdiv,hc⟩
  have h0 : spectral Q P m n φ c 0 = 0 := by
    have hb := H.regularBranch Q P m n φ c hinput
    simp only [discreteLayer, hReg, norm_zero, mul_zero, zero_mul, tsum_zero, add_zero] at hb
    exact norm_le_zero_iff.mp hb
  have h1 : spectral Q P m n φ c 1 = 0 := by
    have hb := H.exceptionalBranch Q P m n φ c hinput
    simp only [spectralExceptionalCost, hExc, norm_zero, mul_zero, zero_mul] at hb
    exact norm_le_zero_iff.mp hb
  have h2 : spectral Q P m n φ c 2 = 0 := by
    have hb := (H.continuousBranch Q P m n φ c hinput).2
    simp only [spectralContinuousCost, continuousLayer, hReg, norm_zero,
      mul_zero, zero_mul, tsum_zero, add_zero] at hb
    exact norm_le_zero_iff.mp hb
  apply Finset.sum_eq_zero
  intro i _
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- An individual lift with admissible dilation divisors never amplifies its
coefficient beyond one. -/
theorem SpectralLocalData.liftNorm_le_one {d : SpectralLocalData} {Q : ℕ}
    {m n : ℤ} {φ : ℝ → ℂ} (hQ : 0 < Q) (hd : d.Valid Q m n φ) :
    d.liftNorm Q ≤ 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,hQ₀,_,_,_,hdiv,hu,hv,ha,hb,_⟩ := hd
  have hQuot : 0 < Q / d.Q₀ := Nat.div_pos (Nat.le_of_dvd hQ hdiv) hQ₀
  have hu₁ : (d.u₀ : ℝ) ≤ ((Q / d.Q₀ : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hQuot hu
  have hv₁ : (d.v₀ : ℝ) ≤ ((Q / d.Q₀ : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hQuot hv
  have hQ₀R : 0 < (d.Q₀ : ℝ) := by exact_mod_cast hQ₀
  have hQR : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hcast : ((Q / d.Q₀ : ℕ) : ℝ) = (Q : ℝ) / d.Q₀ := by
    apply (eq_div_iff hQ₀R.ne').2
    exact_mod_cast Nat.div_mul_cancel hdiv
  rw [hcast] at hu₁ hv₁
  have hR : 0 ≤ (Q : ℝ) / d.Q₀ := by positivity
  have hfirst : ‖d.leftLift‖ ≤ Real.sqrt ((Q : ℝ)/d.Q₀) :=
    ha.trans (Real.sqrt_le_sqrt hu₁)
  have hsecond : ‖d.rightLift‖ ≤ Real.sqrt ((Q : ℝ)/d.Q₀) :=
    hb.trans (Real.sqrt_le_sqrt hv₁)
  unfold SpectralLocalData.liftNorm
  rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, mul_assoc]
  calc
    _ ≤ ((d.Q₀ : ℝ)/Q) * (Real.sqrt ((Q : ℝ)/d.Q₀) * Real.sqrt ((Q : ℝ)/d.Q₀)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hfirst hsecond (norm_nonneg _)
        (Real.sqrt_nonneg _)) (by positivity)
    _ = _ := by
      rw [← sq, Real.sq_sqrt hR]
      field_simp [hQ₀R.ne', hQR.ne']

/-- Unit exceptional and sieve kernels have a fixed singleton bound.
The witness cannot rescale the exceptional branch by a free sequence norm. -/
theorem exceptionalBranchAbsorbsNoGeometric {regular : ℕ → ℝ → ℝ → ℂ}
    {exceptional : ℝ → ℂ} {s₁ s₂ c₁ c₂ : ℝ → ℝ → ℝ}
    {spectral : SpectralComponentsValue} {data : SpectralComponentsData}
    (H : FullSpectrumSpec regular exceptional s₁ s₂ c₁ c₂ spectral data)
    (hExc : ∀ Y, exceptional Y = 1)
    (h₁ : ∀ D, s₁ 1 D = 1) (h₂ : ∀ D, s₂ 1 D = 1)
    {Q P : ℕ} {m n : ℤ} {φ : ℝ → ℂ} {c : Option SpectralArithmeticComponent}
    (h : SpectralComponentInput Q P m n φ c) :
    ‖spectral Q P m n φ c 1‖ ≤ spectralTestNorm φ := by
  have hb := H.exceptionalBranch Q P m n φ c h
  simp only [spectralExceptionalCost, hExc, h₁, h₂, norm_one, Real.sqrt_one, mul_one] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_right
    (SpectralLocalData.liftNorm_le_one h.1.1 (H.localDataValid Q P m n φ c h)) (spectralTestNorm_nonneg φ)).trans_eq
      (one_mul _))

/-- The inverse trace is bounded by the sum of the component majorants. -/
theorem spectralAggregateBound {regular : ℕ → ℝ → ℝ → ℂ} {exceptional : ℝ → ℂ}
    {s₁ s₂ c₁ c₂ : ℝ → ℝ → ℝ} {spectral : SpectralComponentsValue} {data : SpectralComponentsData}
    (H : FullSpectrumSpec regular exceptional s₁ s₂ c₁ c₂ spectral data) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q P m n φ, SpectralInput Q m n φ → 0 < P → Nat.Coprime P Q → P ∣ m.natAbs →
      ‖kuzGeometric Q m n φ‖ ≤ ∑ c ∈ spectralAllComponents Q P,
        let d := data Q P m n φ c
        C * (spectralDensityCost d Q φ + spectralDiagonalCost d Q φ) +
          spectralExceptionalCost exceptional s₁ s₂ d Q φ +
          spectralContinuousCost regular c₁ c₂ d Q φ := by
  obtain ⟨C,hC,hr⟩ := regularSpectrumSplit H
  refine ⟨C,hC,?_⟩
  intro Q P m n φ h hP hcop hdiv
  rw [H.inverseKuznetsov Q P m n φ h hP hcop hdiv]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
  have hinput : SpectralComponentInput Q P m n φ c := ⟨h,hP,hcop,hdiv,hc⟩
  have hb₀ := (hr Q P m n φ c hinput).2
  have hb₁ := H.exceptionalBranch Q P m n φ c hinput
  have hb₂ := (H.continuousBranch Q P m n φ c hinput).2
  refine (norm_sum_le _ _).trans ?_
  rw [Fin.sum_univ_three]
  exact add_le_add (add_le_add hb₀ hb₁) hb₂

def shiftMomentKernel (p : Fin 2) (M₁ M₂ : Mollifier) (q : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  if z = 0 then moment p M₁ M₂ q t
  else shiftedMoment p M₁ M₂ q (z+(t : ℂ)*Complex.I) (z-(t : ℂ)*Complex.I)

def shiftMainKernel (p : Fin 2) (M₁ M₂ : Mollifier) (q : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  if z = 0 then combinedMainTerm p M₁ M₂ q t
  else unmergedMainTerm p M₁ M₂ q (z+(t : ℂ)*Complex.I) (z-(t : ℂ)*Complex.I)

def complexScaledWindow (W : ℕ → ℂ → ℂ) (τ : ℕ → ℝ) (q : ℕ) (t : ℂ) : ℂ :=
  ((τ q)⁻¹ : ℝ) * W q (t/(τ q : ℝ))

def heightErrorIntegrand (p : Fin 2) (M₁ M₂ : Mollifier) (W : ℕ → ℂ → ℂ)
    (τ : ℕ → ℝ) (q : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  entireWeight W τ q t * (shiftMomentKernel p M₁ M₂ q z t -
    shiftMainKernel p M₁ M₂ q z t)

def shiftedHeightError (p : Fin 2) (M₁ M₂ : Mollifier) (W : ℕ → ℂ → ℂ) (τ : ℕ → ℝ)
    (q : ℕ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, entireWeight W τ q t * (shiftMomentKernel p M₁ M₂ q z t -
    shiftMainKernel p M₁ M₂ q z t)

theorem shiftedHeightError_at_zero (p : Fin 2) (M₁ M₂ : Mollifier) (W : ℕ → ℂ → ℂ)
    (τ : ℕ → ℝ) (q : ℕ) :
    shiftedHeightError p M₁ M₂ W τ q 0 = heightError p M₁ M₂ (fun q u => W q u) τ q := by
  simp [shiftedHeightError, shiftMomentKernel, shiftMainKernel, entireWeight, heightError]

/-- A denominator block uses four components. Its spectral component keeps
a single signed trace and uses all three raw spectral budget rows. -/
inductive HardBranch where
  | typeINonzero
  | typeIZero
  | typeIIElementary
  | spectrum (raw : RawSpectralBox)
  | denominator
  | numeratorWeil
  | numeratorRamanujan
  | fourthMoment

def HardBranch.index : HardBranch → Fin 9
  | .typeINonzero => 0
  | .typeIZero => 1
  | .typeIIElementary => 2
  | .spectrum _ | .denominator => 3
  | .numeratorWeil => 6
  | .numeratorRamanujan => 7
  | .fourthMoment => 8

structure HardBlockGeometry where
  box : ResidualBox
  branch : HardBranch
  scales : DyadicScales
  gcd : ℕ
  frequencyLength : ℝ
  shortFactorLength : ℝ

/-- Change the selected component, keeping all physical block scales. -/
def HardBlockGeometry.withBranch (G : HardBlockGeometry) (branch : HardBranch) : HardBlockGeometry :=
  { G with branch }

/-- The residual coordinates mean the logarithms of the actual dyadic lengths.
The ratio in the phase below is taken from this same record. -/
structure HardBlockGeometry.ScaleIdentity (G : HardBlockGeometry) (q : ℕ) : Prop where
  positiveA : 0 < G.scales.A
  positiveB : 0 < G.scales.B
  positiveM : 0 < G.scales.M
  positiveN : 0 < G.scales.N
  positiveGcd : 0 < G.gcd
  frequencyAtLeastOne : 1 ≤ G.frequencyLength
  shortFactorAtLeastOne : 1 ≤ G.shortFactorLength
  aScale : G.box.a = Real.log G.scales.A / ell q
  bScale : G.box.b = Real.log G.scales.B / ell q
  ratioScale : G.box.r = Real.log (G.scales.N / G.scales.M) / ell q
  gcdScale : G.box.dd = Real.log (G.gcd : ℝ) / ell q
  frequencyScale : G.box.j = Real.log G.frequencyLength / ell q
  shortFactorScale : G.box.t = Real.log G.shortFactorLength / ell q

/-- The reduced denominator cutoff is tied to the dyadic scale by the
actual logarithmic coordinates. -/
theorem HardBlockGeometry.reducedDenominator_eq_rpow {G : HardBlockGeometry} {q : ℕ}
    (h : G.ScaleIdentity q) (hq : 1 < q) :
    G.scales.B / (G.gcd : ℝ) = (q : ℝ)^G.box.b' := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have hq₀ : 0 < (q : ℝ) := zero_lt_one.trans hq'
  have hd : 0 < (G.gcd : ℝ) := by exact_mod_cast h.positiveGcd
  have hlog : Real.log (q : ℝ) ≠ 0 := (Real.log_pos hq').ne'
  rw [Real.rpow_def_of_pos hq₀, ResidualBox.b', h.bScale, h.gcdScale]
  have he : Real.log (q : ℝ) *
      (Real.log G.scales.B / ell q - Real.log (G.gcd : ℝ) / ell q) =
        Real.log (G.scales.B / (G.gcd : ℝ)) := by
    rw [Real.log_div h.positiveB.ne' hd.ne']
    unfold ell
    field_simp [hlog]
  rw [he, Real.exp_log (div_pos h.positiveB hd)]

/-- The fixed margin `3*t₀ ≤ b' - 3/44` absorbs the lower dyadic
comparison constant. This controls the actual integer line denominator. -/
theorem HardBlockGeometry.denominatorCube_lt {G : HardBlockGeometry} {q v : ℕ}
    (hScales : G.ScaleIdentity q) (hq : 1 < q)
    (hqa : 2 < (q : ℝ)^(3 / 44 : ℝ)) (hv : G.scales.B / G.gcd / 2 ≤ (v : ℝ)) :
    ⌊(q : ℝ)^G.box.t0⌋₊ ^ 3 < v := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have hq₀ : 0 < (q : ℝ) := zero_lt_one.trans hq'
  have ht : G.box.t0 * 3 ≤ G.box.b' - 3 / 44 := by
    have ht' : min (G.box.b' / 3) ((1 - 2 * G.box.a' + G.box.b') / 3) ≤ G.box.b' / 3 :=
      min_le_left _ _
    unfold ResidualBox.t0
    linarith
  have hfloor : (⌊(q : ℝ)^G.box.t0⌋₊ : ℝ) ≤ (q : ℝ)^G.box.t0 :=
    Nat.floor_le (by positivity)
  have hreal : (⌊(q : ℝ)^G.box.t0⌋₊ : ℝ)^3 < (v : ℝ) := calc
    _ ≤ ((q : ℝ)^G.box.t0)^3 := pow_le_pow_left₀ (by positivity) hfloor 3
    _ = (q : ℝ)^(G.box.t0 * 3) := by
      simpa only [Nat.cast_ofNat] using (Real.rpow_mul_natCast hq₀.le G.box.t0 3).symm
    _ ≤ (q : ℝ)^(G.box.b' - 3 / 44) := Real.rpow_le_rpow_of_exponent_le hq'.le ht
    _ < (q : ℝ)^G.box.b' / 2 := by
      rw [Real.rpow_sub hq₀]
      exact div_lt_div_of_pos_left (by positivity) (by norm_num) hqa
    _ = G.scales.B / G.gcd / 2 := by rw [HardBlockGeometry.reducedDenominator_eq_rpow hScales hq]
    _ ≤ v := hv
  exact_mod_cast hreal

/-- The raw parameters are the ones attached to the same residual block. -/
structure SpectralBlockGeometry (B : ResidualBox) (R : RawSpectralBox)
    (lam χ δ : ℝ) : Prop where
  residual : ResidualHyp B lam χ δ
  raw : RawSpectralAdmissible R χ
  reducedA : R.a = B.a'
  reducedB : R.b = B.b'
  frequency : R.j = B.j
  shortFactor : R.t = B.t
  shortLower : B.t0 ≤ B.t
  shortRange : B.t ≤ B.b' / 2

def HardBlockGeometry.BranchValid (G : HardBlockGeometry) (lam χ δ : ℝ) : Prop :=
  match G.branch with
  | .typeINonzero | .typeIZero => ResidualHyp G.box lam χ δ
  | .typeIIElementary => ResidualHyp G.box lam χ δ ∧
    G.box.t0 ≤ G.box.t ∧ G.box.t ≤ G.box.b' / 2
  | .spectrum R => SpectralBlockGeometry G.box R lam χ δ
  | .denominator => ResidualHyp G.box lam χ δ
  | .numeratorWeil | .numeratorRamanujan => True
  | .fourthMoment => G.box.k < 9 / 17 ∨ G.box.e + lam < G.box.E

structure HardBlockGeometry.Valid (G : HardBlockGeometry) (q : ℕ) (k lam χ δ : ℝ) : Prop where
  modulus : 5 ≤ q
  length : G.box.k = k
  xNonneg : 0 ≤ G.box.x
  yNonneg : 0 ≤ G.box.y
  numeratorRange : 1 - G.box.k - δ ≤ G.box.a
  actualScales : G.ScaleIdentity q
  branchValid : G.BranchValid lam χ δ

/-- The two Type I bounds use the physical denominator block. -/
theorem hardDenominatorTypeIValid {G : HardBlockGeometry} {q : ℕ} {k lam χ δ : ℝ}
    (hG : G.Valid q k lam χ δ) (hRoute : G.branch = .denominator) :
    (G.withBranch .typeINonzero).Valid q k lam χ δ ∧
      (G.withBranch .typeIZero).Valid q k lam χ δ := by
  have hR : ResidualHyp G.box lam χ δ := by
    simpa only [HardBlockGeometry.BranchValid, hRoute] using hG.branchValid
  have hScales (branch : HardBranch) : (G.withBranch branch).ScaleIdentity q := by
    obtain ⟨hA,hB,hM,hN,hd,hJ,hD,ha,hb,hr,hdd,hj,ht⟩ := hG.actualScales
    exact ⟨hA,hB,hM,hN,hd,hJ,hD,ha,hb,hr,hdd,hj,ht⟩
  exact ⟨⟨hG.modulus, hG.length, hG.xNonneg, hG.yNonneg, hG.numeratorRange,
      hScales _, hR⟩,
    ⟨hG.modulus, hG.length, hG.xNonneg, hG.yNonneg, hG.numeratorRange,
      hScales _, hR⟩⟩

/-- The exponent before first-Poisson normalization, with the three
real spectral majorants kept separate for the budget calculation. -/
inductive SpectralBudgetCase where
  | density
  | diagonal
  | continuous

def spectralBranchExponent (G : HardBlockGeometry) (R : RawSpectralBox)
    (branch : SpectralBudgetCase) (χ : ℝ) : ℝ :=
  match branch with
  | .density => R.densityRaw / 4
  | .diagonal => R.diagonalRaw / 4 + G.box.h / 4 + χ / 2
  | .continuous => R.continuousRaw / 4 + G.box.h / 4 + χ / 2

def spectralEnvelopeExponent (G : HardBlockGeometry) (R : RawSpectralBox) (χ : ℝ) : ℝ :=
  max (spectralBranchExponent G R .density χ)
    (max (spectralBranchExponent G R .diagonal χ) (spectralBranchExponent G R .continuous χ))

/-- The local exponent before applying the finite endpoint bounds. -/
def HardBlockGeometry.localExponent (G : HardBlockGeometry) (ρ χ : ℝ) : ℝ :=
  let B := G.box
  match G.branch with
  | .typeINonzero => B.typeI1 + χ / 2
  | .typeIZero => B.typeI0
  | .typeIIElementary => max B.typeII0 B.typeII1
  | .spectrum R => spectralEnvelopeExponent G R χ - B.h / 2 - |B.r| / 2
  | .denominator => max (B.typeI1 + χ / 2) B.typeI0
  | .numeratorWeil => numeratorWeil B ρ
  | .numeratorRamanujan => numeratorRamanujan B
  | .fourthMoment => adaptiveFourthMoment B ρ

/-- Fixed coefficient and moment windows for a dyadic hard block. Each
physical congruence line has its own integer coefficients and shift. -/
structure HardLineSources where
  count : ℕ
  line : ℕ → PoissonLineData
  coefficientLeft : ℝ → ℝ
  coefficientRight : ℝ → ℝ
  momentLeft : ℝ → ℝ
  momentRight : ℝ → ℝ
  reflected : Bool

def HardLineSources.shift (S : HardLineSources) (j : ℕ) : ℝ :=
  ((S.line j).residue : ℝ) / (S.line j).v

/-- The smooth AFE line kernel, before either mollifier coefficient. -/
def HardLineSources.afeKernel (S : HardLineSources) (p : Fin 2) (q : ℕ) (η ε : ℝ)
    (G : HardBlockGeometry) (z : ℂ) (j : ℕ) (t : ℂ) (x : ℝ) : ℂ :=
  let L := S.line j
  let m := L.m x
  let n := L.n x
  let w := if S.reflected then -z else z
  let parity : ℂ := if L.σ = 1 then 1 else (-1)^p.val
  if 0 < m ∧ 0 < n then
    parity * S.coefficientLeft ((L.aInt : ℝ)/G.scales.A) *
      S.coefficientRight ((L.bInt : ℝ)/G.scales.B) *
      S.momentLeft (m/G.scales.M) * S.momentRight (n/G.scales.N) *
      mellinWeight q p z t η (Real.pi*m*n/q) S.reflected *
      (((n/G.scales.N)/(m/G.scales.M) : ℝ) : ℂ)^((ε : ℂ)*Complex.I*t) /
      ((Real.sqrt L.aInt : ℂ) * (Real.sqrt L.bInt : ℂ) *
        (m : ℂ)^(1/2+w) * (n : ℂ)^(1/2+w))
  else 0

/-- The parity-weighted line with both original hard-cutoff coefficients. -/
def HardLineSources.profile (S : HardLineSources) (p : Fin 2) (M₁ M₂ : Mollifier)
    (q : ℕ) (η ε : ℝ) (G : HardBlockGeometry) (z : ℂ) (j : ℕ) (t : ℂ) (x : ℝ) : ℂ :=
  let L := S.line j
  (if ε = 1 then coefficient M₁ q L.aInt * star (coefficient M₂ q L.bInt)
   else coefficient M₁ q L.bInt * star (coefficient M₂ q L.aInt)) *
      S.afeKernel p q η ε G z j t x

/-- The denominator retains its sharp cutoff and its actual logarithmic
profile. Only the denominator's reduced Möbius factor and gcd mask are
removed. The common factor μ(d) is included with the numerator weight. -/
def HardLineSources.denominatorFreeProfile (S : HardLineSources) (p : Fin 2) (M₁ M₂ : Mollifier)
    (q : ℕ) (η ε : ℝ) (G : HardBlockGeometry) (z : ℂ) (j : ℕ) (t : ℂ) (x : ℝ) : ℂ :=
  let L := S.line j
  (ArithmeticFunction.moebius L.d : ℂ) *
    (if ε = 1 then coefficient M₁ q L.aInt * star (coefficientProfile M₂ q L.bInt)
     else coefficientProfile M₁ q L.bInt * star (coefficient M₂ q L.aInt)) *
      S.afeKernel p q η ε G z j t x

theorem hardLineProfile_denominatorFactor {S : HardLineSources} {p : Fin 2} {M₁ M₂ : Mollifier}
    {q j : ℕ} {η ε : ℝ} {G : HardBlockGeometry} {z t : ℂ} {x : ℝ}
    (hL : (S.line j).Valid q (S.shift j)) :
    S.profile p M₁ M₂ q η ε G z j t x =
      (if Nat.Coprime (S.line j).d (S.line j).v then
        (ArithmeticFunction.moebius (S.line j).v : ℂ) else 0) *
        S.denominatorFreeProfile p M₁ M₂ q η ε G z j t x := by
  let L := S.line j
  have hb : L.bInt = L.d * L.v := by
    rcases hL with ⟨_, _, _, _, _, _, _, _, hb, _⟩
    exact hb
  have hμ : (ArithmeticFunction.moebius L.bInt : ℂ) =
      (if Nat.Coprime L.d L.v then (ArithmeticFunction.moebius L.v : ℂ) else 0) *
        (ArithmeticFunction.moebius L.d : ℂ) := by
    rw [hb, moebiusDenominatorFactor]
    by_cases h : Nat.Coprime L.d L.v <;> simp [h, mul_comm]
  have hma : coefficient M₁ q L.bInt =
      (if Nat.Coprime L.d L.v then (ArithmeticFunction.moebius L.v : ℂ) else 0) *
        (ArithmeticFunction.moebius L.d : ℂ) * coefficientProfile M₁ q L.bInt := by
    rw [coefficient_eq_moebius_mul_profile, hμ]
  have hmb : star (coefficient M₂ q L.bInt) =
      (if Nat.Coprime L.d L.v then (ArithmeticFunction.moebius L.v : ℂ) else 0) *
        (ArithmeticFunction.moebius L.d : ℂ) * star (coefficientProfile M₂ q L.bInt) := by
    rw [coefficient_eq_moebius_mul_profile, hμ]
    by_cases h : Nat.Coprime L.d L.v
    · rw [ite_eq_left h]
      simp
    · rw [ite_eq_right h]
      simp
  unfold HardLineSources.profile HardLineSources.denominatorFreeProfile
  change (if ε = 1 then coefficient M₁ q L.aInt * star (coefficient M₂ q L.bInt)
    else coefficient M₁ q L.bInt * star (coefficient M₂ q L.aInt)) * _ =
      (if Nat.Coprime L.d L.v then (ArithmeticFunction.moebius L.v : ℂ) else 0) *
      ((ArithmeticFunction.moebius L.d : ℂ) *
        (if ε = 1 then coefficient M₁ q L.aInt * star (coefficientProfile M₂ q L.bInt)
         else coefficientProfile M₁ q L.bInt * star (coefficient M₂ q L.aInt)) * _)
  by_cases he : ε = 1
  · rw [ite_eq_left he, ite_eq_left he, hmb]
    ring
  · rw [ite_eq_right he, ite_eq_right he, hma]
    ring

/-- The single-short term of the denominator identity (4.3). -/
def denominatorSingleShortCoeff (R d v : ℕ) : ℤ :=
  if Nat.Coprime d v then 2 * denominatorShort R v else 0

/-- The Type I denominator coefficient with the expanded coprimality mask. -/
def denominatorTypeICoeff (R d v : ℕ) : ℤ :=
  ∑ fm ∈ v.divisorsAntidiagonal, ∑ e ∈ d.divisors,
    if e ∣ fm.2 then typeIDivisorWeight R d fm.1 e else 0

/-- The Type II denominator coefficient before Cauchy–Schwarz. -/
def denominatorTypeIICoeff (R d v : ℕ) : ℤ :=
  ∑ fm ∈ v.divisorsAntidiagonal, ∑ i : Fin 4,
    typeIILongWeight R d i fm.2 * typeIIShortWeight R d i fm.1 fm.2

/-- The short length, long length and signed arithmetic channel are
kept together throughout the Type II partition. -/
abbrev TypeIIDyad := ℕ × ℕ × Fin 4

def typeIIDyadKey (f m : ℕ) (i : Fin 4) : TypeIIDyad := (f.log2, m.log2, i)

def typeIIFactorDyad (F : (ℕ × ℕ) × Fin 4) : TypeIIDyad :=
  typeIIDyadKey F.1.1 F.1.2 F.2

def denominatorTypeIIWeightAt (R d : ℕ) (F : (ℕ × ℕ) × Fin 4) : ℤ :=
  typeIILongWeight R d F.2 F.1.2 * typeIIShortWeight R d F.2 F.1.1 F.1.2

/-- A dyad is supported by a nonzero signed channel of an actual factorization. -/
def denominatorTypeIIActiveFactors (R d v : ℕ) : Finset ((ℕ × ℕ) × Fin 4) :=
  (v.divisorsAntidiagonal ×ˢ Finset.univ).filter fun F => denominatorTypeIIWeightAt R d F ≠ 0

theorem denominatorTypeIIActiveFactors_mem {R d v f m : ℕ} {i : Fin 4} :
    ((f,m),i) ∈ denominatorTypeIIActiveFactors R d v ↔
      f*m=v ∧ v≠0 ∧ typeIILongWeight R d i m * typeIIShortWeight R d i f m ≠ 0 := by
  simp [denominatorTypeIIActiveFactors, denominatorTypeIIWeightAt, Nat.mem_divisorsAntidiagonal,
    and_assoc]

theorem denominatorTypeIICoeff_eq_sum_active (R d v : ℕ) :
    denominatorTypeIICoeff R d v =
      ∑ F ∈ denominatorTypeIIActiveFactors R d v, denominatorTypeIIWeightAt R d F := by
  classical
  unfold denominatorTypeIICoeff denominatorTypeIIActiveFactors
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro fm _
  apply Finset.sum_congr rfl
  intro i _
  let w := denominatorTypeIIWeightAt R d (fm,i)
  change w = if w ≠ 0 then w else 0
  by_cases hw : w = 0 <;> simp [hw]

def denominatorTypeIIDyadCoeff (R d v : ℕ) (D : TypeIIDyad) : ℤ :=
  ∑ F ∈ (denominatorTypeIIActiveFactors R d v).filter (fun F => typeIIFactorDyad F = D),
    denominatorTypeIIWeightAt R d F

theorem denominatorTypeIICoeff_eq_sum_dyads {R d v : ℕ} {K : Finset TypeIIDyad}
    (h : ∀ F ∈ denominatorTypeIIActiveFactors R d v, typeIIFactorDyad F ∈ K) :
    denominatorTypeIICoeff R d v = ∑ D ∈ K, denominatorTypeIIDyadCoeff R d v D := by
  rw [denominatorTypeIICoeff_eq_sum_active]
  exact (Finset.sum_fiberwise_of_maps_to h _).symm

def HardLineSources.typeIIDyads (S : HardLineSources) (R : ℕ) : Finset TypeIIDyad :=
  (Finset.range S.count).biUnion fun j =>
    (denominatorTypeIIActiveFactors R (S.line j).d (S.line j).v).image typeIIFactorDyad

theorem HardLineSources.mem_typeIIDyads {S : HardLineSources} {R : ℕ} {D : TypeIIDyad} :
    D ∈ S.typeIIDyads R ↔ ∃ j ∈ Finset.range S.count, ∃ (f m : ℕ) (i : Fin 4),
      ((f,m),i) ∈ denominatorTypeIIActiveFactors R (S.line j).d (S.line j).v ∧
        typeIIDyadKey f m i = D := by
  simp only [HardLineSources.typeIIDyads, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨j,hj,⟨⟨f,m⟩,i⟩,hf,hk⟩
    exact ⟨j,hj,f,m,i,hf,hk⟩
  · rintro ⟨j,hj,f,m,i,hf,hk⟩
    exact ⟨j,hj,((f,m),i),hf,hk⟩

private theorem denominatorTypeIIPrimeWeightAtOne {f m : ℕ} (hp : f.Prime) (hle : f ≤ m) :
    typeIILongWeight 1 1 0 m * typeIIShortWeight 1 1 0 f m = 1 := by
  have hShort : denominatorShort 1 = (1 : ArithmeticFunction ℤ) := by
    ext n
    rcases n with _ | n
    · simp [denominatorShort, FareyGoldbach.N2QCoverageResidual.Exponents.moebiusBelow]
    rcases n with _ | n
    · simp [denominatorShort, FareyGoldbach.N2QCoverageResidual.Exponents.moebiusBelow]
    · rw [ArithmeticFunction.one_apply_ne (by omega)]
      exact denominatorShort_vanishes (by omega)
  let ζ : ArithmeticFunction ℤ := ↑ArithmeticFunction.zeta
  have hConv : (ArithmeticFunction.moebius - denominatorShort 1) * ζ = 1 - ζ := by
    rw [hShort, sub_mul, one_mul]
    rw [show ArithmeticFunction.moebius * ζ = 1 from ArithmeticFunction.moebius_mul_coe_zeta]
  have hm := hp.one_lt.trans_le hle
  have hLong : typeIILongWeight 1 1 0 m = -1 := by
    rw [typeIILongWeight, ite_eq_left (by simp : Nat.Coprime 1 m)]
    change ((ArithmeticFunction.moebius - denominatorShort 1) * ζ) m = -1
    rw [hConv]
    change (1 : ArithmeticFunction ℤ) m - ζ m = -1
    have hz : ζ m = 1 := by
      change (ArithmeticFunction.zeta m : ℤ) = 1
      rw [ArithmeticFunction.zeta_apply_ne (by omega : m ≠ 0), Nat.cast_one]
    rw [ArithmeticFunction.one_apply_ne (by omega), hz, zero_sub]
  have hPrime : typeIIShortWeight 1 1 0 f m = -1 := by
    have ha : denominatorTypeIIChannelActive 0 f m := by simpa [denominatorTypeIIChannelActive] using hle
    rw [typeIIShortWeight, ite_eq_left ⟨ha, by simp⟩]
    change ArithmeticFunction.moebius f - denominatorShort 1 f = -1
    rw [ArithmeticFunction.moebius_apply_prime hp, denominatorShort_vanishes hp.one_lt, sub_zero]
  rw [hLong, hPrime]
  norm_num

/-- One actual denominator contributes to two different factor dyads,
even with the same signed channel and cutoff. -/
theorem typeIITwoDyadsAtThirty :
    ((2,15),(0 : Fin 4)) ∈ denominatorTypeIIActiveFactors 1 1 30 ∧
    ((5,6),(0 : Fin 4)) ∈ denominatorTypeIIActiveFactors 1 1 30 ∧
    typeIIDyadKey 2 15 0 ≠ typeIIDyadKey 5 6 0 := by
  refine ⟨denominatorTypeIIActiveFactors_mem.mpr ⟨by decide, by decide, ?_⟩,
    denominatorTypeIIActiveFactors_mem.mpr ⟨by decide, by decide, ?_⟩, by decide⟩
  · rw [denominatorTypeIIPrimeWeightAtOne Nat.prime_two (by decide : 2 ≤ 15)]
    norm_num
  · rw [denominatorTypeIIPrimeWeightAtOne Nat.prime_five (by decide : 5 ≤ 6)]
    norm_num

/-- The two actual short factors, with long factor 23, belong to one
Type II dyad and both have a nonzero weight in channel zero. -/
theorem typeIISameDyadAtSeventeenNineteen :
    ((17,23),(0 : Fin 4)) ∈ denominatorTypeIIActiveFactors 1 1 (17*23) ∧
    ((19,23),(0 : Fin 4)) ∈ denominatorTypeIIActiveFactors 1 1 (19*23) ∧
    typeIIDyadKey 17 23 0 = typeIIDyadKey 19 23 0 := by
  refine ⟨denominatorTypeIIActiveFactors_mem.mpr ⟨rfl, by decide, ?_⟩,
    denominatorTypeIIActiveFactors_mem.mpr ⟨rfl, by decide, ?_⟩, by decide⟩
  · rw [denominatorTypeIIPrimeWeightAtOne (by decide : Nat.Prime 17) (by decide : 17 ≤ 23)]
    norm_num
  · rw [denominatorTypeIIPrimeWeightAtOne (by decide : Nat.Prime 19) (by decide : 19 ≤ 23)]
    norm_num

/-- All terms in (4.3), including the single-short term before localization. -/
def denominatorDecomposedCoefficient (R d v : ℕ) : ℤ :=
  denominatorSingleShortCoeff R d v + denominatorTypeICoeff R d v + denominatorTypeIICoeff R d v

theorem denominatorDecomposedCoefficient_eq_sum (R d v : ℕ) :
    denominatorDecomposedCoefficient R d v = denominatorSingleShortCoeff R d v +
      denominatorTypeICoeff R d v + denominatorTypeIICoeff R d v := rfl

theorem denominatorSingleShortCoeff_vanishes {R v : ℕ} (d : ℕ) (h : R < v) :
    denominatorSingleShortCoeff R d v = 0 := by
  simp [denominatorSingleShortCoeff, denominatorShort_vanishes h]

theorem denominatorDecomposedCoefficient_eq_add {R v : ℕ} (d : ℕ) (h : R < v) :
    denominatorDecomposedCoefficient R d v = denominatorTypeICoeff R d v +
      denominatorTypeIICoeff R d v := by
  rw [denominatorDecomposedCoefficient_eq_sum, denominatorSingleShortCoeff_vanishes d h, zero_add]

theorem denominatorDecomposedCoefficient_eq {R d v : ℕ} (hd : 0 < d) :
    denominatorDecomposedCoefficient R d v =
      if Nat.Coprime d v then ArithmeticFunction.moebius v else 0 := by
  have hsum : (∑ fm ∈ v.divisorsAntidiagonal, ∑ e ∈ d.divisors,
      if e ∣ fm.2 then typeIDivisorWeight R d fm.1 e else 0) =
      ∑ fm ∈ v.divisorsAntidiagonal,
        if Nat.Coprime d v then denominatorTypeIShort R fm.1 else 0 := by
    apply Finset.sum_congr rfl
    intro fm hfm
    have hf : fm.1 * fm.2 = v := (Nat.mem_divisorsAntidiagonal.mp hfm).1
    rw [← hf, denominatorTypeIMask R d fm.1 fm.2 hd]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hdf : Nat.Coprime d fm.1 <;> by_cases he : e ∣ fm.2 <;>
      simp [typeIDivisorWeight, hdf, he]
  have htypeII : (∑ fm ∈ v.divisorsAntidiagonal, ∑ i : Fin 4,
      typeIILongWeight R d i fm.2 * typeIIShortWeight R d i fm.1 fm.2) =
      ∑ fm ∈ v.divisorsAntidiagonal,
        if Nat.Coprime d v then denominatorTypeIIWeight R fm.1 fm.2 else 0 := by
    apply Finset.sum_congr rfl
    intro fm hfm
    rw [← denominatorTypeIIWeight_masked_channels, (Nat.mem_divisorsAntidiagonal.mp hfm).1]
  unfold denominatorDecomposedCoefficient denominatorSingleShortCoeff denominatorTypeICoeff
    denominatorTypeIICoeff
  rw [hsum, htypeII]
  by_cases h : Nat.Coprime d v
  · simpa only [ite_eq_left h] using (denominatorCoefficientSplit R v).symm
  · simp [h]

def HardLineSources.aggregatedSplitProfile (S : HardLineSources) (p : Fin 2)
    (M₁ M₂ : Mollifier) (q : ℕ) (η ε : ℝ) (G : HardBlockGeometry) (z : ℂ)
    (shift : ℝ) (t : ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range S.count,
    (denominatorDecomposedCoefficient ⌊(q : ℝ)^G.box.t0⌋₊ (S.line j).d (S.line j).v : ℂ) *
      S.denominatorFreeProfile p M₁ M₂ q η ε G z j t (x + S.shift j - shift)

def HardLineSources.aggregatedTypeIProfile (S : HardLineSources) (p : Fin 2)
    (M₁ M₂ : Mollifier) (q : ℕ) (η ε : ℝ) (G : HardBlockGeometry) (z : ℂ)
    (shift : ℝ) (t : ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range S.count,
    (denominatorTypeICoeff ⌊(q : ℝ)^G.box.t0⌋₊ (S.line j).d (S.line j).v : ℂ) *
      S.denominatorFreeProfile p M₁ M₂ q η ε G z j t (x + S.shift j - shift)

def HardLineSources.aggregatedTypeIIProfile (S : HardLineSources) (p : Fin 2)
    (M₁ M₂ : Mollifier) (q : ℕ) (η ε : ℝ) (G : HardBlockGeometry) (z : ℂ)
    (shift : ℝ) (t : ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range S.count,
    (denominatorTypeIICoeff ⌊(q : ℝ)^G.box.t0⌋₊ (S.line j).d (S.line j).v : ℂ) *
      S.denominatorFreeProfile p M₁ M₂ q η ε G z j t (x + S.shift j - shift)

def HardLineSources.aggregatedTypeIIDyadProfile (S : HardLineSources) (p : Fin 2)
    (M₁ M₂ : Mollifier) (q : ℕ) (η ε : ℝ) (G : HardBlockGeometry) (z : ℂ)
    (shift : ℝ) (D : TypeIIDyad) (t : ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range S.count,
    (denominatorTypeIIDyadCoeff ⌊(q : ℝ)^G.box.t0⌋₊ (S.line j).d (S.line j).v D : ℂ) *
      S.denominatorFreeProfile p M₁ M₂ q η ε G z j t (x + S.shift j - shift)

/-- The canonical dyad fibres partition the actual weighted Type II profile. -/
theorem HardLineSources.aggregatedTypeIIProfile_eq_sum_dyads (S : HardLineSources) (p : Fin 2)
    (M₁ M₂ : Mollifier) (q : ℕ) (η ε : ℝ) (G : HardBlockGeometry) (z : ℂ)
    (shift : ℝ) (t : ℂ) (x : ℝ) :
    S.aggregatedTypeIIProfile p M₁ M₂ q η ε G z shift t x =
      ∑ D ∈ S.typeIIDyads ⌊(q : ℝ)^G.box.t0⌋₊,
        S.aggregatedTypeIIDyadProfile p M₁ M₂ q η ε G z shift D t x := by
  unfold HardLineSources.aggregatedTypeIIProfile HardLineSources.aggregatedTypeIIDyadProfile
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have h : ∀ F ∈ denominatorTypeIIActiveFactors ⌊(q : ℝ)^G.box.t0⌋₊ (S.line j).d (S.line j).v,
      typeIIFactorDyad F ∈ S.typeIIDyads ⌊(q : ℝ)^G.box.t0⌋₊ := by
    rintro ⟨⟨f,m⟩,i⟩ hf
    exact HardLineSources.mem_typeIIDyads.mpr ⟨j,hj,f,m,i,hf,rfl⟩
  rw [denominatorTypeIICoeff_eq_sum_dyads h, Int.cast_sum, Finset.sum_mul]

theorem HardLineSources.aggregatedSplitProfile_eq_add {S : HardLineSources} {p : Fin 2}
    {M₁ M₂ : Mollifier} {q : ℕ} {η ε : ℝ} {G : HardBlockGeometry} {z : ℂ} {shift : ℝ}
    (hShort : ∀ j ∈ Finset.range S.count, ⌊(q : ℝ)^G.box.t0⌋₊ < (S.line j).v) :
    S.aggregatedSplitProfile p M₁ M₂ q η ε G z shift =
      fun t x => S.aggregatedTypeIProfile p M₁ M₂ q η ε G z shift t x +
        S.aggregatedTypeIIProfile p M₁ M₂ q η ε G z shift t x := by
  funext t x
  unfold HardLineSources.aggregatedSplitProfile HardLineSources.aggregatedTypeIProfile
    HardLineSources.aggregatedTypeIIProfile
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [denominatorDecomposedCoefficient_eq_add _ (hShort j hj), Int.cast_add, add_mul]

def HardLineSources.aggregatedProfile (S : HardLineSources) (p : Fin 2) (M₁ M₂ : Mollifier)
    (q : ℕ) (η ε : ℝ) (G : HardBlockGeometry) (z : ℂ) (shift : ℝ) (t : ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range S.count, S.profile p M₁ M₂ q η ε G z j t (x + S.shift j - shift)

/-- Solving the original integer congruence in the oriented moment variables
recovers the line used in the profile; the reduced displacement is counted
with its actual gcd. -/
theorem hardLineEquation {L : PoissonLineData} {q shift : ℝ}
    (hL : L.Valid q shift) (x : ℝ) :
    (L.aInt : ℝ)*L.m x - (L.σ : ℝ)*L.bInt*L.n x =
      q*(L.d : ℝ)*(L.displacement : ℝ) := by
  obtain ⟨_, hq, _, _, hv, _, _, ha, hb, _, hs, _⟩ := hL
  have hv' : (L.v : ℝ) ≠ 0 := by exact_mod_cast (show L.v ≠ 0 by omega)
  rw [← hq, ha, hb]
  rcases hs with h | h <;>
    simp only [PoissonLineData.m, PoissonLineData.n, h, Int.cast_one, Int.cast_neg, Nat.cast_mul] <;>
    field_simp [hv'] <;> ring

/-- Nonzero data from (4.13), with the two-frequency profile of (5.1)–(5.3).
The same pair supplies the level, numerator and long-modulus support. -/
structure SecondPoissonSpectralTerm where
  pair : TypeIIPairData
  channel : Fin 4
  longIndex : ℕ
  s : ℕ
  g : ℕ
  α : ℕ
  β : ℕ
  height : ℂ
  firstCutoff : ℕ
  firstPairsAt : ℕ → Finset ((ℕ × ℤ) × (ℕ × ℤ))
  difference : ℤ
  frequency : ℤ
  differenceScale : ℝ
  frequencyScale : ℝ
  modulusScale : ℝ
  shortProfile : ℝ → ℂ
  longProfile : ℝ → ℂ
  differenceCutoff : ℝ → ℂ
  frequencyCutoff : ℝ → ℂ
  ξ : ℝ
  ξ' : ℝ

structure SecondPoissonSpectralBlock where
  count : ℕ
  term : ℕ → SecondPoissonSpectralTerm

/-- The four divisibility parameters of an arithmetic spectral component
are bounded by the actual level and the Hecke numerator. -/
theorem spectralArithmeticComponent_le {Q P : ℕ} {c : SpectralArithmeticComponent}
    (hc : c ∈ spectralArithmeticComponents Q P) :
    c.Q₀ ≤ Q ∧ c.u₀ ≤ Q ∧ c.v₀ ≤ Q ∧ c.heckeDivisor ≤ P := by
  obtain ⟨hQ, hu, hv, hr⟩ := mem_spectralArithmeticComponents.mp hc
  have hQ' := Nat.mem_divisors.mp hQ
  have hu' := Nat.mem_divisors.mp hu
  have hv' := Nat.mem_divisors.mp hv
  have hr' := Nat.mem_divisors.mp hr
  exact ⟨Nat.le_of_dvd (Nat.pos_of_ne_zero hQ'.2) hQ'.1,
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hu'.2) hu'.1).trans (Nat.div_le_self _ _),
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hv'.2) hv'.1).trans (Nat.div_le_self _ _),
    Nat.le_of_dvd (Nat.pos_of_ne_zero hr'.2) hr'.1⟩

/-- Components with the same label occupy the same four half-open binary intervals. -/
theorem spectralArithmeticComponents_sameDyad {Q P Q' P' : ℕ}
    {c d : SpectralArithmeticComponent} (hc : c ∈ spectralArithmeticComponents Q P)
    (hd : d ∈ spectralArithmeticComponents Q' P') (hcd : c.dyad = d.dyad) :
    let bin (i : ℕ) := Set.Ico (2 ^ i) (2 ^ (i+1))
    (c.Q₀ ∈ bin c.dyad.1 ∧ d.Q₀ ∈ bin c.dyad.1) ∧
    (c.u₀ ∈ bin c.dyad.2.1 ∧ d.u₀ ∈ bin c.dyad.2.1) ∧
    (c.v₀ ∈ bin c.dyad.2.2.1 ∧ d.v₀ ∈ bin c.dyad.2.2.1) ∧
    (c.heckeDivisor ∈ bin c.dyad.2.2.2 ∧ d.heckeDivisor ∈ bin c.dyad.2.2.2) := by
  obtain ⟨hc₀,hcu,hcv,hcr⟩ := mem_spectralArithmeticComponents.mp hc
  obtain ⟨hd₀,hdu,hdv,hdr⟩ := mem_spectralArithmeticComponents.mp hd
  have hbin {n : ℕ} (h : 0 < n) : n ∈ Set.Ico (2 ^ n.log2) (2 ^ (n.log2+1)) :=
    ⟨Nat.log2_self_le h.ne', Nat.lt_log2_self⟩
  refine ⟨⟨hbin (Nat.pos_of_mem_divisors hc₀), ?_⟩,
    ⟨hbin (Nat.pos_of_mem_divisors hcu), ?_⟩, ⟨hbin (Nat.pos_of_mem_divisors hcv), ?_⟩,
    ⟨hbin (Nat.pos_of_mem_divisors hcr), ?_⟩⟩ <;>
    rw [hcd]
  · exact hbin (Nat.pos_of_mem_divisors hd₀)
  · exact hbin (Nat.pos_of_mem_divisors hdu)
  · exact hbin (Nat.pos_of_mem_divisors hdv)
  · exact hbin (Nat.pos_of_mem_divisors hdr)

/-- Group AddCommMonoid-valued contributions by the canonical label,
without dropping terms or adding a second copy of the continuous part. -/
theorem spectralComponentSum_byDyads {X : Type*} [AddCommMonoid X]
    (Q P : ℕ) (labels : Finset (Option SpectralArithmeticDyad))
    (hLabels : (spectralAllComponents Q P).image spectralComponentDyad ⊆ labels)
    (f : Option SpectralArithmeticComponent → X) :
    (∑ c ∈ spectralAllComponents Q P, f c) =
      ∑ tag ∈ labels, ∑ c ∈ spectralComponentIndices Q P tag, f c := by
  classical
  unfold spectralComponentIndices
  exact (Finset.sum_fiberwise_of_maps_to
    (fun c hc => hLabels (Finset.mem_image.mpr ⟨c,hc,rfl⟩)) f).symm

/-- Actual primitive-level and oldform labels of one retained term. -/
def SecondPoissonSpectralTerm.arithmeticDyads (D : SecondPoissonSpectralTerm) :
    Finset (Option SpectralArithmeticDyad) :=
  (spectralAllComponents D.pair.Q D.pair.P).image spectralComponentDyad

/-- All retained arithmetic labels in a spectral subdyad, with the
continuous label available also for the empty spectral block. -/
def SecondPoissonSpectralBlock.arithmeticDyads (S : SecondPoissonSpectralBlock) :
    Finset (Option SpectralArithmeticDyad) :=
  insert none ((Finset.range S.count).biUnion fun j => (S.term j).arithmeticDyads)

theorem SecondPoissonSpectralBlock.termArithmeticDyads_subset {S : SecondPoissonSpectralBlock}
    {j : ℕ} (hj : j ∈ Finset.range S.count) : (S.term j).arithmeticDyads ⊆ S.arithmeticDyads := by
  intro label hLabel
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, hj, hLabel⟩)

theorem SecondPoissonSpectralBlock.mem_arithmeticDyads {S : SecondPoissonSpectralBlock}
    {tag : Option SpectralArithmeticDyad} :
    tag ∈ S.arithmeticDyads ↔ tag = none ∨
      ∃ j ∈ Finset.range S.count, tag ∈ (S.term j).arithmeticDyads := by
  simp only [SecondPoissonSpectralBlock.arithmeticDyads, Finset.mem_insert, Finset.mem_biUnion]

/-- Dyadic labels of the discrete short factors, frequencies, and long modulus. -/
abbrev SpectralSubdyad := ℕ × ℕ × ℕ × ℕ × ℕ

def SecondPoissonSpectralTerm.spectralSubdyad (D : SecondPoissonSpectralTerm) : SpectralSubdyad :=
  (D.s.log2, D.g.log2, D.difference.natAbs.log2, D.frequency.natAbs.log2,
    (D.pair.Q * D.longIndex).log2)

theorem spectralSubdyad_natInterval {v : ℕ} (hv : 0 < v) :
    v ∈ Set.Ico (2 ^ v.log2) (2 ^ (v.log2 + 1)) :=
  ⟨Nat.log2_self_le hv.ne', Nat.lt_log2_self⟩

def SecondPoissonSpectralBlock.spectralSubdyads (S : SecondPoissonSpectralBlock) : Finset SpectralSubdyad :=
  (Finset.range S.count).image fun j => (S.term j).spectralSubdyad

theorem SecondPoissonSpectralBlock.mem_spectralSubdyads {S : SecondPoissonSpectralBlock}
    {sub : SpectralSubdyad} :
    sub ∈ S.spectralSubdyads ↔ ∃ j ∈ Finset.range S.count, (S.term j).spectralSubdyad = sub :=
  Finset.mem_image

def SecondPoissonSpectralBlock.subdyadIndices (S : SecondPoissonSpectralBlock)
    (sub : SpectralSubdyad) : Finset ℕ :=
  (Finset.range S.count).filter fun j => (S.term j).spectralSubdyad = sub

/-- Enumerate the filtered original indices in increasing order. Equal
terms at distinct original indices retain their multiplicities. -/
def SecondPoissonSpectralBlock.subdyadOriginalIndex (S : SecondPoissonSpectralBlock)
    (sub : SpectralSubdyad) (i : ℕ) : ℕ :=
  let J := S.subdyadIndices sub
  if hi : i < J.card then J.orderEmbOfFin rfl ⟨i, hi⟩ else 0

def SecondPoissonSpectralBlock.restrictToSubdyad (S : SecondPoissonSpectralBlock)
    (sub : SpectralSubdyad) : SecondPoissonSpectralBlock :=
  ⟨(S.subdyadIndices sub).card, fun i => S.term (S.subdyadOriginalIndex sub i)⟩

theorem SecondPoissonSpectralBlock.restrictToSubdyad_count_pos {S : SecondPoissonSpectralBlock}
    {sub : SpectralSubdyad} (hsub : sub ∈ S.spectralSubdyads) :
    0 < (S.restrictToSubdyad sub).count := by
  obtain ⟨j, hj, hkey⟩ := mem_spectralSubdyads.mp hsub
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hkey⟩⟩

theorem SecondPoissonSpectralBlock.subdyadOriginalIndex_mem {S : SecondPoissonSpectralBlock}
    {sub : SpectralSubdyad} {i : ℕ} (hi : i ∈ Finset.range (S.restrictToSubdyad sub).count) :
    S.subdyadOriginalIndex sub i ∈ S.subdyadIndices sub := by
  have hlt : i < (S.subdyadIndices sub).card := Finset.mem_range.mp hi
  unfold SecondPoissonSpectralBlock.subdyadOriginalIndex
  dsimp only
  rw [dite_eq_left hlt]
  exact Finset.orderEmbOfFin_mem _ _ _

theorem SecondPoissonSpectralBlock.restrictToSubdyad_origin {S : SecondPoissonSpectralBlock}
    {sub : SpectralSubdyad} {i : ℕ} (hi : i ∈ Finset.range (S.restrictToSubdyad sub).count) :
    ∃ j ∈ Finset.range S.count, (S.term j).spectralSubdyad = sub ∧
      (S.restrictToSubdyad sub).term i = S.term j := by
  have hj := Finset.mem_filter.mp (subdyadOriginalIndex_mem hi)
  exact ⟨S.subdyadOriginalIndex sub i, hj.1, hj.2, rfl⟩

theorem SecondPoissonSpectralBlock.subdyadOriginalIndex_injectiveOn {S : SecondPoissonSpectralBlock}
    {sub : SpectralSubdyad} {i j : ℕ}
    (hi : i ∈ Finset.range (S.restrictToSubdyad sub).count)
    (hj : j ∈ Finset.range (S.restrictToSubdyad sub).count)
    (h : S.subdyadOriginalIndex sub i = S.subdyadOriginalIndex sub j) : i = j := by
  have hi' : i < (S.subdyadIndices sub).card := Finset.mem_range.mp hi
  have hj' : j < (S.subdyadIndices sub).card := Finset.mem_range.mp hj
  unfold SecondPoissonSpectralBlock.subdyadOriginalIndex at h
  dsimp only at h
  rw [dite_eq_left hi', dite_eq_left hj'] at h
  exact congrArg Fin.val (((S.subdyadIndices sub).orderEmbOfFin rfl).injective h)

theorem SecondPoissonSpectralBlock.mem_subdyadIndices_iff_existsUnique {S : SecondPoissonSpectralBlock}
    {sub : SpectralSubdyad} {j : ℕ} :
    j ∈ S.subdyadIndices sub ↔ ∃! i, i ∈ Finset.range (S.restrictToSubdyad sub).count ∧
      S.subdyadOriginalIndex sub i = j := by
  constructor
  · intro hj
    let J := S.subdyadIndices sub
    let x : Fin J.card := (J.orderIsoOfFin rfl).symm ⟨j, hj⟩
    have hx : x.val ∈ Finset.range (S.restrictToSubdyad sub).count := Finset.mem_range.mpr x.isLt
    have hix : S.subdyadOriginalIndex sub x.val = j := by
      unfold SecondPoissonSpectralBlock.subdyadOriginalIndex
      dsimp only
      rw [dite_eq_left x.isLt]
      rw [← Finset.coe_orderIsoOfFin_apply]
      exact congrArg Subtype.val ((J.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
    exact ⟨x.val, ⟨hx, hix⟩, fun _ hi =>
      subdyadOriginalIndex_injectiveOn hi.1 hx (hi.2.trans hix.symm)⟩
  · rintro ⟨i, ⟨hi, rfl⟩, _⟩
    exact subdyadOriginalIndex_mem hi

theorem SecondPoissonSpectralBlock.spectralSubdyad_partition {S : SecondPoissonSpectralBlock}
    {j : ℕ} (hj : j ∈ Finset.range S.count) :
    ∃! sub, sub ∈ S.spectralSubdyads ∧
      ∃! i, i ∈ Finset.range (S.restrictToSubdyad sub).count ∧ S.subdyadOriginalIndex sub i = j := by
  refine ⟨(S.term j).spectralSubdyad, ⟨mem_spectralSubdyads.mpr ⟨j, hj, rfl⟩, ?_⟩, ?_⟩
  · exact mem_subdyadIndices_iff_existsUnique.mp (Finset.mem_filter.mpr ⟨hj, rfl⟩)
  · intro sub hsub
    exact (Finset.mem_filter.mp (mem_subdyadIndices_iff_existsUnique.mpr hsub.2)).2.symm

theorem SecondPoissonSpectralBlock.sum_restrictToSubdyad {X : Type*} [AddCommMonoid X]
    (S : SecondPoissonSpectralBlock) (sub : SpectralSubdyad) (f : SecondPoissonSpectralTerm → X) :
    (∑ i ∈ Finset.range (S.restrictToSubdyad sub).count, f ((S.restrictToSubdyad sub).term i)) =
      ∑ j ∈ S.subdyadIndices sub, f (S.term j) := by
  apply Finset.sum_bij (fun i _ => S.subdyadOriginalIndex sub i)
  · exact fun _ hi => subdyadOriginalIndex_mem hi
  · exact fun _ hi _ hj h => subdyadOriginalIndex_injectiveOn hi hj h
  · intro j hj
    obtain ⟨i, hi, _⟩ := mem_subdyadIndices_iff_existsUnique.mp hj
    exact ⟨i, hi.1, hi.2⟩
  · intros
    rfl

theorem SecondPoissonSpectralBlock.sum_spectralSubdyads {X : Type*} [AddCommMonoid X]
    (S : SecondPoissonSpectralBlock) (f : SecondPoissonSpectralTerm → X) :
    (∑ j ∈ Finset.range S.count, f (S.term j)) =
      ∑ sub ∈ S.spectralSubdyads,
        ∑ i ∈ Finset.range (S.restrictToSubdyad sub).count, f ((S.restrictToSubdyad sub).term i) := by
  simp_rw [sum_restrictToSubdyad]
  exact (Finset.sum_fiberwise_of_maps_to
    (fun j hj => mem_spectralSubdyads.mpr ⟨j, hj, rfl⟩) (fun j => f (S.term j))).symm

structure HardBlocks where
  count : ℕ → ℕ
  secondPoisson : ℕ → ℂ → ℕ → Option TypeIIDyad → SecondPoissonSpectralBlock
  shortMajorant : ℕ → ℕ → ℝ → ℝ
  lineSources : ℕ → ℕ → HardLineSources
  profile : ℕ → ℂ → ℕ → ℂ → ℝ → ℂ
  orientation : ℕ → ℕ → ℝ
  geometry : ℕ → ℕ → HardBlockGeometry
  lineShift : ℕ → ℕ → ℝ

def HardBlocks.ratio (B : HardBlocks) (q b : ℕ) : ℝ := (B.geometry q b).box.r

def HardBlocks.residual (B : HardBlocks) (q : ℕ) (z : ℂ) (i : ℕ) (t : ℂ) : ℂ :=
  poissonRemainder q (B.orientation q i) (B.ratio q i) (B.lineShift q i) (B.profile q z i) t

/-- Agreement with the actual weighted AFE samples on every retained line,
and agreement of the common-coordinate interpolant on the full real line. -/
structure HardBlockProfileSpec (p : Fin 2) (M₁ M₂ : Mollifier) (η : ℝ) (B : HardBlocks) : Prop where
  coordinateIdentity : ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ = 1/ell q →
    ∀ b ∈ Finset.range (B.count q),
      B.profile q z b = (B.lineSources q b).aggregatedProfile p M₁ M₂ q η
        (B.orientation q b) (B.geometry q b) z (B.lineShift q b)
  lineContracts : ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ = 1/ell q →
    ∀ b ∈ Finset.range (B.count q), let S := B.lineSources q b
    ∀ j ∈ Finset.range S.count,
      let L := S.line j
      let G := B.geometry q b
      let ε := B.orientation q b
      L.Valid q (S.shift j) ∧ L.d = G.gcd ∧
      (if ε = 1 then L.aInt else L.bInt) ∈ supportAt M₁ q ∧
      (if ε = 1 then L.bInt else L.aInt) ∈ supportAt M₂ q ∧
      PoissonRemainderSpec q η ε G.box.r (S.shift j)
        (S.profile p M₁ M₂ q η ε G z j) G.gcd L
  /-- Each retained denominator lies in the actual reduced denominator dyad. -/
  denominatorDyad : ∀ᶠ q in OddPrimeAtTop, ∀ b ∈ Finset.range (B.count q),
      (B.geometry q b).branch = .denominator →
      ∀ j ∈ Finset.range (B.lineSources q b).count,
        let G := B.geometry q b
        let v := ((B.lineSources q b).line j).v
        G.scales.B / G.gcd / 2 ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * (G.scales.B / G.gcd)
  distinctLines : ∀ q b, ∀ i ∈ Finset.range (B.lineSources q b).count,
    ∀ j ∈ Finset.range (B.lineSources q b).count,
      let L := (B.lineSources q b).line i
      let R := (B.lineSources q b).line j
      (L.aInt,L.bInt,L.σ,L.displacement) = (R.aInt,R.bInt,R.σ,R.displacement) → i = j

/-- On denominator blocks, the actual line denominators eventually clear
the cube of the short cutoff, uniformly over all retained lines. -/
theorem hardBlockDenominatorCube {p : Fin 2} {M₁ M₂ : Mollifier} {η : ℝ} {B : HardBlocks}
    {k lam χ δ : ℝ} (h : HardBlockProfileSpec p M₁ M₂ η B)
    (hGeometry : ∀ᶠ q in OddPrimeAtTop, ∀ b ∈ Finset.range (B.count q),
      (B.geometry q b).Valid q k lam χ δ) :
    ∀ᶠ q in OddPrimeAtTop, ∀ b ∈ Finset.range (B.count q),
      (B.geometry q b).branch = .denominator →
      ∀ j ∈ Finset.range (B.lineSources q b).count,
        ⌊(q : ℝ)^(B.geometry q b).box.t0⌋₊ ^ 3 < ((B.lineSources q b).line j).v := by
  have hcast : Tendsto (fun q : ℕ => (q : ℝ)) OddPrimeAtTop atTop :=
    tendsto_natCast_atTop_atTop.mono_left inf_le_left
  have hp := (tendsto_rpow_atTop (by norm_num : 0 < (3/44 : ℝ))).comp hcast
  filter_upwards [hGeometry, h.denominatorDyad, hp.eventually (eventually_gt_atTop (2 : ℝ))]
    with q hG hDyad hq
  intro b hb hRoute j hj
  exact HardBlockGeometry.denominatorCube_lt (hG b hb).actualScales
    (by have hmod := (hG b hb).modulus; omega) hq (hDyad b hb hRoute j hj).1

theorem hardBlockDenominatorBeyondShort {p : Fin 2} {M₁ M₂ : Mollifier} {η : ℝ}
    {B : HardBlocks} {k lam χ δ : ℝ} (h : HardBlockProfileSpec p M₁ M₂ η B)
    (hGeometry : ∀ᶠ q in OddPrimeAtTop, ∀ b ∈ Finset.range (B.count q),
      (B.geometry q b).Valid q k lam χ δ) :
    ∀ᶠ q in OddPrimeAtTop, ∀ b ∈ Finset.range (B.count q),
      (B.geometry q b).branch = .denominator →
      ∀ j ∈ Finset.range (B.lineSources q b).count,
        ⌊(q : ℝ)^(B.geometry q b).box.t0⌋₊ < ((B.lineSources q b).line j).v := by
  filter_upwards [hardBlockDenominatorCube h hGeometry] with q hq
  intro b hb hRoute j hj
  exact denominatorShort_lt_of_cube_lt (hq b hb hRoute j hj)

/-- The profile used for analytic reduction can be replaced by the exact
signed denominator decomposition without changing the physical line sum. -/
def HardBlocks.withSplitProfile (B : HardBlocks) (p : Fin 2) (M₁ M₂ : Mollifier) (η : ℝ) : HardBlocks :=
  { B with
    profile := fun q z b =>
      (B.lineSources q b).aggregatedSplitProfile p M₁ M₂ q η
        (B.orientation q b) (B.geometry q b) z (B.lineShift q b) }

def HardBlocks.withTypeIProfile (B : HardBlocks) (p : Fin 2) (M₁ M₂ : Mollifier) (η : ℝ) : HardBlocks :=
  { B with
    profile := fun q z b =>
      (B.lineSources q b).aggregatedTypeIProfile p M₁ M₂ q η
        (B.orientation q b) (B.geometry q b) z (B.lineShift q b) }

def HardBlocks.withTypeIIProfile (B : HardBlocks) (p : Fin 2) (M₁ M₂ : Mollifier) (η : ℝ) : HardBlocks :=
  { B with
    profile := fun q z b =>
      (B.lineSources q b).aggregatedTypeIIProfile p M₁ M₂ q η
        (B.orientation q b) (B.geometry q b) z (B.lineShift q b) }

def HardBlocks.typeIIDyads (B : HardBlocks) (q b : ℕ) : Finset TypeIIDyad :=
  (B.lineSources q b).typeIIDyads ⌊(q : ℝ)^(B.geometry q b).box.t0⌋₊

def HardBlocks.withTypeIIDyadProfile (B : HardBlocks) (p : Fin 2) (M₁ M₂ : Mollifier)
    (η : ℝ) (D : TypeIIDyad) : HardBlocks :=
  { B with
    profile := fun q z b =>
      (B.lineSources q b).aggregatedTypeIIDyadProfile p M₁ M₂ q η
        (B.orientation q b) (B.geometry q b) z (B.lineShift q b) D }

theorem hardBlockTypeIIProfile_eq_sum_dyads (B : HardBlocks) (p : Fin 2) (M₁ M₂ : Mollifier)
    (η : ℝ) (q b : ℕ) (z : ℂ) :
    (B.withTypeIIProfile p M₁ M₂ η).profile q z b = fun t x =>
      ∑ D ∈ B.typeIIDyads q b, (B.withTypeIIDyadProfile p M₁ M₂ η D).profile q z b t x := by
  funext t x
  exact HardLineSources.aggregatedTypeIIProfile_eq_sum_dyads (B.lineSources q b) p M₁ M₂ q η
    (B.orientation q b) (B.geometry q b) z (B.lineShift q b) t x

/-- A factor dyad has its own short scale. At the two edges we clip the
dyad representative to the exact admissible exponent interval. -/
def typeIIShortScale (G : HardBlockGeometry) (q : ℕ) (D : TypeIIDyad) : ℝ :=
  max ((q : ℝ)^G.box.t0) (min ((q : ℝ)^(G.box.b' / 2)) ((2 : ℝ)^D.1))

def HardBlockGeometry.withTypeIIDyad (G : HardBlockGeometry) (q : ℕ)
    (D : TypeIIDyad) (branch : HardBranch) : HardBlockGeometry :=
  { G with
    box := { G.box with t := Real.log (typeIIShortScale G q D) / ell q }
    branch := branch
    shortFactorLength := typeIIShortScale G q D }

theorem typeIIGroupGeometry_exponents {G : HardBlockGeometry} {q : ℕ} {lam χ δ : ℝ}
    (hq : 5 ≤ q) (hres : ResidualHyp G.box lam χ δ) (hfreq : 4*lam+χ ≤ 1/11)
    (D : TypeIIDyad) (branch : HardBranch) :
    1 ≤ (G.withTypeIIDyad q D branch).shortFactorLength ∧
      G.box.t0 ≤ (G.withTypeIIDyad q D branch).box.t ∧
      (G.withTypeIIDyad q D branch).box.t ≤ G.box.b' / 2 := by
  have hq₁ : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq₀ : 0 < (q : ℝ) := by linarith
  have hℓ : 0 < ell q := Real.log_pos hq₁
  obtain ⟨_,_,_,_,_,_,_,ht0,_,_,_,_⟩ := marginStability (ρ₀ := 0) hres
  have ht0₀ : 0 ≤ G.box.t0 := by linarith only [ht0,hfreq]
  have ht0' : G.box.t0 ≤ G.box.b'/3-1/44 := sub_le_sub_right (min_le_left _ _) _
  have ht0_b : G.box.t0 ≤ G.box.b'/2 := by linarith only [ht0₀,ht0']
  let L := typeIIShortScale G q D
  have hL₀ : (q : ℝ)^G.box.t0 ≤ L := le_max_left _ _
  have hL₁ : L ≤ (q : ℝ)^(G.box.b'/2) :=
    max_le (Real.rpow_le_rpow_of_exponent_le hq₁.le ht0_b) (min_le_left _ _)
  have hL : 1 ≤ L := (Real.one_le_rpow hq₁.le ht0₀).trans hL₀
  have hLp : 0 < L := by linarith
  change 1 ≤ L ∧ G.box.t0 ≤ Real.log L / ell q ∧ Real.log L / ell q ≤ G.box.b' / 2
  refine ⟨hL, (le_div_iff₀ hℓ).2 ?_, (div_le_iff₀ hℓ).2 ?_⟩
  · change G.box.t0 * Real.log (q : ℝ) ≤ Real.log L
    rw [← Real.log_rpow hq₀]
    exact Real.log_le_log (Real.rpow_pos_of_pos hq₀ _) hL₀
  · change Real.log L ≤ G.box.b' / 2 * Real.log (q : ℝ)
    rw [← Real.log_rpow hq₀]
    exact Real.log_le_log hLp hL₁

theorem typeIIGroupGeometry_residual {G : HardBlockGeometry} {q : ℕ} {lam χ δ : ℝ}
    (hres : ResidualHyp G.box lam χ δ) (D : TypeIIDyad) (branch : HardBranch) :
    ResidualHyp (G.withTypeIIDyad q D branch).box lam χ δ :=
  ⟨hres.klo, hres.khi, hres.hx, hres.hy, hres.hdd, hres.hh, hres.ha,
    hres.hE, hres.hj, hres.hjhi⟩

theorem typeIIGroupGeometry_valid {G : HardBlockGeometry} {q : ℕ} {k lam χ δ : ℝ}
    (hG : G.Valid q k lam χ δ) (hres : ResidualHyp G.box lam χ δ)
    (hfreq : 4*lam+χ ≤ 1/11) (D : TypeIIDyad) (branch : HardBranch)
    (hBranch : (G.withTypeIIDyad q D branch).BranchValid lam χ δ) :
    (G.withTypeIIDyad q D branch).Valid q k lam χ δ := by
  have hS := hG.actualScales
  have hLen := (typeIIGroupGeometry_exponents hG.modulus hres hfreq D branch).1
  exact ⟨hG.modulus, hG.length, hG.xNonneg, hG.yNonneg, hG.numeratorRange,
    ⟨hS.positiveA, hS.positiveB, hS.positiveM, hS.positiveN, hS.positiveGcd,
      hS.frequencyAtLeastOne, hLen, hS.aScale, hS.bScale, hS.ratioScale, hS.gcdScale,
      hS.frequencyScale, rfl⟩, hBranch⟩

/-- The elementary Type II estimate needs the factor geometry only. -/
theorem hardTypeIIDyadElementaryValid {G : HardBlockGeometry} {q : ℕ} {k lam χ δ : ℝ}
    (hG : G.Valid q k lam χ δ) (hres : ResidualHyp G.box lam χ δ)
    (hfreq : 4*lam+χ ≤ 1/11) (D : TypeIIDyad) :
    (G.withTypeIIDyad q D .typeIIElementary).Valid q k lam χ δ := by
  have hT := (typeIIGroupGeometry_exponents hG.modulus hres hfreq D .typeIIElementary).2
  exact typeIIGroupGeometry_valid hG hres hfreq D .typeIIElementary
    ⟨typeIIGroupGeometry_residual hres D .typeIIElementary, hT.1, hT.2⟩

/-- The elementary and spectral reductions see the same short dyad and
keep every parent scale other than the selected short factor length. -/
theorem hardTypeIIDyadBranchValid {G : HardBlockGeometry} {q : ℕ} {k lam χ δ : ℝ}
    {D : TypeIIDyad} {R : RawSpectralBox} (hG : G.Valid q k lam χ δ)
    (hres : ResidualHyp G.box lam χ δ) (hfreq : 4*lam+χ ≤ 1/11)
    (hRaw : RawSpectralAdmissible R χ) (ha : R.a = G.box.a') (hb : R.b = G.box.b')
    (hj : R.j = G.box.j) (ht : R.t = (G.withTypeIIDyad q D .typeIIElementary).box.t) :
    (G.withTypeIIDyad q D .typeIIElementary).Valid q k lam χ δ ∧
      (G.withTypeIIDyad q D (.spectrum R)).Valid q k lam χ δ := by
  have hT := (typeIIGroupGeometry_exponents hG.modulus hres hfreq D .typeIIElementary).2
  exact ⟨hardTypeIIDyadElementaryValid hG hres hfreq D,
    typeIIGroupGeometry_valid hG hres hfreq D (.spectrum R)
      ⟨typeIIGroupGeometry_residual hres D (.spectrum R), hRaw, ha, hb, hj, ht, hT.1, hT.2⟩⟩

theorem typeIIGroupFactorBounds {G : HardBlockGeometry} {q f m v : ℕ} {i : Fin 4}
    (hq : 5 ≤ q) (hS : G.ScaleIdentity q)
    (hf : ⌊(q : ℝ)^G.box.t0⌋₊ < f) (hfm : f ≤ m) (hprod : f*m = v)
    (hv : (v : ℝ) ∈ Set.Icc ((G.scales.B / G.gcd) / 2) (2 * (G.scales.B / G.gcd))) :
    let D := typeIIDyadKey f m i
    let L := typeIIShortScale G q D
    (f : ℝ) ∈ Set.Icc L (2*L) ∧
      (m : ℝ) ∈ Set.Ico ((2 : ℝ)^D.2.1) (2 * (2 : ℝ)^D.2.1) ∧
      (m : ℝ) ∈ Set.Icc ((G.scales.B / G.gcd) / (4*L)) (2*(G.scales.B / G.gcd)/L) := by
  let D := typeIIDyadKey f m i
  let L := typeIIShortScale G q D
  let P := (2 : ℝ)^D.1
  let U := (q : ℝ)^(G.box.b'/2)
  let B' := G.scales.B / (G.gcd : ℝ)
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hU : 0 < U := Real.rpow_pos_of_pos hq₀ _
  have hU₂ : U^2 = B' := by
    dsimp only [U]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq₀.le]
    norm_num
    exact (HardBlockGeometry.reducedDenominator_eq_rpow hS (by omega : 1 < q)).symm
  have hf₀ : 0 < f := by omega
  have hm₀ : 0 < m := hf₀.trans_le hfm
  have hfR : 0 < (f : ℝ) := by exact_mod_cast hf₀
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm₀
  have hfmR : (f : ℝ) ≤ m := by exact_mod_cast hfm
  have hprodR : (f : ℝ)*m = v := by exact_mod_cast hprod
  have hLf : (q : ℝ)^G.box.t0 < f := Nat.lt_of_floor_lt hf
  have hP₀ : P ≤ (f : ℝ) := by
    dsimp only [P, D, typeIIDyadKey]
    exact_mod_cast Nat.log2_self_le hf₀.ne'
  have hP₁ : (f : ℝ) < 2*P := by
    have hN := Nat.lt_log2_self (n := f)
    rw [pow_succ, mul_comm] at hN
    dsimp only [P, D, typeIIDyadKey]
    exact_mod_cast hN
  have hLpos : 0 < L := (Real.rpow_pos_of_pos hq₀ G.box.t0).trans_le (le_max_left _ _)
  have hLf' : L ≤ (f : ℝ) := max_le hLf.le ((min_le_right _ _).trans hP₀)
  have hfU : (f : ℝ) ≤ 2*U := by
    have hs : (f : ℝ)^2 ≤ 2*B' := calc
      _ ≤ (f : ℝ)*m := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hfmR hfR.le
      _ = (v : ℝ) := hprodR
      _ ≤ _ := hv.2
    have hs' : (f : ℝ)^2 ≤ (2*U)^2 := by nlinarith only [hs,hU₂,sq_nonneg U]
    exact (sq_le_sq₀ hfR.le (by positivity)).mp hs'
  have hfL : (f : ℝ) ≤ 2*L := by
    by_cases hPU : P ≤ U
    · have hPL : P ≤ L := by
        change P ≤ max ((q : ℝ)^G.box.t0) (min U P)
        rw [min_eq_right hPU]
        exact le_max_right _ _
      linarith only [hP₁,hPL]
    · have hUL : U ≤ L := by
        change U ≤ max ((q : ℝ)^G.box.t0) (min U P)
        rw [min_eq_left (le_of_not_ge hPU)]
        exact le_max_right _ _
      linarith only [hfU,hUL]
  refine ⟨⟨hLf',hfL⟩, ⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · dsimp only [D, typeIIDyadKey]
    exact_mod_cast Nat.log2_self_le hm₀.ne'
  · have hN := Nat.lt_log2_self (n := m)
    rw [pow_succ, mul_comm] at hN
    dsimp only [D, typeIIDyadKey]
    exact_mod_cast hN
  · apply (div_le_iff₀ (by positivity : 0 < 4*L)).2
    have h := mul_le_mul_of_nonneg_right hfL hmR.le
    linarith only [h,hprodR,hv.1]
  · apply (le_div_iff₀ hLpos).2
    have h := mul_le_mul_of_nonneg_right hLf' hmR.le
    linarith only [h,hprodR,hv.2]

/-- Every active coefficient can enter one of the factor-dyad reductions. -/
def TypeIIDyadSourceCoverage (S : HardLineSources) (G : HardBlockGeometry)
    (q : ℕ) (D : TypeIIDyad) : Prop :=
  ∀ j ∈ Finset.range S.count, ∀ (f m : ℕ) (i : Fin 4),
    let R := ⌊(q : ℝ)^G.box.t0⌋₊
    (((f,m),i) ∈ denominatorTypeIIActiveFactors R (S.line j).d (S.line j).v) →
    typeIIDyadKey f m i = D →
    let L := typeIIShortScale G q D
    R < f ∧ f ≤ m ∧ denominatorTypeIIChannelActive i f m ∧
      (f : ℝ) ∈ Set.Icc L (2*L) ∧
      (m : ℝ) ∈ Set.Ico ((2 : ℝ)^D.2.1) (2*(2 : ℝ)^D.2.1) ∧
      (m : ℝ) ∈ Set.Icc ((G.scales.B / G.gcd) / (4*L)) (2*(G.scales.B / G.gcd)/L)

theorem typeIIGroupCoverage_of_lines {S : HardLineSources} {G : HardBlockGeometry}
    {q : ℕ} {k lam χ δ : ℝ} (hG : G.Valid q k lam χ δ)
    (hDyad : ∀ j ∈ Finset.range S.count, ((S.line j).v : ℝ) ∈
      Set.Icc ((G.scales.B / G.gcd) / 2) (2 * (G.scales.B / G.gcd)))
    (hCube : ∀ j ∈ Finset.range S.count, ⌊(q : ℝ)^G.box.t0⌋₊ ^ 3 < (S.line j).v)
    (D : TypeIIDyad) : TypeIIDyadSourceCoverage S G q D := by
  intro j hj f m i
  dsimp only
  intro hmem hD
  obtain ⟨hprod, _, hNonzero⟩ := denominatorTypeIIActiveFactors_mem.mp hmem
  have hc := hCube j hj
  rw [← hprod] at hc
  obtain ⟨hActive,hfm,hf,_⟩ := denominatorTypeIIChannel_range hc hNonzero
  rw [← hD]
  exact ⟨hf,hfm,hActive,typeIIGroupFactorBounds hG.modulus hG.actualScales hf hfm hprod (hDyad j hj)⟩

theorem typeIIDyad_card_le {S : HardLineSources} {R M : ℕ}
    (hM : 0 < M) (hLine : ∀ j ∈ Finset.range S.count, (S.line j).v ≤ M) :
    (S.typeIIDyads R).card ≤ 4 * (M.log2 + 1)^2 := by
  classical
  let labels := Finset.range (M.log2 + 1)
  have hSubset : S.typeIIDyads R ⊆ labels.product (labels.product (Finset.univ : Finset (Fin 4))) := by
    intro D hD
    obtain ⟨j,hj,f,m,i,hmem,rfl⟩ := HardLineSources.mem_typeIIDyads.mp hD
    obtain ⟨hprod,hv,_⟩ := denominatorTypeIIActiveFactors_mem.mp hmem
    have hf : f ≠ 0 := by
      intro h
      exact hv (by simpa [h] using hprod.symm)
    have hm : m ≠ 0 := by
      intro h
      exact hv (by simpa [h] using hprod.symm)
    have hfv : f ≤ (S.line j).v := hprod ▸ Nat.le_mul_of_pos_right f (Nat.pos_of_ne_zero hm)
    have hmv : m ≤ (S.line j).v := hprod ▸ Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hf)
    have hfl : f.log2 ≤ M.log2 := (Nat.le_log2 hM.ne').mpr
      ((Nat.log2_self_le hf).trans (hfv.trans (hLine j hj)))
    have hml : m.log2 ≤ M.log2 := (Nat.le_log2 hM.ne').mpr
      ((Nat.log2_self_le hm).trans (hmv.trans (hLine j hj)))
    simpa [labels,typeIIDyadKey,Finset.mem_product] using And.intro (Nat.lt_succ_of_le hfl)
      (Nat.lt_succ_of_le hml)
  refine (Finset.card_le_card hSubset).trans_eq ?_
  simp [labels,pow_two]
  ring

/-- The dyad count, including the four channels, costs only powers of a logarithm. -/
theorem typeIIDyad_card_eventually_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop,
      ∀ (S : HardLineSources) (G : HardBlockGeometry) (k lam χ δ : ℝ),
        G.Valid q k lam χ δ → ResidualHyp G.box lam χ δ →
        (∀ j ∈ Finset.range S.count, ((S.line j).v : ℝ) ≤ 2*(G.scales.B / G.gcd)) →
        ((S.typeIIDyads ⌊(q : ℝ)^G.box.t0⌋₊).card : ℝ) ≤ C*(q : ℝ)^ε := by
  let c := 2 + (Real.log 2)⁻¹
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < c := by dsimp [c]; positivity
  refine ⟨4*c^2, by positivity, ?_⟩
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hε).bound (by norm_num : 0 < (1 : ℝ))
  have hcast : Tendsto (fun q : ℕ => (q : ℝ)) OddPrimeAtTop atTop :=
    tendsto_natCast_atTop_atTop.mono_left inf_le_left
  filter_upwards [hcast.eventually hsmall, eventually_ell_one, eventually_five_le] with q hsmall hℓ hq
  intro S G k lam χ δ hG hRes hLine
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq₀ : 0 < (q : ℝ) := by linarith
  have hR := HardBlockGeometry.reducedDenominator_eq_rpow hG.actualScales (by omega : 1 < q)
  have hb : G.box.b' ≤ 1 := by
    unfold ResidualBox.b' ResidualBox.b
    linarith only [hRes.khi, hRes.hy, hRes.hdd]
  have hRle : G.scales.B / (G.gcd : ℝ) ≤ q := by
    rw [hR]
    exact (Real.rpow_le_rpow_of_exponent_le hq₁ hb).trans_eq (Real.rpow_one _)
  have hNat : ∀ j ∈ Finset.range S.count, (S.line j).v ≤ 2*q := by
    intro j hj
    exact_mod_cast ((hLine j hj).trans (mul_le_mul_of_nonneg_left hRle (by norm_num)))
  have hM : 0 < 2*q := by omega
  let N := (2*q).log2
  have hN := Nat.log2_self_le hM.ne'
  have hNR : (2 : ℝ)^N ≤ 2*(q : ℝ) := by exact_mod_cast hN
  have hLog := Real.log_le_log (by positivity : 0 < (2 : ℝ)^N) hNR
  rw [Real.log_pow, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hq₀.ne'] at hLog
  have hNle : (N : ℝ) + 1 ≤ c*ell q := by
    have h₁ : (N : ℝ) ≤ 1 + ell q / Real.log 2 := by
      rw [← mul_le_mul_iff_left₀ hlogTwo]
      rw [add_mul,one_mul,div_mul_cancel₀ _ hlogTwo.ne']
      exact hLog
    dsimp only [c]
    rw [add_mul, inv_mul_eq_div]
    linarith only [h₁,hℓ]
  have hpow : ell q ^ (2 : ℕ) ≤ (q : ℝ)^ε := by
    have hAbs : |Real.log (q : ℝ) ^ (2 : ℕ)| ≤ (q : ℝ)^ε := by
      simpa only [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hq₀.le ε),
        one_mul] using hsmall
    exact (le_abs_self _).trans hAbs
  have hCnat := typeIIDyad_card_le (R := ⌊(q : ℝ)^G.box.t0⌋₊) hM hNat
  have hCcast : ((S.typeIIDyads ⌊(q : ℝ)^G.box.t0⌋₊).card : ℝ) ≤ 4*((N : ℝ)+1)^2 := by
    exact_mod_cast hCnat
  calc
    _ ≤ _ := hCcast
    _ ≤ 4*(c*ell q)^2 := by
      gcongr
    _ = (4*c^2)*ell q^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

theorem hardBlockSplitProfile {p : Fin 2} {M₁ M₂ : Mollifier} {η : ℝ} {B : HardBlocks}
    (h : HardBlockProfileSpec p M₁ M₂ η B) :
    ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ = 1/ell q → ∀ b ∈ Finset.range (B.count q),
      (B.withSplitProfile p M₁ M₂ η).profile q z b = B.profile q z b := by
  filter_upwards [h.coordinateIdentity, h.lineContracts] with q heq hline
  intro z hz b hb
  rw [heq z hz b hb]
  funext t x
  change (B.lineSources q b).aggregatedSplitProfile p M₁ M₂ q η (B.orientation q b)
    (B.geometry q b) z (B.lineShift q b) t x = _
  unfold HardLineSources.aggregatedSplitProfile HardLineSources.aggregatedProfile
  apply Finset.sum_congr rfl
  intro j hj
  have hL := (hline z hz b hb j hj).1
  rw [hardLineProfile_denominatorFactor hL, denominatorDecomposedCoefficient_eq hL.2.2.1]
  split_ifs <;> simp

theorem hardBlockProfileOnLine {p : Fin 2} {M₁ M₂ : Mollifier} {η : ℝ} {B : HardBlocks}
    (h : HardBlockProfileSpec p M₁ M₂ η B) :
    ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ = 1/ell q → ∀ b ∈ Finset.range (B.count q),
    ∀ j ∈ Finset.range (B.lineSources q b).count, ∀ x : ℝ,
      let L := (B.lineSources q b).line j
      (L.aInt : ℝ)*L.m x - (L.σ : ℝ)*L.bInt*L.n x =
        (q : ℝ)*(L.d : ℝ)*(L.displacement : ℝ) := by
  filter_upwards [h.lineContracts] with q hq
  intro z hz b hb j hj x
  exact hardLineEquation (hq z hz b hb j hj).1 x

structure LocalErrors where
  normError : ℕ → ℂ → ℝ → ℂ
  easy : ℕ → ℂ → ℝ → ℂ
  principal : ℕ → ℂ → ℝ → ℂ
  extension : ℕ → ℂ → ℝ → ℂ
  euler : ℕ → ℂ → ℝ → ℂ
  smallScale : ℕ → ℂ → ℝ → ℂ

def LocalErrors.term (E : LocalErrors) (q : ℕ) (z : ℂ) (i : Fin 6) (t : ℝ) : ℂ :=
  ![E.normError, E.easy, E.principal, E.extension, E.euler, E.smallScale] i q z t


def HeightRows (k ρ lam χ : ℝ) (i : Fin 9) : ℝ :=
  let e := (17*k-9)/12
  ![(7*k-4)/6 + 2*e - 1/44 + 2*lam + 3*χ/2,
    k-1 + 4*e + 4*lam + χ, -1/264 + lam/3 + 13*χ/12,
    (11*k-6)/8+5*χ/4, (7*k-4)/8+(7/64)*k/4+5*χ/4, (7*k-4)/8+3*χ/2,
    -ρ, k-1, if k < 9/17 then e+ρ/4 else -lam+ρ/4] i

def HardBranch.budget (branch : HardBranch) (k ρ lam χ : ℝ) : ℝ :=
  let row := HeightRows k ρ lam χ
  let spectral := max (row 3) (max (row 4) (row 5))
  match branch with
  | .spectrum _ => spectral
  | .denominator => max (row 0) (row 1)
  | _ => row branch.index

theorem hardBranchBudget_le {k ρ lam χ pad Δ : ℝ}
    (h : ∀ i, HeightRows k ρ lam χ i + pad ≤ -Δ) (branch : HardBranch) :
    branch.budget k ρ lam χ + pad ≤ -Δ := by
  cases branch with
  | spectrum R =>
    change max (HeightRows k ρ lam χ 3)
        (max (HeightRows k ρ lam χ 4) (HeightRows k ρ lam χ 5)) + pad ≤ -Δ
    rw [← le_sub_iff_add_le, max_le_iff, max_le_iff]
    exact ⟨le_sub_iff_add_le.mpr (h 3), le_sub_iff_add_le.mpr (h 4), le_sub_iff_add_le.mpr (h 5)⟩
  | denominator =>
    rw [← le_sub_iff_add_le]
    exact max_le (le_sub_iff_add_le.mpr (h 0)) (le_sub_iff_add_le.mpr (h 1))
  | _ => exact h _

/-- A checked numerator cutoff is a prerequisite for the analytic estimate
on the actual block. -/
theorem hardBlockThreshold {G : HardBlockGeometry} {q : ℕ} {k ρ lam χ δ : ℝ}
    (hG : G.Valid q k lam χ δ) (hk : 0 < k) (hhi : k < 6/11)
    (hρ : 0 < ρ) (hδ : δ ≤ 1/44) :
    G.box.k / 2 < G.box.threshold ρ := by
  have hk' : 0 < G.box.k := by simpa only [hG.length] using hk
  have hhi' : G.box.k ≤ 6/11 := by simpa only [hG.length] using hhi.le
  by_cases ha : 1 - G.box.k ≤ G.box.a
  · obtain ⟨_, hcut, hfloor, _⟩ :=
      adaptiveThreshold hk' hhi' hG.xNonneg hG.yNonneg ha hρ.le
    linarith only [hcut, hfloor]
  · have hreq : 0 ≤ G.box.rhoReq := le_max_right _ _
    have hrange := hG.numeratorRange
    unfold ResidualBox.threshold
    linarith only [hhi', hrange, hreq, hρ, hδ]

/-- The physical first Poisson normalization, including the height weight and
the two reduced coefficient lengths. -/
def HardBlockGeometry.poissonNorm (G : HardBlockGeometry) (q : ℕ) : ℝ :=
  let s := G.scales
  let d := (G.gcd : ℝ)
  (((d * s.M / s.B) * (s.A / d) * (s.B / d)) /
    Real.sqrt (s.A * s.B * s.M * s.N)) * (q : ℝ)^(-|G.box.r| / 2)

theorem hardBlockPoissonNormalization {G : HardBlockGeometry} {q : ℕ} {k lam χ δ : ℝ}
    (hG : G.Valid q k lam χ δ) :
    G.poissonNorm q = (G.gcd : ℝ)⁻¹ * (q : ℝ)^(-G.box.h / 2 - |G.box.r| / 2) := by
  have hmod := hG.modulus
  have hq : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq₀ : (0 : ℝ) < q := zero_lt_one.trans hq
  have hlog : 0 < ell q := Real.log_pos hq
  have h := hG.actualScales
  have hsum : G.box.h = G.box.b - G.box.a + G.box.r := by
    unfold ResidualBox.h ResidualBox.a ResidualBox.b
    ring
  have hrlog : Real.log (G.scales.B * G.scales.N / (G.scales.A * G.scales.M)) =
      ell q * G.box.h := by
    rw [Real.log_div (mul_ne_zero h.positiveB.ne' h.positiveN.ne')
        (mul_ne_zero h.positiveA.ne' h.positiveM.ne'),
      Real.log_mul h.positiveB.ne' h.positiveN.ne',
      Real.log_mul h.positiveA.ne' h.positiveM.ne', hsum,
      h.bScale, h.aScale, h.ratioScale, Real.log_div h.positiveN.ne' h.positiveM.ne']
    field_simp [hlog.ne']
    ring
  have hratio : G.scales.B * G.scales.N / (G.scales.A * G.scales.M) =
      (q : ℝ)^G.box.h := by
    rw [Real.rpow_def_of_pos hq₀, ← show ell q * G.box.h =
      Real.log (q : ℝ) * G.box.h from rfl, ← hrlog]
    exact (Real.exp_log (div_pos (mul_pos h.positiveB h.positiveN)
      (mul_pos h.positiveA h.positiveM))).symm
  exact poissonMomentNormalization q G.scales.A G.scales.B G.scales.M G.scales.N
    G.gcd G.box.h G.box.r hq₀ h.positiveA h.positiveB h.positiveM h.positiveN
    h.positiveGcd hratio

/-- The conversion to the global budget uses the finite theorems on the
residual box and, in the three spectral cases, on the attached raw box. -/
theorem hardBlockBudget {G : HardBlockGeometry} {q : ℕ} {k ρ lam χ δ : ℝ}
    (hG : G.Valid q k lam χ δ) (hhi : k < 6/11) (hχ : 0 ≤ χ)
    (hlam : lam ≤ 1/44) (hfreq : 4 * lam + χ ≤ 1/11)
    (hsep : lam + χ / 4 + δ ≤ 3/22) :
    G.localExponent ρ χ ≤ G.branch.budget k ρ lam χ := by
  rcases G with ⟨B, branch, scales, d, J, D⟩
  have hkB : B.k = k := hG.length
  have hx : 0 ≤ B.x := hG.xNonneg
  have hy : 0 ≤ B.y := hG.yNonneg
  have hv := hG.branchValid
  have typeI1 (hp : ResidualHyp B lam χ δ) : B.typeI1 + χ / 2 ≤ HeightRows k ρ lam χ 0 := by
    simpa [HeightRows, heightBudget, heightE, hkB] using (typeIPadded hp).2
  have typeI0 (hp : ResidualHyp B lam χ δ) : B.typeI0 ≤ HeightRows k ρ lam χ 1 := by
    simpa [HeightRows, ResidualBox.e, heightE, hkB, mul_add, ← add_assoc] using (typeIPadded hp).1
  have typeII (hp : ResidualHyp B lam χ δ) (hshort : B.t0 ≤ B.t) :
      max B.typeII0 B.typeII1 ≤ HeightRows k ρ lam χ 2 := by
    have hL : lam ≤ 1/11 := by linarith only [hlam]
    simpa [HeightRows] using typeIIPadded hp hshort hχ hL
  have spectral (R : RawSpectralBox) (hr : SpectralBlockGeometry B R lam χ δ) :
      spectralEnvelopeExponent ⟨B, branch, scales, d, J, D⟩ R χ - B.h / 2 - |B.r| / 2 ≤
        (HardBranch.spectrum R).budget k ρ lam χ := by
    obtain ⟨hd, hj, hc⟩ := residualRawSpectralBudget hr.residual hr.raw hr.reducedA hr.reducedB
      hr.frequency hr.shortFactor hr.shortRange hlam hfreq hsep
    simp only [HardBranch.budget, spectralEnvelopeExponent, spectralBranchExponent]
    rw [sub_le_iff_le_add, sub_le_iff_le_add]
    apply max_le
    · have h : R.densityRaw / 4 - B.h / 2 - |B.r| / 2 ≤ HeightRows k ρ lam χ 3 := by
        simp only [HeightRows]
        norm_num
        linarith only [hkB, hx, hy, hr.residual.hdd, le_abs_self B.r, abs_nonneg B.r, hd]
      linarith only [h, le_max_left (HeightRows k ρ lam χ 3)
        (max (HeightRows k ρ lam χ 4) (HeightRows k ρ lam χ 5))]
    · apply max_le
      · have h : R.diagonalRaw / 4 - B.h / 4 - |B.r| / 2 + χ / 2 ≤
            HeightRows k ρ lam χ 4 := by
          simpa [HeightRows, spectralNu, hkB] using hj
        have hRow : HeightRows k ρ lam χ 4 ≤ max (HeightRows k ρ lam χ 3)
            (max (HeightRows k ρ lam χ 4) (HeightRows k ρ lam χ 5)) :=
          (le_max_left _ _).trans (le_max_right _ _)
        linarith only [h, hRow]
      · have h : R.continuousRaw / 4 - B.h / 4 - |B.r| / 2 + χ / 2 ≤
            HeightRows k ρ lam χ 5 := by
          simpa [HeightRows, hkB] using hc
        have hRow : HeightRows k ρ lam χ 5 ≤ max (HeightRows k ρ lam χ 3)
            (max (HeightRows k ρ lam χ 4) (HeightRows k ρ lam χ 5)) :=
          (le_max_right _ _).trans (le_max_right _ _)
        linarith only [h, hRow]
  cases branch with
  | typeINonzero => exact typeI1 hv
  | typeIZero => exact typeI0 hv
  | typeIIElementary =>
    have hp : ResidualHyp B lam χ δ ∧ B.t0 ≤ B.t ∧ B.t ≤ B.b' / 2 := hv
    exact typeII hp.1 hp.2.1
  | spectrum R => exact spectral R hv
  | denominator => exact max_le_max (typeI1 hv) (typeI0 hv)
  | numeratorWeil =>
    simpa [HardBlockGeometry.localExponent, HardBranch.budget, HardBranch.index, HeightRows] using
      (numeratorRows (ρ₀ := ρ) hx hy).1
  | numeratorRamanujan =>
    simpa [HardBlockGeometry.localExponent, HardBranch.budget, HardBranch.index, HeightRows, hkB] using
      (numeratorRows (ρ₀ := ρ) hx hy).2
  | fourthMoment =>
    have hc : B.k < 9/17 ∨ B.e + lam < B.E := hv
    simp only [HardBlockGeometry.localExponent, HardBranch.budget, HardBranch.index, HeightRows]
    norm_num
    split_ifs with hs
    · have hkhi : B.k ≤ 6/11 := by simpa only [hkB] using hhi.le
      have hlo := residualLossLower hkhi hx hy
      have hE : 0 ≤ B.E := by
        linarith only [hlo, hx, hy, le_min hx hy, abs_nonneg B.r, le_abs_self B.r]
      unfold adaptiveFourthMoment ResidualBox.e heightE
      linarith only [hE, hkB]
    · have hout : B.e + lam < B.E := hc.resolve_left (fun h => hs (hkB ▸ h))
      exact fourthMomentOutside hout

def ErrorRows (k δ : ℝ) (i : Fin 6) : ℝ :=
  ![-δ, -δ, -δ, -δ, 4*k-5/2, 3*k/4-1/2] i

theorem assemblySlacks {k : ℝ} (hk : 0 < k) (hlim : k < 6/11) :
    ∃ ρ lam χ ε δ Δ : ℝ, 0 < ρ ∧ 0 < lam ∧ 0 < χ ∧ 0 < ε ∧ 0 < δ ∧ 0 < Δ ∧
       ρ < 2*lam ∧
       (∀ i, HeightRows k ρ lam χ i+5*ε ≤ -Δ) ∧
       (∀ i, ErrorRows k δ i+ε ≤ -Δ) ∧ -1+ε ≤ -Δ ∧
       (lam ≤ 1/44 ∧ 4*lam+χ ≤ 1/11 ∧ lam+χ/4+δ ≤ 3/22 ∧ δ ≤ 1/44) := by
  have hfinite : ∃ s : ℝ, 0 < s ∧ s ≤ 3 - 11*k/2 := by
    rcases strictHeightSlack hk hlim with he | hs
    · obtain ⟨ρ₁,s,_,hs,_,hbudget⟩ := he.2
      have hb := hbudget (2 : Fin 5)
      norm_num [heightBudget, Fin.natAdd] at hb
      exact ⟨s,hs,by linarith only [hb]⟩
    · obtain ⟨s,hs,hbudget⟩ := hs.2 1 (by norm_num)
      have hb := hbudget (7 : Fin 10)
      norm_num [heightBudget] at hb
      exact ⟨s,hs,by linarith only [hb]⟩
  obtain ⟨s,hs,hcollision⟩ := hfinite
  let e : ℝ := (17*k-9)/12
  let lam : ℝ := min (1/10000) (min (s/1000)
    (if k < 9/17 then -e/100 else 1/10000))
  have hsmall : lam ≤ 1/10000 := min_le_left _ _
  have hgap : lam ≤ (6/11-k)/100 := by
    have hs' : lam ≤ s/1000 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [hs', hcollision, hlim]
  have hE (h : k < 9/17) : lam ≤ -e/100 := by
    exact (min_le_right _ _).trans ((min_le_right _ _).trans_eq (ite_eq_left h))
  have hlam : 0 < lam := by
    unfold lam
    apply lt_min (by norm_num)
    apply lt_min (by linarith only [hs])
    split_ifs with h
    · dsimp [e]
      linarith
    · norm_num
  refine ⟨lam,lam,lam,lam/64,lam,lam/2,hlam,hlam,hlam,by linarith,hlam,by linarith,by linarith,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [HeightRows]
    all_goals try linarith only [hlim, hsmall, hgap, hlam]
    split_ifs with h
    · have he := hE h
      dsimp [e] at he
      linarith only [he,hlam]
    · linarith
  · intro i
    fin_cases i <;> simp [ErrorRows] <;> linarith
  · linarith
  · exact ⟨by linarith only [hsmall], by linarith only [hsmall],
      by linarith only [hsmall], by linarith only [hsmall]⟩

def BlockWeight (W : ℕ → ℂ → ℂ) (τ : ℕ → ℝ) (B : HardBlocks)
    (q : ℕ) (z : ℂ) (b : ℕ) (t : ℂ) : ℂ :=
  complexScaledWindow W τ q t * B.residual q z b t

def displacedIntegral (W : ℕ → ℂ → ℂ) (τ T : ℕ → ℝ) (B : HardBlocks) (η : ℝ)
    (q : ℕ) (z : ℂ) (b : ℕ) : ℂ :=
  ∫ u in (-(T q))..T q, BlockWeight W τ B q z b
    (displacedHeight η (B.orientation q b) (B.ratio q b) u)

theorem displacedIntegral_splitProfile {W : ℕ → ℂ → ℂ} {τ T : ℕ → ℝ} {B : HardBlocks}
    {η : ℝ} {p : Fin 2} {M₁ M₂ : Mollifier} {q b : ℕ} {z : ℂ}
    (h : (B.withSplitProfile p M₁ M₂ η).profile q z b = B.profile q z b) :
    displacedIntegral W τ T (B.withSplitProfile p M₁ M₂ η) η q z b =
      displacedIntegral W τ T B η q z b := by
  unfold displacedIntegral BlockWeight HardBlocks.residual HardBlocks.ratio
  simp only [HardBlocks.withSplitProfile] at h ⊢
  rw [h]

/-- Integrability of one true profile on the displaced height segment.
Both the spatial integral and the lattice sum must be linear there. -/
structure DisplacedProfileIntegrable (W : ℕ → ℂ → ℂ) (τ T : ℕ → ℝ) (B : HardBlocks)
    (η : ℝ) (q : ℕ) (z : ℂ) (b : ℕ) : Prop where
  samples : ∀ u ∈ Set.uIcc (-(T q)) (T q),
    let t := displacedHeight η (B.orientation q b) (B.ratio q b) u
    Summable fun n : ℤ => B.profile q z b t ((n : ℝ) + B.lineShift q b)
  spatial : ∀ u ∈ Set.uIcc (-(T q)) (T q),
    let t := displacedHeight η (B.orientation q b) (B.ratio q b) u
    Integrable (B.profile q z b t)
  height : IntervalIntegrable
    (fun u : ℝ => BlockWeight W τ B q z b
      (displacedHeight η (B.orientation q b) (B.ratio q b) u)) volume (-(T q)) (T q)

/-- Exact linearity for the two true denominator profiles on the displaced segment. -/
theorem displacedIntegral_typeSplit {W : ℕ → ℂ → ℂ} {τ T : ℕ → ℝ} {B : HardBlocks}
    {η : ℝ} {p : Fin 2} {M₁ M₂ : Mollifier} {q b : ℕ} {z : ℂ}
    (hShort : ∀ j ∈ Finset.range (B.lineSources q b).count,
      ⌊(q : ℝ)^(B.geometry q b).box.t0⌋₊ < ((B.lineSources q b).line j).v)
    (hI : DisplacedProfileIntegrable W τ T (B.withTypeIProfile p M₁ M₂ η) η q z b)
    (hII : DisplacedProfileIntegrable W τ T (B.withTypeIIProfile p M₁ M₂ η) η q z b) :
    displacedIntegral W τ T (B.withSplitProfile p M₁ M₂ η) η q z b =
      displacedIntegral W τ T (B.withTypeIProfile p M₁ M₂ η) η q z b +
        displacedIntegral W τ T (B.withTypeIIProfile p M₁ M₂ η) η q z b := by
  have hProfile : (B.withSplitProfile p M₁ M₂ η).profile q z b = fun t x =>
      (B.withTypeIProfile p M₁ M₂ η).profile q z b t x +
        (B.withTypeIIProfile p M₁ M₂ η).profile q z b t x :=
    HardLineSources.aggregatedSplitProfile_eq_add hShort
  unfold displacedIntegral
  rw [← intervalIntegral.integral_add hI.height hII.height]
  apply intervalIntegral.integral_congr
  intro u hu
  let t := displacedHeight η (B.orientation q b) (B.ratio q b) u
  change complexScaledWindow W τ q t * poissonRemainder q (B.orientation q b) (B.ratio q b)
      (B.lineShift q b) ((B.withSplitProfile p M₁ M₂ η).profile q z b) t =
    complexScaledWindow W τ q t * poissonRemainder q (B.orientation q b) (B.ratio q b)
        (B.lineShift q b) ((B.withTypeIProfile p M₁ M₂ η).profile q z b) t +
      complexScaledWindow W τ q t * poissonRemainder q (B.orientation q b) (B.ratio q b)
        (B.lineShift q b) ((B.withTypeIIProfile p M₁ M₂ η).profile q z b) t
  have hAdd := poissonRemainder_add (q := (q : ℝ)) (ε := B.orientation q b)
    (r := B.ratio q b) (shift := B.lineShift q b) (t := t)
    (hI.samples u hu) (hII.samples u hu) (hI.spatial u hu) (hII.spatial u hu)
  rw [hProfile, hAdd, mul_add]

/-- Finite Poisson linearity requires summability on the lattice and
integrability of the spatial zero term for each summand. -/
theorem poissonRemainder_finsetSum {ι : Type*} {s : Finset ι} {F : ι → ℂ → ℝ → ℂ}
    {q ε r shift : ℝ} {t : ℂ}
    (hs : ∀ D ∈ s, Summable fun n : ℤ => F D t ((n : ℝ) + shift))
    (hi : ∀ D ∈ s, Integrable (F D t)) :
    poissonRemainder q ε r shift (fun w x => ∑ D ∈ s, F D w x) t =
      ∑ D ∈ s, poissonRemainder q ε r shift (F D) t := by
  unfold poissonRemainder poissonLine poissonZero
  rw [Summable.tsum_finsetSum hs, integral_finsetSum s hi, ← Finset.sum_sub_distrib, Finset.mul_sum]

theorem hardBlockTypeIIWeight_eq_sum_dyads {W : ℕ → ℂ → ℂ} {τ T : ℕ → ℝ} {B : HardBlocks}
    {η : ℝ} {p : Fin 2} {M₁ M₂ : Mollifier} {q b : ℕ} {z : ℂ}
    (h : ∀ D ∈ B.typeIIDyads q b,
      DisplacedProfileIntegrable W τ T (B.withTypeIIDyadProfile p M₁ M₂ η D) η q z b)
    {u : ℝ} (hu : u ∈ Set.uIcc (-(T q)) (T q)) :
    let t := displacedHeight η (B.orientation q b) (B.ratio q b) u
    BlockWeight W τ (B.withTypeIIProfile p M₁ M₂ η) q z b t =
      ∑ D ∈ B.typeIIDyads q b, BlockWeight W τ (B.withTypeIIDyadProfile p M₁ M₂ η D) q z b t := by
  let t := displacedHeight η (B.orientation q b) (B.ratio q b) u
  let F := fun D => (B.withTypeIIDyadProfile p M₁ M₂ η D).profile q z b
  change complexScaledWindow W τ q t * poissonRemainder (q : ℝ) (B.orientation q b)
      (B.ratio q b) (B.lineShift q b) ((B.withTypeIIProfile p M₁ M₂ η).profile q z b) t =
    ∑ D ∈ B.typeIIDyads q b, complexScaledWindow W τ q t *
      poissonRemainder (q : ℝ) (B.orientation q b) (B.ratio q b) (B.lineShift q b) (F D) t
  have hadd := poissonRemainder_finsetSum (s := B.typeIIDyads q b) (F := F)
    (q := (q : ℝ)) (ε := B.orientation q b) (r := B.ratio q b) (shift := B.lineShift q b) (t := t)
    (fun D hD => (h D hD).samples u hu) (fun D hD => (h D hD).spatial u hu)
  rw [hardBlockTypeIIProfile_eq_sum_dyads, hadd, Finset.mul_sum]

/-- Integrability of the total Type II profile follows from the dyads,
including when the actual support is empty. -/
theorem typeIIProfileIntegrable_of_dyads {W : ℕ → ℂ → ℂ} {τ T : ℕ → ℝ} {B : HardBlocks}
    {η : ℝ} {p : Fin 2} {M₁ M₂ : Mollifier} {q b : ℕ} {z : ℂ}
    (h : ∀ D ∈ B.typeIIDyads q b,
      DisplacedProfileIntegrable W τ T (B.withTypeIIDyadProfile p M₁ M₂ η D) η q z b) :
    DisplacedProfileIntegrable W τ T (B.withTypeIIProfile p M₁ M₂ η) η q z b := by
  constructor
  · intro u hu
    change Summable (fun n : ℤ => (B.withTypeIIProfile p M₁ M₂ η).profile q z b
      (displacedHeight η (B.orientation q b) (B.ratio q b) u) ((n : ℝ) + B.lineShift q b))
    rw [hardBlockTypeIIProfile_eq_sum_dyads]
    exact summable_sum (fun D hD => (h D hD).samples u hu)
  · intro u hu
    change Integrable ((B.withTypeIIProfile p M₁ M₂ η).profile q z b
      (displacedHeight η (B.orientation q b) (B.ratio q b) u))
    rw [hardBlockTypeIIProfile_eq_sum_dyads]
    exact integrable_finsetSum _ (fun D hD => (h D hD).spatial u hu)
  · let f := fun D u => BlockWeight W τ (B.withTypeIIDyadProfile p M₁ M₂ η D) q z b
      (displacedHeight η (B.orientation q b) (B.ratio q b) u)
    have hsum : IntervalIntegrable (fun u => ∑ D ∈ B.typeIIDyads q b, f D u) volume
        (-(T q)) (T q) := by
      have heq : (fun u => ∑ D ∈ B.typeIIDyads q b, f D u) = ∑ D ∈ B.typeIIDyads q b, f D := by
        funext u
        rw [Finset.sum_apply]
      rw [heq]
      exact IntervalIntegrable.sum (B.typeIIDyads q b) (f := f) fun D hD => (h D hD).height
    refine hsum.congr (fun u hu => ?_)
    exact (hardBlockTypeIIWeight_eq_sum_dyads h (Set.uIoc_subset_uIcc hu)).symm

/-- Exact finite sum of the true Type II integrals over the canonical dyads. -/
theorem displacedIntegral_typeIIDyads {W : ℕ → ℂ → ℂ} {τ T : ℕ → ℝ} {B : HardBlocks}
    {η : ℝ} {p : Fin 2} {M₁ M₂ : Mollifier} {q b : ℕ} {z : ℂ}
    (h : ∀ D ∈ B.typeIIDyads q b,
      DisplacedProfileIntegrable W τ T (B.withTypeIIDyadProfile p M₁ M₂ η D) η q z b) :
    displacedIntegral W τ T (B.withTypeIIProfile p M₁ M₂ η) η q z b =
      ∑ D ∈ B.typeIIDyads q b,
        displacedIntegral W τ T (B.withTypeIIDyadProfile p M₁ M₂ η D) η q z b := by
  unfold displacedIntegral
  have hadd := intervalIntegral.integral_finsetSum (s := B.typeIIDyads q b)
    (fun D hD => (h D hD).height)
  rw [← hadd]
  apply intervalIntegral.integral_congr
  intro u hu
  exact hardBlockTypeIIWeight_eq_sum_dyads h hu

def verticalIntegral (W : ℕ → ℂ → ℂ) (τ T : ℕ → ℝ) (B : HardBlocks) (η : ℝ)
    (q : ℕ) (z : ℂ) (b : ℕ) : ℂ :=
  let Y := H η * B.orientation q b * ratioSign (B.ratio q b)
  Complex.I * (∫ y in 0..Y, BlockWeight W τ B q z b ((-(T q) : ℝ) + (y : ℂ)*Complex.I)) -
  Complex.I * (∫ y in 0..Y, BlockWeight W τ B q z b ((T q : ℝ) + (y : ℂ)*Complex.I))

def errorIntegral (W : ℕ → ℂ → ℂ) (τ T : ℕ → ℝ) (E : LocalErrors)
    (q : ℕ) (z : ℂ) (i : Fin 6) : ℂ :=
  ∫ t in (-(T q))..T q, entireWeight W τ q t * E.term q z i t

def tailIntegral (p : Fin 2) (M₁ M₂ : Mollifier) (W : ℕ → ℂ → ℂ) (τ T : ℕ → ℝ)
    (q : ℕ) (z : ℂ) : ℂ :=
  ∫ t in (Set.Ioc (-(T q)) (T q))ᶜ,
    entireWeight W τ q t * (shiftMomentKernel p M₁ M₂ q z t -
      shiftMainKernel p M₁ M₂ q z t)

def CircleBound (f : ℕ → ℂ → ℂ) (e : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop,
    ∀ z : ℂ, ‖z‖ = 1/ell q → ‖f q z‖ ≤ C * (q : ℝ)^e

/-- Decay order for the actual polynomial growth and real-height cutoff.
Two powers of the real variable are reserved for the tail integral. -/
structure HeightDecay (ξ : ℝ) (growth D₀ : ℕ) : Prop where
  cutoff_pos : 0 < ξ
  order : growth + 2 ≤ D₀
  enough : (growth : ℝ) + 2 ≤ ξ * ((D₀ : ℝ) - growth - 2)

theorem exists_heightDecay {ξ : ℝ} {growth : ℕ} (hξ : 0 < ξ) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧ HeightDecay ξ growth D₀ := by
  obtain ⟨n, hn⟩ := exists_nat_ge (((growth : ℝ) + 2) / ξ)
  refine ⟨growth + 2 + n, by omega, hξ, by omega, ?_⟩
  push_cast
  have h := (div_le_iff₀ hξ).mp hn
  linarith only [h]

private theorem windowScaledDecay {W : ℕ → ℂ → ℂ} {τ Bwin : ℕ → ℝ} {D : ℕ}
    (hw : EntireWindowFamily W τ Bwin D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop, ∀ t : ℂ, |t.im| ≤ 1/2 →
      ‖complexScaledWindow W τ q t‖ ≤ C * (q : ℝ) / (1 + |t.re|)^D := by
  obtain ⟨C, hC, hstrip⟩ := hw.2.1
  have hτevent : ∀ᶠ q in OddPrimeAtTop, (τ q)⁻¹ / ell q ≤ 1 :=
    hw.2.2.1.eventually (ge_mem_nhds zero_lt_one)
  have hBevent : ∀ᶠ q in OddPrimeAtTop, (Bwin q / τ q) / ell q ≤ 1 :=
    hw.2.2.2.eventually (ge_mem_nhds zero_lt_one)
  have hsmall := (isLittleO_log_rpow_rpow_atTop ((D : ℝ)+1)
    (by norm_num : 0 < (1/2 : ℝ))).bound (by norm_num : 0 < (1 : ℝ))
  have hcast : Tendsto (fun q : ℕ => (q : ℝ)) OddPrimeAtTop atTop :=
    tendsto_natCast_atTop_atTop.mono_left inf_le_left
  refine ⟨C * 2^D, by positivity, ?_⟩
  filter_upwards [hτevent, hBevent, hcast.eventually hsmall, eventually_ell_one,
    eventually_five_le] with q hτe hBe he hlog hq
  intro t ht
  obtain ⟨hτ, hτ₁, hB, _⟩ := hw.1 q
  have hℓ : 0 < ell q := by linarith
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hτ' : (τ q)⁻¹ ≤ ell q := by
    have h := (div_le_iff₀ hℓ).mp hτe
    simpa only [one_mul] using h
  have hB' : Bwin q / τ q ≤ ell q := by
    have h := (div_le_iff₀ hℓ).mp hBe
    simpa only [one_mul] using h
  have htauIm : |t.im / τ q| ≤ ell q := by
    rw [abs_div, abs_of_pos hτ, div_eq_mul_inv]
    exact (mul_le_of_le_one_left (inv_nonneg.mpr hτ.le) (by linarith)).trans hτ'
  have hpoly : (τ q)⁻¹ * (1 + |t.im / τ q|)^D ≤
      2^D * (ell q) ^ (((D : ℕ) : ℝ) + 1) := by
    have hx : 1 + |t.im / τ q| ≤ 2 * ell q := by linarith
    calc
      _ ≤ ell q * (2 * ell q)^D :=
        mul_le_mul hτ' (pow_le_pow_left₀ (by positivity) hx _) (by positivity) hℓ.le
      _ = _ := by rw [mul_pow, Real.rpow_add hℓ, Real.rpow_natCast, Real.rpow_one]; ring
  have hexp : Real.exp (Bwin q * |t.im / τ q|) ≤ (q : ℝ)^(1/2 : ℝ) := by
    rw [Real.rpow_def_of_pos hq₀]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul hB' ht (abs_nonneg _) hℓ.le
    have heq : Bwin q * |t.im / τ q| = Bwin q / τ q * |t.im| := by
      rw [abs_div, abs_of_pos hτ]
      ring
    rw [heq]
    exact h
  have hr : |t.re| ≤ |t.re / τ q| := by
    rw [abs_div, abs_of_pos hτ]
    exact (le_div_iff₀ hτ).2 (mul_le_of_le_one_right (abs_nonneg _) hτ₁)
  have hd : (1 + |t.re|)^D ≤ (1 + |t.re / τ q|)^D :=
    pow_le_pow_left₀ (by positivity) (add_le_add_right hr _) _
  have hle : (ell q) ^ ((D : ℝ)+1) ≤ (q : ℝ)^(1/2 : ℝ) := by
    apply (le_abs_self ((ell q) ^ ((D : ℝ)+1))).trans
    simpa only [one_mul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hq₀.le (1/2 : ℝ)), ell] using he
  have hdiv : t / (τ q : ℂ) = ((t.re / τ q : ℝ) : ℂ) + ((t.im / τ q : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im]
  unfold complexScaledWindow
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hτ.le), hdiv]
  calc
    _ ≤ (τ q)⁻¹ * (C * (1 + |t.im / τ q|)^D *
        Real.exp (Bwin q * |t.im / τ q|) / (1 + |t.re / τ q|)^D) :=
      mul_le_mul_of_nonneg_left (hstrip q (t.re / τ q) (t.im / τ q)) (by positivity)
    _ = (C * ((τ q)⁻¹ * (1 + |t.im / τ q|)^D) *
        Real.exp (Bwin q * |t.im / τ q|)) / (1+|t.re / τ q|)^D := by ring
    _ ≤ (C * (2^D * (q : ℝ)^(1/2 : ℝ)) * (q : ℝ)^(1/2 : ℝ)) /
        (1+|t.re|)^D := by
      apply (div_le_div_of_nonneg_right ?_ (by positivity :
        0 ≤ (1 + |t.re / τ q|)^D)).trans
      · exact div_le_div_of_nonneg_left (by positivity) (by positivity) hd
      · exact mul_le_mul (mul_le_mul_of_nonneg_left (hpoly.trans
          (mul_le_mul_of_nonneg_left hle (by positivity))) hC.le) hexp
          (Real.exp_nonneg _) (by positivity)
    _ = _ := by
      rw [show C * (2^D * (q : ℝ)^(1/2 : ℝ)) * (q : ℝ)^(1/2 : ℝ) =
          (C*2^D) * ((q : ℝ)^(1/2 : ℝ) * (q : ℝ)^(1/2 : ℝ)) by ring,
        ← Real.rpow_add hq₀, show (1/2 : ℝ) + 1/2 = 1 by norm_num, Real.rpow_one]

private theorem heightDecayAt {ξ : ℝ} {growth D₀ D : ℕ} {q X : ℝ}
    (h : HeightDecay ξ growth D₀) (hD : D₀ ≤ D) (hq : 1 ≤ q) (hX : q^ξ ≤ X) :
    q^(growth : ℝ) * X^growth * (q / X^D) ≤ q^(-1 : ℝ) / X^2 := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hX₀ : 0 < X := (Real.rpow_pos_of_pos hq₀ _).trans_le hX
  let a : ℝ := (D : ℝ) - growth - 2
  have ha : 0 ≤ a := by
    have hh : ((growth + 2 : ℕ) : ℝ) ≤ D := by exact_mod_cast h.order.trans hD
    push_cast at hh
    dsimp [a]
    linarith
  have hD' : (D₀ : ℝ) ≤ D := by exact_mod_cast hD
  have hlarge : (growth : ℝ) + 2 ≤ ξ*a := h.enough.trans
    (mul_le_mul_of_nonneg_left (by dsimp [a]; linarith) h.cutoff_pos.le)
  have hxpow : X^(-a) ≤ q^(-(ξ*a)) := by
    calc
      _ ≤ (q^ξ)^(-a) := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hq₀ _) hX
        (neg_nonpos.mpr ha)
      _ = _ := by rw [← Real.rpow_mul hq₀.le]; ring_nf
  have hpow : q^((growth : ℝ)+1) * X^(-a) ≤ q^(-1 : ℝ) := by
    calc
      _ ≤ q^((growth : ℝ)+1) * q^(-(ξ*a)) :=
        mul_le_mul_of_nonneg_left hxpow (Real.rpow_nonneg hq₀.le _)
      _ = q^((growth : ℝ)+1-ξ*a) := by rw [← Real.rpow_add hq₀]; ring_nf
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq (by linarith only [hlarge])
  have hiden : X^growth / X^D = X^(-a) / X^2 := by
    rw [← Real.rpow_natCast X growth, ← Real.rpow_natCast X D,
      ← Real.rpow_natCast X 2, ← Real.rpow_sub hX₀, ← Real.rpow_sub hX₀]
    congr 1
    dsimp [a]
    ring
  calc
    _ = (q^(growth : ℝ) * q) * (X^growth / X^D) := by ring
    _ = (q^((growth : ℝ)+1) * X^(-a)) / X^2 := by
      rw [hiden, Real.rpow_add hq₀, Real.rpow_one, mul_div_assoc]
    _ ≤ _ := div_le_div_of_nonneg_right hpow (by positivity)

structure HeightAnalyticProviders where
  scales : ℕ → (ℂ × ℝ × ℕ) → DyadicScales
  easyBlock : ℕ → (ℂ × ℝ × ℕ) → ℂ
  easyData : ℕ → (ℂ × ℝ × ℕ) → EasyBlockData
  easyZero : ℕ → (ℂ × ℝ × ℕ) → Bool → ℂ
  numeratorScales : ℕ → (ℂ × ℕ) → DyadicScales
  fourth : ℕ → (ℂ × ℕ) → ℂ
  weil : ℕ → (ℂ × ℕ) → ℂ
  ramanujan : ℕ → (ℂ × ℕ) → ℂ
  fourthRaw : ℕ → (ℂ × ℕ) → ℝ → ℝ → ℝ → ℝ → ℂ
  threshold : ℕ → (ℂ × ℕ) → ℝ
  besselRegular : ℕ → ℝ → ℝ → ℂ
  besselExceptional : ℝ → ℂ
  sieveOne : ℝ → ℝ → ℝ
  sieveTwo : ℝ → ℝ → ℝ
  continuousOne : ℝ → ℝ → ℝ
  continuousTwo : ℝ → ℝ → ℝ
  spectral : SpectralComponentsValue
  spectralData : SpectralComponentsData


structure LocalAnalyticContracts (A : HeightAnalyticProviders) (M₁ M₂ : Mollifier) : Prop where
  easy : EasyBlocksSpec M₁ M₂ A.scales A.easyData A.easyBlock A.easyZero
  numerator : NumeratorCompletionSpec A.numeratorScales A.fourth A.weil A.ramanujan
    A.fourthRaw A.threshold
  oscillatory : OscillatoryCompletionSpec
  typeII : TypeIICompletionSpec
  spectrum : FullSpectrumSpec A.besselRegular A.besselExceptional A.sieveOne A.sieveTwo
    A.continuousOne A.continuousTwo A.spectral A.spectralData

/-- Separate the exact comparison to a completed arithmetic source from the scale
of its deterministic majorant. This permits the scale to be checked without
estimating the source a second time. -/
structure WeightedSourceComparison (value : ℂ) (source cost target : ℝ) : Prop where
  weighted : ∃ w : ℝ, 0 ≤ w ∧ ‖value‖ ≤ w * source ∧ w * cost ≤ target

theorem WeightedSourceComparison.bound {value : ℂ} {source cost target C : ℝ}
    (h : WeightedSourceComparison value source cost target) (hC : 0 ≤ C)
    (hs : source ≤ C * cost) : ‖value‖ ≤ C * target := by
  obtain ⟨w, hw, hv, ht⟩ := h.weighted
  calc
    _ ≤ w * source := hv
    _ ≤ w * (C * cost) := mul_le_mul_of_nonneg_left hs hw
    _ = C * (w * cost) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht hC

/-- One reciprocal completion from the divisor mask in the Type I block. -/
structure TypeILine where
  modulusPred : ℕ
  f : ℕ
  vDivisor : ℕ
  frequency : ℤ
  lower : ℤ
  upper : ℤ
  height : ℂ
  firstCutoff : ℕ
  sampleSupport : Finset ℤ
  origins : ℤ → Finset (ℕ × ℤ)
  lineProfile : ℕ → ℂ → ℝ → ℂ
  seminorm : ℝ

def TypeILine.u (D : TypeILine) : ℕ := D.modulusPred.succ

instance (D : TypeILine) : NeZero D.u := ⟨Nat.succ_ne_zero _⟩

def TypeILine.length (D : TypeILine) (G : HardBlockGeometry) : ℝ :=
  G.scales.B / G.gcd / D.f / D.vDivisor

/-- Use the full grid interval between retained neighbors. At an exposed
endpoint cap the physical transition length at `1/4`. -/
def typeIGridSlope (L : ℝ) (support : Finset ℤ) (neighbor : ℤ) : ℝ :=
  if neighbor ∈ support then L else max L 4

theorem typeIGridSlope_bounds {L : ℝ} (hL : 1/8 ≤ L) (support : Finset ℤ) (neighbor : ℤ) :
    L ≤ typeIGridSlope L support neighbor ∧ typeIGridSlope L support neighbor ≤ 32 * L := by
  unfold typeIGridSlope
  split_ifs <;> constructor
  · exact le_rfl
  · linarith
  · exact le_max_left _ _
  · exact max_le (by linarith) (by linarith)

/-- Cardinal interpolation by flat steps. Neighboring weights retain their
partition of unity between two retained samples. -/
def typeIGridCardinal (L : ℝ) (support : Finset ℤ) (n : ℤ) (x : ℝ) : ℝ :=
  let dx := x - (n : ℝ)/L
  Real.smoothTransition (typeIGridSlope L support (n-1)*dx+1) -
    Real.smoothTransition (typeIGridSlope L support (n+1)*dx)

private theorem le_typeIGridSlope (L : ℝ) (support : Finset ℤ) (neighbor : ℤ) :
    L ≤ typeIGridSlope L support neighbor := by
  unfold typeIGridSlope
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

theorem typeIGridCardinal_at {L : ℝ} (hL : 0 < L) (support : Finset ℤ) (n m : ℤ) :
    typeIGridCardinal L support n ((m : ℝ)/L) = if n = m then 1 else 0 := by
  let dx := (m : ℝ)/L - (n : ℝ)/L
  have hscale : L * dx = (m : ℝ) - (n : ℝ) := by dsimp [dx]; field_simp
  change Real.smoothTransition (typeIGridSlope L support (n-1)*dx+1) -
    Real.smoothTransition (typeIGridSlope L support (n+1)*dx) = _
  rcases lt_trichotomy n m with h | rfl | h
  · have h₁ : 1 ≤ (m : ℝ) - (n : ℝ) := by
      exact_mod_cast (show 1 ≤ m-n by omega)
    have hdx : 0 ≤ dx := by nlinarith only [hscale, hL, h₁]
    have hs₁ := mul_le_mul_of_nonneg_right (le_typeIGridSlope L support (n-1)) hdx
    have hs₂ := mul_le_mul_of_nonneg_right (le_typeIGridSlope L support (n+1)) hdx
    rw [ite_eq_right h.ne, Real.smoothTransition.one_of_one_le (by linarith only [hscale, h₁, hs₁]),
      Real.smoothTransition.one_of_one_le (by linarith only [hscale, h₁, hs₂]), sub_self]
  · simp [dx]
  · have h₁ : (m : ℝ) - (n : ℝ) ≤ -1 := by
      exact_mod_cast (show m-n ≤ -1 by omega)
    have hdx : dx ≤ 0 := by nlinarith only [hscale, hL, h₁]
    have hs₁ := mul_le_mul_of_nonpos_right (le_typeIGridSlope L support (n-1)) hdx
    have hs₂ := mul_le_mul_of_nonpos_right (le_typeIGridSlope L support (n+1)) hdx
    rw [ite_eq_right h.ne', Real.smoothTransition.zero_of_nonpos (by linarith only [hscale, h₁, hs₁]),
      Real.smoothTransition.zero_of_nonpos (by linarith only [hscale, h₁, hs₂]), sub_self]

def typeIGridProfile (L : ℝ) (support : Finset ℤ) (amplitude : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ support, amplitude n * (typeIGridCardinal L support n x : ℂ)

theorem typeIGridProfile_at {L : ℝ} (hL : 0 < L) (support : Finset ℤ)
    (amplitude : ℤ → ℂ) (n : ℤ) :
    typeIGridProfile L support amplitude ((n : ℝ)/L) =
      if n ∈ support then amplitude n else 0 := by
  classical
  simp only [typeIGridProfile, typeIGridCardinal_at hL, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']

theorem typeIGridProfile_contDiff (L : ℝ) (support : Finset ℤ) (amplitude : ℤ → ℂ) :
    ContDiff ℝ ∞ (typeIGridProfile L support amplitude) := by
  apply ContDiff.sum
  intro n _
  apply contDiff_const.mul
  apply Complex.ofRealCLM.contDiff.comp
  apply ContDiff.sub
  · exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const)
  · exact Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem typeIGridProfile_support {L : ℝ} (hL : 0 < L) (support : Finset ℤ) (amplitude : ℤ → ℂ)
    (hs : ∀ n ∈ support, (n : ℝ)/L ∈ Set.Icc (1/2 : ℝ) 3) :
    Function.support (typeIGridProfile L support amplitude) ⊆ Set.Icc (1/4 : ℝ) 4 := by
  intro x hx
  apply Set.mem_Icc.mpr
  constructor
  · by_contra! hout
    apply hx
    unfold typeIGridProfile
    apply Finset.sum_eq_zero
    intro n hn
    have hcenter := (hs n hn).1
    have hdx : x - (n : ℝ)/L ≤ 0 := by linarith only [hout, hcenter]
    have hstart : typeIGridSlope L support (n-1) * (x - (n : ℝ)/L) ≤ -1 := by
      by_cases hprev : n-1 ∈ support
      · have hp := (hs (n-1) hprev).1
        push_cast at hp
        have hp' : x*L ≤ (n : ℝ)-1 := (le_div_iff₀ hL).mp (by linarith only [hp,hout])
        have hs₀ : L * ((n : ℝ)/L) = n := by field_simp
        simpa only [typeIGridSlope, ite_eq_left hprev, mul_sub, hs₀]
          using (show L*x-n ≤ -1 by linarith only [hp'])
      · have hp : 4 ≤ typeIGridSlope L support (n-1) := by
          simp only [typeIGridSlope, ite_eq_right hprev, le_max_right]
        exact (mul_le_mul_of_nonpos_right hp hdx).trans (by linarith only [hout,hcenter])
    have hstop : typeIGridSlope L support (n+1) * (x - (n : ℝ)/L) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hL.le.trans (le_typeIGridSlope L support (n+1))) hdx
    have hstart' : typeIGridSlope L support (n-1) * (x - (n : ℝ)/L) + 1 ≤ 0 := by
      linarith only [hstart]
    simp [typeIGridCardinal, Real.smoothTransition.zero_of_nonpos hstart',
      Real.smoothTransition.zero_of_nonpos hstop]
  · by_contra! hout
    apply hx
    unfold typeIGridProfile
    apply Finset.sum_eq_zero
    intro n hn
    have hcenter := (hs n hn).2
    have hdx : 0 ≤ x - (n : ℝ)/L := by linarith only [hout, hcenter]
    have hstart : 0 ≤ typeIGridSlope L support (n-1) * (x - (n : ℝ)/L) :=
      mul_nonneg (hL.le.trans (le_typeIGridSlope L support (n-1))) hdx
    have hstop : 1 ≤ typeIGridSlope L support (n+1) * (x - (n : ℝ)/L) := by
      by_cases hnext : n+1 ∈ support
      · have hp := (hs (n+1) hnext).2
        push_cast at hp
        have hp' : (n : ℝ)+1 ≤ x*L := (div_le_iff₀ hL).mp (by linarith only [hp,hout])
        have hs₀ : L * ((n : ℝ)/L) = n := by field_simp
        simpa only [typeIGridSlope, ite_eq_left hnext, mul_sub, hs₀]
          using (show 1 ≤ L*x-n by linarith only [hp'])
      · have hp : 4 ≤ typeIGridSlope L support (n+1) := by
          simp only [typeIGridSlope, ite_eq_right hnext, le_max_right]
        exact (show 1 ≤ 4 * (x - (n : ℝ)/L) by linarith only [hout,hcenter]).trans
          (mul_le_mul_of_nonneg_right hp hdx)
    have hstart' : 1 ≤ typeIGridSlope L support (n-1) * (x - (n : ℝ)/L) + 1 := by
      linarith only [hstart]
    simp [typeIGridCardinal, Real.smoothTransition.one_of_one_le hstart',
      Real.smoothTransition.one_of_one_le hstop]

/-- The nonzero unit sample at length one is retained with a smooth compactly
supported interpolation. In particular, no spurious value survives at `1/8`. -/
theorem typeIShortIntervalSingleton :
    let A := typeIGridProfile 1 {1} (fun _ => 1)
    A 1 = 1 ∧ A (1/8) = 0 ∧ ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
      Function.support A ⊆ Set.Icc (1/4 : ℝ) 4 := by
  dsimp only
  have hs := typeIGridProfile_support (L := 1) (by norm_num) {1} (fun _ => 1) (by
    intro n hn
    have he : n = 1 := Finset.mem_singleton.mp hn
    norm_num [he])
  refine ⟨?_, ?_, typeIGridProfile_contDiff _ _ _,
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs, hs⟩
  · simpa using (typeIGridProfile_at (L := 1) (by norm_num) {1} (fun _ => 1) 1)
  · by_contra hn
    have hh := hs hn
    exact (by norm_num : ¬ (1/8 : ℝ) ∈ Set.Icc (1/4 : ℝ) 4) hh

/-- The amplitude before reciprocity is the unphased retained Poisson sum
for this sample. The reciprocal exponential is inserted at completion. -/
def TypeILine.amplitude (D : TypeILine) (n : ℤ) : ℂ :=
  ∑ a ∈ D.origins n, poissonCoefficient (D.lineProfile a.1) D.height a.2

def TypeILine.smooth (D : TypeILine) (G : HardBlockGeometry) : ℝ → ℂ :=
  typeIGridProfile (D.length G) D.sampleSupport D.amplitude

def TypeILine.sharp (D : TypeILine) (G : HardBlockGeometry) : ℝ → ℂ :=
  typeIGridProfile (D.length G) (D.sampleSupport.filter (fun n => D.lower ≤ n ∧ n ≤ D.upper))
    D.amplitude

theorem TypeILine.sharp_at (D : TypeILine) (G : HardBlockGeometry)
    (hL : 0 < D.length G) (n : ℤ) :
    D.sharp G ((n : ℝ)/D.length G) =
      if D.lower ≤ n ∧ n ≤ D.upper then D.smooth G ((n : ℝ)/D.length G) else 0 := by
  rw [TypeILine.sharp, TypeILine.smooth, typeIGridProfile_at hL, typeIGridProfile_at hL]
  by_cases hi : D.lower ≤ n ∧ n ≤ D.upper <;>
    simp [Finset.mem_filter, hi]

def TypeILine.phase (D : TypeILine) (G : HardBlockGeometry) (q : ℕ) : ℝ :=
  q * (D.frequency : ℝ) / ((D.u : ℝ) * D.f * D.vDivisor * D.length G)

def TypeILine.kloosterman (D : TypeILine) (q : ℕ) (a : ZMod D.u) : ℂ :=
  classicalKloosterman D.u
    (-(q : ℤ) * D.frequency * ((↑(D.f * D.vDivisor) : ZMod D.u)⁻¹).val) a.val

def TypeILine.weil (D : TypeILine) (q : ℕ) : ℝ :=
  (Nat.divisors D.u).card * Real.sqrt ((D.u : ℝ) * (D.u.gcd ((q : ℤ)*D.frequency).natAbs))

def TypeILine.coefficient (D : TypeILine) (G : HardBlockGeometry) (q : ℕ)
    (a : ZMod D.u) : ℂ :=
  oscillatoryCompletionCoeff D.u (D.length G) (D.phase G q) (D.sharp G) a

def TypeILine.zero (D : TypeILine) (G : HardBlockGeometry) (q : ℕ) : ℂ :=
  D.kloosterman q 0 * D.coefficient G q 0

def TypeILine.nonzero (D : TypeILine) (G : HardBlockGeometry) (q : ℕ) : ℂ :=
  ∑ a ∈ (Finset.univ : Finset (ZMod D.u)).erase 0, D.kloosterman q a * D.coefficient G q a

def TypeILine.zeroCost (D : TypeILine) (q : ℕ) : ℝ :=
  ‖D.kloosterman q 0‖ * (D.seminorm * (Finset.Icc D.lower D.upper).card / D.u)

def TypeILine.nonzeroCost (D : TypeILine) (G : HardBlockGeometry) (q : ℕ) : ℝ :=
  D.weil q * D.seminorm * (Real.sqrt (1 + |D.phase G q|) + Real.log (2 * D.u))

structure TypeILine.Valid (D : TypeILine) (G : HardBlockGeometry) (q : ℕ) : Prop where
  maskedDivisor : D.vDivisor ∣ G.gcd
  coprime : Nat.Coprime D.u (D.f * D.vDivisor)
  nonzeroFrequency : D.frequency ≠ 0
  initialLength : (1/8 : ℝ) ≤ D.length G
  seminorm_pos : 0 < D.seminorm
  sampleRange : ∀ n ∈ D.sampleSupport.filter (fun n => D.lower ≤ n ∧ n ≤ D.upper),
    (n : ℝ)/D.length G ∈ Set.Icc (1/2 : ℝ) 3
  supNorm : ∀ x, ‖D.sharp G x‖ ≤ D.seminorm
  variation : (∫ x, ‖deriv (D.sharp G) x‖) ≤ D.seminorm
  secondVariation : (∫ x, ‖iteratedDeriv 2 (D.sharp G) x‖) ≤ D.seminorm * (1+D.length G)
  weilBound : ∀ a : ZMod D.u, a ≠ 0 → ‖D.kloosterman q a‖ ≤ D.weil q

theorem TypeILine.smooth_contDiff (D : TypeILine) (G : HardBlockGeometry) :
    ContDiff ℝ ∞ (D.smooth G) := typeIGridProfile_contDiff _ _ _

theorem TypeILine.sharp_contDiff (D : TypeILine) (G : HardBlockGeometry) :
    ContDiff ℝ ∞ (D.sharp G) := typeIGridProfile_contDiff _ _ _

theorem TypeILine.Valid.support {D : TypeILine} {G : HardBlockGeometry} {q : ℕ}
    (h : D.Valid G q) : Function.support (D.sharp G) ⊆ Set.Icc (1/4 : ℝ) 4 :=
  typeIGridProfile_support ((by norm_num : (0 : ℝ) < 1/8).trans_le h.initialLength)
    _ _ h.sampleRange

theorem TypeILine.Valid.compactProfile {D : TypeILine} {G : HardBlockGeometry} {q : ℕ}
    (h : D.Valid G q) : HasCompactSupport (D.sharp G) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc h.support

/-- In the zero residue class retain the integer interval before bounding the sum. -/
theorem typeIZeroSource {D : TypeILine} {G : HardBlockGeometry} {q : ℕ}
    (h : D.Valid G q) : ‖D.zero G q‖ ≤ D.zeroCost q := by
  have hu : 0 < (D.u : ℝ) := by exact_mod_cast (Nat.succ_pos D.modulusPred)
  have hL : 0 < D.length G := (by norm_num : (0 : ℝ) < 1/8).trans_le h.initialLength
  have hfin : ∀ n : ℤ, n ∉ Finset.Icc D.lower D.upper →
      oscillatorySample D.u (D.length G) (D.phase G q) (D.sharp G) 0 n = 0 := by
    intro n hn
    have hx : ¬ (D.lower ≤ n ∧ n ≤ D.upper) := fun hh => hn (Finset.mem_Icc.mpr hh)
    simp [oscillatorySample, D.sharp_at G hL n, hx]
  have hn (n : ℤ) : ‖oscillatorySample D.u (D.length G) (D.phase G q) (D.sharp G) 0 n‖ ≤
      D.seminorm := by
    simp only [oscillatorySample, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact h.supNorm _
  have ht : (∑' n : ℤ, oscillatorySample D.u (D.length G) (D.phase G q) (D.sharp G) 0 n) =
      ∑ n ∈ Finset.Icc D.lower D.upper,
        oscillatorySample D.u (D.length G) (D.phase G q) (D.sharp G) 0 n := tsum_eq_sum hfin
  unfold TypeILine.zero TypeILine.zeroCost TypeILine.coefficient oscillatoryCompletionCoeff
  rw [ht, norm_mul, norm_div, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply div_le_div_of_nonneg_right _ hu.le
  exact (norm_sum_le _ _).trans (by
    calc
      _ ≤ ∑ _n ∈ Finset.Icc D.lower D.upper, D.seminorm := Finset.sum_le_sum fun n _ => hn n
      _ = _ := by simp [mul_comm])

/-- Apply (4.7) to the actual nonzero Fourier coefficients of the completed sum. -/
theorem typeINonzeroSource (osc : OscillatoryCompletionSpec) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : TypeILine) (G : HardBlockGeometry) (q : ℕ), D.Valid G q → ‖D.nonzero G q‖ ≤ C * D.nonzeroCost G q := by
  obtain ⟨C,hC,hMass⟩ :=
    osc.nonzeroMass (1/8) (1/4) 4 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro D G q h
  have hm := hMass D.u (D.length G) (D.phase G q) D.seminorm (D.sharp G) h.initialLength
    h.seminorm_pos (D.sharp_contDiff G) h.compactProfile h.support h.supNorm h.variation h.secondVariation
  have hw : 0 ≤ D.weil q := by unfold TypeILine.weil; positivity
  unfold TypeILine.nonzero TypeILine.nonzeroCost
  calc
    _ ≤ ∑ a ∈ (Finset.univ : Finset (ZMod D.u)).erase 0,
        ‖D.kloosterman q a * D.coefficient G q a‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ (Finset.univ : Finset (ZMod D.u)).erase 0,
        D.weil q * ‖D.coefficient G q a‖ := Finset.sum_le_sum fun a ha => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h.weilBound a (Finset.ne_of_mem_erase ha)) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hm hw).trans_eq (by ring)

/-- The short-factor pair and its retained first-Poisson origins are shared
by the two elementary terms in the second completion. -/
structure TypeIISource where
  pair : TypeIIPairData
  channel : Fin 4
  s : ℕ
  g : ℕ
  α : ℕ
  β : ℕ
  weight : ℝ → ℂ
  height : ℂ
  frequencyCutoff : ℕ
  firstPairsAt : ℕ → ℤ → Finset ((ℕ × ℤ) × (ℕ × ℤ))

def TypeIISource.simple (D : TypeIISource) (_q : ℕ) : ℂ :=
  D.pair.equalDifference D.weight + D.pair.secondZero D.weight

def TypeIISource.cost (D : TypeIISource) : ℝ :=
  ‖D.pair.equalDifference D.weight‖ + ‖D.pair.secondZero D.weight‖

/-- Möbius grouping acts on the actual retained indices before the chosen
completion is measured. The kernel contains all other factors of that source. -/
structure NumeratorGrouping where
  cutoff : ℕ
  support : Finset ℕ
  kernel : ℕ → ℂ

def NumeratorGrouping.original (D : NumeratorGrouping) : ℂ :=
  ∑ n ∈ D.support, (ArithmeticFunction.moebius n : ℂ) * D.kernel n

def NumeratorGrouping.grouped (D : NumeratorGrouping) : ℂ :=
  ∑ n ∈ D.support, ((2 * FareyGoldbach.N2QCoverageResidual.Exponents.moebiusBelow D.cutoff n -
    ((FareyGoldbach.N2QCoverageResidual.Exponents.moebiusBelow D.cutoff *
       FareyGoldbach.N2QCoverageResidual.Exponents.moebiusBelow D.cutoff) *
         (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n : ℤ) : ℂ) * D.kernel n

structure NumeratorGrouping.Valid (D : NumeratorGrouping) (G : HardBlockGeometry) (q : ℕ) : Prop where
  cutoffScale : D.cutoff = ⌈(q : ℝ) ^ (G.box.k / 2)⌉₊
  supportBound : ∀ n ∈ D.support, 0 < n ∧ n ≤ D.cutoff * D.cutoff

theorem numeratorGroupingIdentity {A : HeightAnalyticProviders} {M₁ M₂ : Mollifier} (hA : LocalAnalyticContracts A M₁ M₂)
    {D : NumeratorGrouping} {G : HardBlockGeometry} {q : ℕ} (hD : D.Valid G q) :
    D.original = D.grouped := by
  unfold NumeratorGrouping.original NumeratorGrouping.grouped
  apply Finset.sum_congr rfl
  intro n hn
  rw [hA.numerator.moebiusGrouping D.cutoff n (hD.supportBound n hn).2]

/-- These are the moving dyadic scales in the raw fourth moment and in the
collision test. They are carried by the same balanced term. -/
structure FourthMomentSlots where
  u : ℝ
  j : ℝ
  s : ℝ
  t : ℝ

def FourthMomentSlots.ratio (D : FourthMomentSlots) : ℝ := D.j * D.s / D.u

def FourthMomentSlots.majorant (D : FourthMomentSlots) (q : ℕ) (ε : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt ((q : ℝ)^ε * (D.u*D.j*D.s)^2 *
    (D.u*D.j*D.s+D.j^2*D.s^2) * (D.u*D.t^4+D.u^2*D.t^2)))

def collisionLoss (k χ : ℝ) : ℝ := (3-11*k/2)/2-χ

structure FourthMomentSlots.Valid (D : FourthMomentSlots) (G : HardBlockGeometry)
    (q : ℕ) (k χ : ℝ) : Prop where
  modulus : 1 ≤ D.u
  frequency : 1 ≤ D.j
  short : 1 ≤ D.s
  long : D.s ≤ D.t
  divisor : 0 < G.gcd
  positiveA : 0 < G.scales.A
  positiveB : 0 < G.scales.B
  positiveM : 0 < G.scales.M
  positiveN : 0 < G.scales.N
  lengthA : G.scales.A ≤ (q : ℝ)^k
  lengthB : G.scales.B ≤ (q : ℝ)^k
  heightRatio : G.scales.N / G.scales.M ≤ 4 * (q : ℝ)^(4*k-2+collisionLoss k χ)
  modulusScale : G.scales.B/G.gcd ≤ 4 * D.u
  shortScale : D.s ≤ 4 * Real.sqrt (G.scales.A/G.gcd)
  frequencyScale : D.j ≤ 4 * (q : ℝ)^χ *
    (G.scales.B^2*G.scales.N/((G.gcd : ℝ)^2*q*G.scales.M))

def numeratorWeilCost (S : DyadicScales) (q : ℕ) (ε c : ℝ) : ℝ :=
  (q : ℝ)^(-1+ε-c) * Real.sqrt S.A * S.B^2 * Real.sqrt (S.N/S.M)

def numeratorRamanujanCost (S : DyadicScales) (q : ℕ) (ε : ℝ) : ℝ :=
  (q : ℝ)^(-1+ε) * Real.sqrt (S.A*S.B) * Real.sqrt (S.N/S.M)

theorem fourthRootBound {x C P : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x)
    (h : x^4 ≤ C*P) : x ≤ Real.sqrt (Real.sqrt C) * Real.sqrt (Real.sqrt P) := by
  have hp : 0 ≤ C*P := (pow_nonneg hx _).trans h
  have hh := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)
  have hsq : x^4 = (x*x)*(x*x) := by ring
  rw [hsq, Real.sqrt_mul_self (mul_nonneg hx hx), Real.sqrt_mul_self hx,
    Real.sqrt_mul hC, Real.sqrt_mul (Real.sqrt_nonneg C)] at hh
  exact hh

/-- With the lengths of the same balanced block, the strict collision
margin makes (JS/U) at most one uniformly after the prime cutoff. -/
theorem numeratorCollisionBound {A : HeightAnalyticProviders} {M₁ M₂ : Mollifier}
    (hA : LocalAnalyticContracts A M₁ M₂) {k χ : ℝ} (hk : k < 6/11) :
    ∀ᶠ q in OddPrimeAtTop, ∀ (i : ℂ × ℕ) (G : HardBlockGeometry) (D : FourthMomentSlots),
      A.numeratorScales q i = G.scales →
      D.Valid G q k χ → D.ratio ≤ 1 := by
  obtain ⟨C,hC,hc⟩ := hA.numerator.collisionRatio k χ (collisionLoss k χ) 4 (by norm_num)
  have hpow : 0 < (3-11*k/2)/2 := by linarith
  have hcast : Tendsto (fun q : ℕ => (q : ℝ)) OddPrimeAtTop atTop :=
    tendsto_natCast_atTop_atTop.mono_left inf_le_left
  have hz := (tendsto_const_nhds (x := C)).mul
    ((tendsto_rpow_neg_atTop hpow).comp hcast)
  have hlim : ∀ᶠ (q : ℕ) in OddPrimeAtTop, C * (q : ℝ)^(-(3-11*k/2)/2) < 1 := by
    have he := hz.eventually (gt_mem_nhds (show C * (0 : ℝ) < 1 by simp))
    filter_upwards [he] with q hq
    simpa only [neg_div, Function.comp_apply] using hq
  filter_upwards [hc,hlim] with q hh hq
  intro i G D hG hD
  have hc' := hh i G.gcd D.u D.j D.s D.t
  rw [hG] at hc'
  have hratio := hc' hD.divisor hD.modulus hD.frequency hD.short hD.long hD.positiveA
    hD.positiveB hD.positiveM hD.positiveN hD.lengthA hD.lengthB hD.heightRatio
    hD.modulusScale hD.shortScale hD.frequencyScale
  have heq : 11*k/2-3+χ+collisionLoss k χ = -(3-11*k/2)/2 := by
    unfold collisionLoss
    ring
  have hd : (1 : ℝ) ≤ G.gcd := by
    exact_mod_cast (show 1 ≤ G.gcd from hD.divisor)
  have hd' := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ)<1) hd
    (by norm_num : (-3/2 : ℝ) ≤ 0)
  rw [Real.one_rpow] at hd'
  refine (hratio.trans ?_).trans hq.le
  rw [heq]
  calc
    C * (G.gcd : ℝ)^(-3/2 : ℝ) * (q : ℝ)^(-(3-11*k/2)/2)
        ≤ C * 1 * (q : ℝ)^(-(3-11*k/2)/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' hC.le) (by positivity)
    _ = _ := by rw [mul_one]

/-- The explicit size to which (4.2) applies, prior to the negative-budget
comparison. It is independent of the values of all five providers. -/
def hardSourceTarget (G : HardBlockGeometry) (q : ℕ) (ρ χ ε : ℝ) : ℝ :=
  G.poissonNorm q * (q : ℝ)^(G.localExponent ρ χ + G.box.h / 2 + |G.box.r| / 2 + ε)

structure NumeratorCompletionMatch (D : NumeratorGrouping) (G : HardBlockGeometry)
    (q : ℕ) (i : ℂ × ℕ) (A : HeightAnalyticProviders) (ρ : ℝ) : Prop where
  grouping : D.Valid G q
  scales : A.numeratorScales q i = G.scales
  cutoff : A.threshold q i = G.box.threshold ρ


/-- A block can contain many completed terms. The same nonnegative outer
weights occur in the actual comparison and in the scale calculation. -/
structure FiniteSourceComparison (count : ℕ) (value : ℂ) (source cost : ℕ → ℝ)
    (target : ℝ) : Prop where
  weighted : ∃ w : ℕ → ℝ, (∀ j ∈ Finset.range count, 0 ≤ w j) ∧
    ‖value‖ ≤ (∑ j ∈ Finset.range count, w j * source j) ∧
    (∑ j ∈ Finset.range count, w j * cost j) ≤ target

theorem FiniteSourceComparison.bound {count : ℕ} {value : ℂ}
    {source cost : ℕ → ℝ} {target C : ℝ}
    (h : FiniteSourceComparison count value source cost target) (hC : 0 ≤ C)
    (hs : ∀ j ∈ Finset.range count, source j ≤ C * cost j) : ‖value‖ ≤ C * target := by
  obtain ⟨w, hw, hv, ht⟩ := h.weighted
  calc
    _ ≤ ∑ j ∈ Finset.range count, w j * source j := hv
    _ ≤ ∑ j ∈ Finset.range count, C * (w j * cost j) := Finset.sum_le_sum fun j hj => by
      exact (mul_le_mul_of_nonneg_left (hs j hj) (hw j hj)).trans_eq (by ring)
    _ = C * ∑ j ∈ Finset.range count, w j * cost j := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left ht hC

/-- The actual Kloosterman arguments and test function retained after the
second Poisson completion. -/
structure SpectralBlockTerm where
  level : ℕ
  left : ℤ
  right : ℤ
  test : ℝ → ℂ

def SpectralBlockTerm.valid (K : SpectralBlockTerm) : Prop :=
  SpectralInput K.level K.left K.right K.test

/-- These are the actual regular, exceptional and continuous traces from
inverse Kuznetsov. The density and diagonal budgets are real majorants. -/
def SpectralBlockTerm.value (K : SpectralBlockTerm) (A : HeightAnalyticProviders)
    (P : ℕ) (c : Option SpectralArithmeticComponent) (i : Fin 3) : ℂ :=
  A.spectral K.level P K.left K.right K.test c i

def SpectralBlockTerm.cost (K : SpectralBlockTerm) (A : HeightAnalyticProviders) (P : ℕ)
    (c : Option SpectralArithmeticComponent) (i : Fin 3) : ℝ :=
  let d := A.spectralData K.level P K.left K.right K.test c
  ![spectralDensityCost d K.level K.test + spectralDiagonalCost d K.level K.test,
    spectralExceptionalLengthCost d K.level K.test + spectralExceptionalUnitCost d K.level K.test,
    spectralContinuousCost A.besselRegular A.continuousOne A.continuousTwo d K.level K.test] i

theorem SpectralBlockTerm.traceIdentity (K : SpectralBlockTerm) (A : HeightAnalyticProviders)
    {M₁ M₂ : Mollifier} (hA : LocalAnalyticContracts A M₁ M₂) (P : ℕ)
    (hK : K.valid) (hP : 0 < P) (hcop : Nat.Coprime P K.level) (hdiv : P ∣ K.left.natAbs) :
    kuzGeometric K.level K.left K.right K.test =
      ∑ c ∈ spectralAllComponents K.level P, ∑ i : Fin 3, K.value A P c i :=
  hA.spectrum.inverseKuznetsov K.level P K.left K.right K.test hK hP hcop hdiv

/-- The inverse trace sums only components supported by its two coefficient slots. -/
theorem SpectralBlockTerm.traceIdentity_supported (K : SpectralBlockTerm)
    (A : HeightAnalyticProviders) {M₁ M₂ : Mollifier} (hA : LocalAnalyticContracts A M₁ M₂)
    (P : ℕ) (hK : K.valid) (hP : 0 < P) (hcop : Nat.Coprime P K.level)
    (hdiv : P ∣ K.left.natAbs) :
    kuzGeometric K.level K.left K.right K.test =
      ∑ c ∈ spectralSupportedComponents K.level P K.left K.right, ∑ i : Fin 3, K.value A P c i :=
  hA.spectrum.inverseKuznetsov_supported K.level P K.left K.right K.test hK hP hcop hdiv

/-- The regular singleton norm is bounded by the sum of its two positive
costs, using the actual regular spectrum and the two dyadic layer sums. -/
theorem regularSpectrumParts {A : HeightAnalyticProviders} {M₁ M₂ : Mollifier}
    (hA : LocalAnalyticContracts A M₁ M₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : SpectralBlockTerm) (P : ℕ) (c : Option SpectralArithmeticComponent),
      SpectralComponentInput K.level P K.left K.right K.test c →
      ‖K.value A P c 0‖ ≤ C * K.cost A P c 0 := by
  obtain ⟨C, hC, h⟩ := regularSpectrumSplit hA.spectrum
  exact ⟨C, hC, fun K P c hK => (h K.level P K.left K.right K.test c hK).2⟩

/-- At U = 1, the exceptional singleton norm pays the length and unit
costs. Both include the exceptional Bessel factor, and neither includes Z. -/
theorem exceptionalSpectrumParts {A : HeightAnalyticProviders} {M₁ M₂ : Mollifier}
    (hA : LocalAnalyticContracts A M₁ M₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : SpectralBlockTerm) (P : ℕ) (c : Option SpectralArithmeticComponent),
      SpectralComponentInput K.level P K.left K.right K.test c →
      ‖K.value A P c 1‖ ≤ C * K.cost A P c 1 := by
  obtain ⟨S,hS,hSieve⟩ := hA.spectrum.sieveSquares
  obtain ⟨E,hE,hKernel⟩ := hA.spectrum.exceptionalFactor
  refine ⟨E*S, mul_pos hE hS, ?_⟩
  intro K P c hK
  let d := A.spectralData K.level P K.left K.right K.test c
  have hdat := hA.spectrum.localDataValid K.level P K.left K.right K.test c hK
  have hY : 0 < d.Y := hdat.1
  have hD₁ : 0 ≤ d.D₁ := hdat.2.2.2.1
  have hD₂ : 0 ≤ d.D₂ := hdat.2.2.2.2.1
  have hs := hSieve 1 d.D₁ d.D₂ le_rfl hD₁ hD₂
  have hSplit := spectralSieveProduct le_rfl hD₁ hD₂ hS.le hs.2.1 hs.2.2.2
  simp only [one_pow, one_mul] at hSplit
  have hParts := mul_le_mul (hKernel d.Y hY) hSplit
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
  refine (hA.spectrum.exceptionalBranch K.level P K.left K.right K.test c hK).trans ?_
  calc
    spectralExceptionalCost A.besselExceptional A.sieveOne A.sieveTwo d K.level K.test
      = (d.liftNorm K.level * spectralTestNorm K.test) *
        (‖A.besselExceptional d.Y‖ *
          (Real.sqrt (A.sieveOne 1 d.D₁) * Real.sqrt (A.sieveTwo 1 d.D₂))) := by
        unfold spectralExceptionalCost
        ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hParts
      (mul_nonneg (norm_nonneg _) (spectralTestNorm_nonneg _))).trans_eq (by
      change _ = E * S * (spectralExceptionalLengthCost d K.level K.test +
        spectralExceptionalUnitCost d K.level K.test)
      simp only [spectralExceptionalLengthCost, spectralExceptionalUnitCost, SpectralLocalData.liftNorm, d]
      ring)

/-- A uniform bound for each actual spectral singleton trace. -/
theorem spectralHardTermBound {A : HeightAnalyticProviders} {M₁ M₂ : Mollifier}
    (hA : LocalAnalyticContracts A M₁ M₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : SpectralBlockTerm) (P : ℕ) (c : Option SpectralArithmeticComponent) (i : Fin 3),
      SpectralComponentInput K.level P K.left K.right K.test c →
      ‖K.value A P c i‖ ≤ C * K.cost A P c i := by
  obtain ⟨S,hS,hRegular⟩ := regularSpectrumParts hA
  obtain ⟨E,hE,hExceptional⟩ := exceptionalSpectrumParts hA
  refine ⟨S+E+1, by linarith, ?_⟩
  intro K P c i hK
  have grow {D : ℝ} {i : Fin 3} (hD : 0 < D) (hC : D ≤ S+E+1)
      (h : ‖K.value A P c i‖ ≤ D * K.cost A P c i) : ‖K.value A P c i‖ ≤ (S+E+1) * K.cost A P c i :=
    h.trans (mul_le_mul_of_nonneg_right hC
      ((mul_nonneg_iff_of_pos_left hD).mp ((norm_nonneg _).trans h)))
  fin_cases i
  · exact grow hS (by linarith) (hRegular K P c hK)
  · exact grow hE (by linarith) (hExceptional K P c hK)
  · exact grow zero_lt_one (by linarith) (by
      change ‖K.value A P c 2‖ ≤ 1 * K.cost A P c 2
      rw [one_mul]
      exact (hA.spectrum.continuousBranch K.level P K.left K.right K.test c hK).2)

/-- The computed oldform context and returned level inhabit the actual
raw dyads used by the finite spectral budget. -/
structure SpectralBlockTerm.inRawDyads (K : SpectralBlockTerm) (d : SpectralLocalData)
    (q : ℕ) (R : RawSpectralBox) : Prop where
  level : (K.level : ℝ) ∈ Set.Icc ((q : ℝ)^R.q/2) (2*(q : ℝ)^R.q)
  primitive :
    (d.Q₀ : ℝ) ∈ Set.Icc ((q : ℝ)^R.q0/2) (2*(q : ℝ)^R.q0)
  dilationOne :
    (d.u₀ : ℝ) ∈ Set.Icc ((q : ℝ)^R.u0/2) (2*(q : ℝ)^R.u0)
  dilationTwo :
    (d.v₀ : ℝ) ∈ Set.Icc ((q : ℝ)^R.v0/2) (2*(q : ℝ)^R.v0)
  hecke :
    (d.heckeDivisor : ℝ) ∈ Set.Icc ((q : ℝ)^R.rm/2) (2*(q : ℝ)^R.rm)

/-- The transformed test in (5.2), with the Poisson frequency evaluated
against the short profile at the modulus determined by the long variable. -/
def SecondPoissonSpectralTerm.sharpWeight (D : SecondPoissonSpectralTerm)
    (G : HardBlockGeometry) (x x' y : ℝ) : ℂ :=
  if 0 < x ∧ 0 < x' ∧ 0 < y then
    let z := Real.sqrt (x * x') / y
    let sign : ℝ := if D.frequency < 0 then -1 else 1
    D.differenceCutoff x * D.frequencyCutoff x' * D.longProfile z *
      logFourier D.shortProfile
        (sign * (D.frequencyScale * (G.scales.A / G.gcd) / D.modulusScale) * x' / z)
  else 0

def SecondPoissonSpectralTerm.trace (D : SecondPoissonSpectralTerm) (G : HardBlockGeometry) :
    SpectralBlockTerm :=
  let Y := typeIIBesselScale D.modulusScale D.pair.P D.differenceScale D.frequencyScale
  ⟨D.pair.Q, (D.pair.P : ℤ) * D.difference.natAbs,
    if D.difference < 0 then -D.frequency else D.frequency,
    typeIISeparatedProfile Y (D.sharpWeight G) D.ξ D.ξ'⟩

def inSpectralDyad (value : ℝ) (q : ℕ) (e : ℝ) : Prop :=
  value ∈ Set.Icc ((q : ℝ)^e / 2) (2 * (q : ℝ)^e)

/-- The completed indices, long moduli and separated scales belong to
this block's retained nonzero modes. -/
structure SecondPoissonSpectralTerm.inBlock
    (D : SecondPoissonSpectralTerm) (G : HardBlockGeometry) (q : ℕ) (R : RawSpectralBox) : Prop where
  differenceRetained : D.difference ∈ D.pair.deltaSupport.erase 0
  frequencyNonzero : D.frequency ≠ 0
  longModuli : ∀ m₀ ∈ D.pair.longSupport, 0 < m₀ ∧
    ((D.pair.Q * m₀ : ℕ) : ℝ) ∈ Set.Icc (D.modulusScale / 2) (2 * D.modulusScale) ∧
    D.pair.longWeight m₀ = D.longProfile ((D.pair.Q : ℝ) * m₀ / D.modulusScale)
  differenceSize : (D.difference.natAbs : ℝ) ∈ Set.Icc (D.differenceScale / 2) (2 * D.differenceScale)
  frequencySize : (D.frequency.natAbs : ℝ) ∈ Set.Icc (D.frequencyScale / 2) (2 * D.frequencyScale)
  differenceDyad : inSpectralDyad D.differenceScale q R.xv
  frequencyDyad : inSpectralDyad D.frequencyScale q R.kv
  modulusDyad : inSpectralDyad D.modulusScale q (R.q + R.b - R.t)
  numeratorDyad : inSpectralDyad D.pair.P q (1 - R.s)
  pairFactors : 0 < D.s ∧ 0 < D.g ∧ Nat.Coprime D.α D.β ∧
    D.pair.P * D.s = q ∧ D.pair.Q = D.g * D.α * D.β ∧
    Nat.Coprime D.pair.P D.pair.Q ∧ inSpectralDyad D.s q R.s ∧ inSpectralDyad D.g q R.g ∧
    inSpectralDyad (G.shortFactorLength / (D.s * D.g : ℕ)) q (R.t - R.s - R.g)
  longRetained : D.longIndex ∈ D.pair.longSupport
  longSupportExact : ∀ m₀ : ℕ, 0 < m₀ →
    (m₀ ∈ D.pair.longSupport ↔ D.longProfile ((D.pair.Q : ℝ) * m₀ / D.modulusScale) ≠ 0)
  shortProfileBound : ∀ u : ℝ, ‖D.shortProfile u‖ ≤ 1

/-- Every retained term is in the five natural dyadic intervals specified
by its key. In particular an active key is shared only by compatible scales. -/
theorem SecondPoissonSpectralTerm.spectralSubdyad_intervals {D : SecondPoissonSpectralTerm}
    {G : HardBlockGeometry} {q : ℕ} {R : RawSpectralBox} (hq : 0 < q) (h : D.inBlock G q R) :
    let sub := D.spectralSubdyad
    D.s ∈ Set.Ico (2^sub.1) (2^(sub.1+1)) ∧
      D.g ∈ Set.Ico (2^sub.2.1) (2^(sub.2.1+1)) ∧
      D.difference.natAbs ∈ Set.Ico (2^sub.2.2.1) (2^(sub.2.2.1+1)) ∧
      D.frequency.natAbs ∈ Set.Ico (2^sub.2.2.2.1) (2^(sub.2.2.2.1+1)) ∧
      D.pair.Q * D.longIndex ∈ Set.Ico (2^sub.2.2.2.2) (2^(sub.2.2.2.2+1)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hmod : 0 < D.modulusScale :=
    (half_pos (Real.rpow_pos_of_pos hqR _)).trans_le h.modulusDyad.1
  have hlong : 0 < D.pair.Q * D.longIndex := by
    have hR : (0 : ℝ) < (D.pair.Q * D.longIndex : ℕ) :=
      (half_pos hmod).trans_le (h.longModuli _ h.longRetained).2.1.1
    exact_mod_cast hR
  exact ⟨spectralSubdyad_natInterval h.pairFactors.1,
    spectralSubdyad_natInterval h.pairFactors.2.1,
    spectralSubdyad_natInterval (Int.natAbs_pos.mpr (Finset.mem_erase.mp h.differenceRetained).1),
    spectralSubdyad_natInterval (Int.natAbs_pos.mpr h.frequencyNonzero),
    spectralSubdyad_natInterval hlong⟩

/-- The five raw dyad exponents are at most one on the residual branch. -/
theorem rawSpectralSubdyad_exponents_le_one {B : ResidualBox} {R : RawSpectralBox}
    {lam χ δ : ℝ} (hres : ResidualHyp B lam χ δ) (hRaw : RawSpectralAdmissible R χ)
    (hfreq : 4*lam+χ ≤ 1/11) (hsep : lam+χ/4+δ ≤ 3/22)
    (ha : R.a = B.a') (hb : R.b = B.b') (hj : R.j = B.j) (ht : R.t ≤ B.b'/2) :
    R.s ≤ 1 ∧ R.g ≤ 1 ∧ R.xv ≤ 1 ∧ R.kv ≤ 1 ∧ R.q+R.b-R.t ≤ 1 := by
  obtain ⟨_,_,_,_,_,_,hA,_,_,hJ,_,_⟩ := marginStability (ρ₀ := 0) hres
  have ht₀ : 0 ≤ R.t := by linarith only [hRaw.short_le,hRaw.s_nonneg,hRaw.g_nonneg]
  have hbmax : B.b' ≤ 6/11 := by
    unfold ResidualBox.b' ResidualBox.b
    linarith only [hres.khi,hres.hy,hres.hdd]
  have he : B.e ≤ 1/44 := by
    unfold ResidualBox.e heightE
    linarith only [hres.khi]
  have hlo := residualLossLower hres.khi hres.hx hres.hy
  have hLamLower : -(1/44 : ℝ) ≤ lam := by
    linarith only [hlo,he,hres.hE,hres.hx,hres.hy,le_min hres.hx hres.hy,le_abs_self B.r,abs_nonneg B.r]
  have hχ : χ ≤ 2/11 := by linarith only [hLamLower,hfreq]
  have ha₀ : 0 ≤ R.a := by linarith only [ha,hA,hsep,ht,ht₀]
  have hj' : R.j ≤ B.b'/2 := by linarith only [hj,hJ,hfreq]
  have hx := hRaw.xv_le
  have hK := hRaw.kv_le
  unfold RawSpectralBox.x0 at hx
  unfold RawSpectralBox.k0 at hK
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [hRaw.short_le,hRaw.g_nonneg,ht,hbmax]
  · linarith only [hRaw.short_le,hRaw.s_nonneg,ht,hbmax]
  · linarith only [hx,hj',ht,hbmax,hRaw.s_nonneg,hRaw.g_nonneg]
  · linarith only [hK,hb,ht,hbmax,ha₀,hχ,hRaw.s_nonneg,hRaw.g_nonneg]
  · unfold RawSpectralBox.q
    linarith only [hb,ht,hbmax,hRaw.s_nonneg,hRaw.g_nonneg]

/-- Actual positive indices have a common explicit polynomial bound. -/
theorem secondPoissonSpectralTerm_polynomial_bounds {D : SecondPoissonSpectralTerm}
    {G : HardBlockGeometry} {q : ℕ} {R : RawSpectralBox} (hq : 1 ≤ q)
    (hExp : R.s ≤ 1 ∧ R.g ≤ 1 ∧ R.xv ≤ 1 ∧ R.kv ≤ 1 ∧ R.q+R.b-R.t ≤ 1)
    (hD : D.inBlock G q R) :
    D.s ≤ 4*q ∧ D.g ≤ 4*q ∧ D.difference.natAbs ≤ 4*q ∧
      D.frequency.natAbs ≤ 4*q ∧ D.pair.Q*D.longIndex ≤ 4*q := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : 0 ≤ (q : ℝ) := by positivity
  have hp {e : ℝ} (he : e ≤ 1) : (q : ℝ)^e ≤ q :=
    (Real.rpow_le_rpow_of_exponent_le hq' he).trans_eq (Real.rpow_one _)
  have direct {v : ℝ} {e : ℝ} (he : e ≤ 1) (hv : inSpectralDyad v q e) : v ≤ 4*(q : ℝ) := by
    linarith only [hv.2,hp he,hqp]
  have through {v scale : ℝ} {e : ℝ} (he : e ≤ 1) (hscale : inSpectralDyad scale q e)
      (hv : v ≤ 2*scale) : v ≤ 4*(q : ℝ) := by
    linarith only [hv,hscale.2,hp he]
  obtain ⟨_,_,_,_,_,_,hs,hg,_⟩ := hD.pairFactors
  obtain ⟨hse,hge,hxe,hke,hme⟩ := hExp
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact_mod_cast direct hse hs
  · exact_mod_cast direct hge hg
  · exact_mod_cast through hxe hD.differenceDyad hD.differenceSize.2
  · exact_mod_cast through hke hD.frequencyDyad hD.frequencySize.2
  · exact_mod_cast through hme hD.modulusDyad (hD.longModuli _ hD.longRetained).2.1.2

private theorem spectral_index_log2_lt {n q : ℕ} (hq : 1 ≤ q) (hn : n ≤ 4*q) :
    n.log2 < q.log2+3 := by
  by_cases hz : n = 0
  · simp [hz]
  have hq₂ : 2*q ≠ 0 := by omega
  have hq₄ : 4*q ≠ 0 := by omega
  have hlog : n.log2 ≤ (4*q).log2 :=
    (Nat.le_log2 hq₄).mpr ((Nat.log2_self_le hz).trans hn)
  rw [show 4*q = 2*(2*q) by omega, Nat.log2_two_mul hq₂,
    Nat.log2_two_mul (by omega : q ≠ 0)] at hlog
  omega

/-- A five-dimensional dyad label rectangle contains all active subgroups. -/
theorem spectralSubdyads_card_le {S : SecondPoissonSpectralBlock} {G : HardBlockGeometry}
    {q : ℕ} {χ lam δ : ℝ} (hq : 5 ≤ q) (hres : ResidualHyp G.box lam χ δ)
    (hfreq : 4*lam+χ ≤ 1/11) (hsep : lam+χ/4+δ ≤ 3/22)
    (group : TypeIIDyad) (RAt : SpectralSubdyad → RawSpectralBox)
    (hR : ∀ sub ∈ S.spectralSubdyads, RawSpectralAdmissible (RAt sub) χ ∧
      (RAt sub).a = G.box.a' ∧ (RAt sub).b = G.box.b' ∧ (RAt sub).j = G.box.j ∧
      (RAt sub).t = (G.withTypeIIDyad q group .typeIIElementary).box.t ∧
      ∀ j ∈ Finset.range (S.restrictToSubdyad sub).count,
        ((S.restrictToSubdyad sub).term j).inBlock
          (G.withTypeIIDyad q group (.spectrum (RAt sub))) q (RAt sub)) :
    S.spectralSubdyads.card ≤ 243 * (q.log2+1)^5 := by
  classical
  let labels := Finset.range (q.log2+3)
  let keys := labels.product (labels.product (labels.product (labels.product labels)))
  have hSubset : S.spectralSubdyads ⊆ keys := by
    intro sub hsub
    obtain ⟨j,hj₀,hKey⟩ := SecondPoissonSpectralBlock.mem_spectralSubdyads.mp hsub
    obtain ⟨sub',⟨_,hCover⟩,_⟩ := SecondPoissonSpectralBlock.spectralSubdyad_partition (S := S) hj₀
    obtain ⟨i,⟨hi,hIndex⟩,_⟩ := hCover
    have hKey' := (Finset.mem_filter.mp
      (SecondPoissonSpectralBlock.subdyadOriginalIndex_mem (S := S) hi)).2
    rw [hIndex] at hKey'
    have hEq : sub' = sub := hKey'.symm.trans hKey
    rw [hEq] at hi hIndex
    have hTerm : (S.restrictToSubdyad sub).term i = S.term j := congrArg S.term hIndex
    obtain ⟨hRaw,ha,hb,hj,ht,hIn⟩ := hR sub hsub
    have htle : (RAt sub).t ≤ G.box.b'/2 := by
      rw [ht]
      exact (typeIIGroupGeometry_exponents hq hres hfreq group .typeIIElementary).2.2
    obtain ⟨hs,hg,hx,hk,hm⟩ := secondPoissonSpectralTerm_polynomial_bounds (by omega : 1 ≤ q)
      (rawSpectralSubdyad_exponents_le_one hres hRaw hfreq hsep ha hb hj htle) (hIn i hi)
    rw [hTerm] at hs hg hx hk hm
    rw [← hKey]
    have hq' : 1 ≤ q := by omega
    change (S.term j).spectralSubdyad ∈ labels.product (labels.product (labels.product (labels.product labels)))
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (spectral_index_log2_lt hq' hs),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (spectral_index_log2_lt hq' hg),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (spectral_index_log2_lt hq' hx),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (spectral_index_log2_lt hq' hk),
            Finset.mem_range.mpr (spectral_index_log2_lt hq' hm)⟩⟩⟩⟩
  calc
    S.spectralSubdyads.card ≤ keys.card := Finset.card_le_card hSubset
    _ = (q.log2+3)^5 := by
      let labels₂ := labels.product labels
      let labels₃ := labels.product labels₂
      let labels₄ := labels.product labels₃
      have hlabels : labels.card = q.log2+3 := Finset.card_range _
      have h₂ : labels₂.card = labels.card*labels.card := Finset.card_product labels labels
      have h₃ : labels₃.card = labels.card*labels₂.card := Finset.card_product labels labels₂
      have h₄ : labels₄.card = labels.card*labels₃.card := Finset.card_product labels labels₃
      calc
        _ = labels.card*labels₄.card := Finset.card_product labels labels₄
        _ = _ := by rw [h₄, h₃, h₂, hlabels]; ring
    _ ≤ (3*(q.log2+1))^5 := Nat.pow_le_pow_left (by omega) 5
    _ = 243*(q.log2+1)^5 := by norm_num [mul_pow]

/-- Counting spectral subdyads costs one arbitrarily small power of q. -/
theorem spectralSubdyads_card_eventually_le {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ, 0 < N ∧ ∀ᶠ q : ℕ in OddPrimeAtTop, ∀ S : SecondPoissonSpectralBlock,
      S.spectralSubdyads.card ≤ 243*(q.log2+1)^5 →
      (S.spectralSubdyads.card : ℝ) ≤ N*(q : ℝ)^ε := by
  let c := 1 + (Real.log 2)⁻¹
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨243*c^5, by positivity, ?_⟩
  have hsmall := (isLittleO_log_rpow_rpow_atTop ((5 : ℕ) : ℝ) hε).bound (by norm_num : 0 < (1 : ℝ))
  have hcast : Tendsto (fun q : ℕ => (q : ℝ)) OddPrimeAtTop atTop :=
    tendsto_natCast_atTop_atTop.mono_left inf_le_left
  filter_upwards [hcast.eventually hsmall, eventually_ell_one, eventually_five_le] with q hsmall hℓ hq
  intro S hCard
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hN : (2 : ℝ)^q.log2 ≤ (q : ℝ) := by
    exact_mod_cast Nat.log2_self_le (by omega : q ≠ 0)
  have hLog := Real.log_le_log (by positivity : 0 < (2 : ℝ)^q.log2) hN
  rw [Real.log_pow] at hLog
  have hNle : (q.log2 : ℝ)+1 ≤ c*ell q := by
    have h₁ : (q.log2 : ℝ) ≤ ell q / Real.log 2 := (le_div_iff₀ hlogTwo).mpr hLog
    dsimp only [c]
    rw [add_mul, one_mul, inv_mul_eq_div]
    linarith only [h₁,hℓ]
  have hPow : ell q ^ (5 : ℕ) ≤ (q : ℝ)^ε := by
    have hAbs : |Real.log (q : ℝ) ^ (5 : ℕ)| ≤ (q : ℝ)^ε := by
      simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hq₀.le ε),
        one_mul] using hsmall
    exact (le_abs_self _).trans hAbs
  have hCcast : (S.spectralSubdyads.card : ℝ) ≤ 243*((q.log2 : ℝ)+1)^5 := by
    exact_mod_cast hCard
  calc
    _ ≤ _ := hCcast
    _ ≤ 243*(c*ell q)^5 := by gcongr
    _ = (243*c^5)*ell q^5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)

/-- The four arithmetic labels stay within a logarithmic rectangle.
The extra label covers the continuous spectrum. -/
theorem spectralArithmeticDyads_card_le {S : SecondPoissonSpectralBlock}
    {G : HardBlockGeometry} {q : ℕ} {R : RawSpectralBox} (hq : 1 ≤ q)
    (hExp : R.s ≤ 1 ∧ R.g ≤ 1 ∧ R.xv ≤ 1 ∧ R.kv ≤ 1 ∧ R.q+R.b-R.t ≤ 1)
    (hBlock : ∀ j ∈ Finset.range S.count, (S.term j).inBlock G q R) :
    S.arithmeticDyads.card ≤ 1+81*(q.log2+1)^4 := by
  classical
  let I := Finset.range (q.log2+3)
  let I₂ := I.product I
  let I₃ := I.product I₂
  let I₄ := I.product I₃
  let labels := insert none (I₄.image some)
  have hSubset : S.arithmeticDyads ⊆ labels := by
    intro tag ht
    rcases SecondPoissonSpectralBlock.mem_arithmeticDyads.mp ht with rfl | ⟨j,hj,ht⟩
    · exact Finset.mem_insert_self _ _
    have hD := hBlock j hj
    let D := S.term j
    have hQ : D.pair.Q ≤ 4*q := by
      have hl := (hD.longModuli D.longIndex hD.longRetained).1
      exact (Nat.le_mul_of_pos_right _ hl).trans (secondPoissonSpectralTerm_polynomial_bounds hq hExp hD).2.2.2.2
    have hP : D.pair.P ≤ 4*q := by
      obtain ⟨hs,_,_,hprod,_⟩ := hD.pairFactors
      have hp : D.pair.P ≤ q := (Nat.le_mul_of_pos_right _ hs).trans_eq hprod
      omega
    change tag ∈ (spectralAllComponents D.pair.Q D.pair.P).image spectralComponentDyad at ht
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ht
    rcases c with _ | c
    · exact Finset.mem_insert_self _ _
    have hcm := mem_spectralAllComponents_some.mp hc
    obtain ⟨hq₀,hu,hv,hr⟩ := spectralArithmeticComponent_le hcm
    apply Finset.mem_insert_of_mem
    refine Finset.mem_image.mpr ⟨c.dyad, ?_, rfl⟩
    change c.dyad ∈ I.product (I.product (I.product I))
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (spectral_index_log2_lt hq (hq₀.trans hQ)),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (spectral_index_log2_lt hq (hu.trans hQ)),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (spectral_index_log2_lt hq (hv.trans hQ)),
          Finset.mem_range.mpr (spectral_index_log2_lt hq (hr.trans hP))⟩⟩⟩
  have hI : I.card = q.log2+3 := Finset.card_range _
  have h₂ : I₂.card = I.card*I.card := Finset.card_product I I
  have h₃ : I₃.card = I.card*I₂.card := Finset.card_product I I₂
  have h₄ : I₄.card = I.card*I₃.card := Finset.card_product I I₃
  have hProd : I₄.card = (q.log2+3)^4 := by rw [h₄,h₃,h₂,hI]; ring
  calc
    _ ≤ labels.card := Finset.card_le_card hSubset
    _ ≤ (I₄.image some).card+1 := Finset.card_insert_le _ _
    _ ≤ I₄.card+1 := Nat.add_le_add_right Finset.card_image_le _
    _ = 1+(q.log2+3)^4 := by rw [hProd, add_comm]
    _ ≤ 1+(3*(q.log2+1))^4 := Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) 4) 1
    _ = _ := by norm_num [mul_pow]

/-- The primitive-level and oldform dyad sum has an independent
arbitrarily small power allowance. -/
theorem spectralArithmeticDyads_card_eventually_le {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ, 0 < N ∧ ∀ᶠ q : ℕ in OddPrimeAtTop, ∀ S : SecondPoissonSpectralBlock,
      S.arithmeticDyads.card ≤ 1+81*(q.log2+1)^4 →
      (S.arithmeticDyads.card : ℝ) ≤ N*(q : ℝ)^ε := by
  let c := 1 + (Real.log 2)⁻¹
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨1+81*c^4, by positivity, ?_⟩
  have hsmall := (isLittleO_log_rpow_rpow_atTop ((4 : ℕ) : ℝ) hε).bound (by norm_num : 0 < (1 : ℝ))
  have hcast : Tendsto (fun q : ℕ => (q : ℝ)) OddPrimeAtTop atTop :=
    tendsto_natCast_atTop_atTop.mono_left inf_le_left
  filter_upwards [hcast.eventually hsmall, eventually_ell_one, eventually_five_le] with q hsmall hℓ hq
  intro S hCard
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hN : (2 : ℝ)^q.log2 ≤ (q : ℝ) := by
    exact_mod_cast Nat.log2_self_le (by omega : q ≠ 0)
  have hLog := Real.log_le_log (by positivity : 0 < (2 : ℝ)^q.log2) hN
  rw [Real.log_pow] at hLog
  have hNle : (q.log2 : ℝ)+1 ≤ c*ell q := by
    have h₁ : (q.log2 : ℝ) ≤ ell q / Real.log 2 := (le_div_iff₀ hlogTwo).mpr hLog
    dsimp only [c]
    rw [add_mul, one_mul, inv_mul_eq_div]
    linarith only [h₁,hℓ]
  have hPow : ell q ^ (4 : ℕ) ≤ (q : ℝ)^ε := by
    have hAbs : |Real.log (q : ℝ) ^ (4 : ℕ)| ≤ (q : ℝ)^ε := by
      simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hq₀.le ε),
        one_mul] using hsmall
    exact (le_abs_self _).trans hAbs
  have hCcast : (S.arithmeticDyads.card : ℝ) ≤ 1+81*((q.log2 : ℝ)+1)^4 := by
    exact_mod_cast hCard
  calc
    _ ≤ _ := hCcast
    _ ≤ 1+81*(c*ell q)^4 := by gcongr
    _ ≤ (1+81*c^4)*ell q^4 := by
      rw [mul_pow, add_mul, one_mul, mul_assoc]
      exact add_le_add (one_le_pow₀ hℓ) le_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)

/-- The level-17 trace contributes both primitive-level labels to its
canonical partition, and the two components cannot share a raw box. -/
theorem spectralPrimitiveSeventeenSeparateArithmeticDyads {S : SecondPoissonSpectralBlock}
    {j : ℕ} (hj : j ∈ Finset.range S.count)
    (hQ : (S.term j).pair.Q = 17) (hP : (S.term j).pair.P = 1) :
    let a : Option SpectralArithmeticComponent := some ⟨1,1,1,1⟩
    let b : Option SpectralArithmeticComponent := some ⟨17,1,1,1⟩
    spectralComponentDyad a ∈ S.arithmeticDyads ∧
    spectralComponentDyad b ∈ S.arithmeticDyads ∧
    spectralComponentDyad a ≠ spectralComponentDyad b ∧
    ∀ (q : ℕ) (R : RawSpectralBox),
      ¬ (inSpectralDyad 1 q R.q0 ∧ inSpectralDyad 17 q R.q0) := by
  obtain ⟨ha,hb,hab,_⟩ := spectralPrimitiveLevelsAtSeventeen
  have htag (c : Option SpectralArithmeticComponent) (hc : c ∈ spectralAllComponents 17 1) :
      spectralComponentDyad c ∈ S.arithmeticDyads := by
    apply S.termArithmeticDyads_subset hj
    unfold SecondPoissonSpectralTerm.arithmeticDyads
    rw [hQ,hP]
    exact Finset.mem_image.mpr ⟨c,hc,rfl⟩
  refine ⟨htag _ ha,htag _ hb,hab,?_⟩
  rintro q R ⟨h₁,h₁₇⟩
  have hlo : (q : ℝ)^R.q0 / 2 ≤ 1 := h₁.1
  have hhi : (17 : ℝ) ≤ 2*(q : ℝ)^R.q0 := h₁₇.2
  linarith only [hlo,hhi]

/-- A spectral dyad with the fixed comparison constants cannot contain 17 and 1. -/
theorem spectralSeventeenOneIncompatible (q : ℕ) (e : ℝ) :
    ¬ (inSpectralDyad 17 q e ∧ inSpectralDyad 1 q e) := by
  rintro ⟨h₁,h₂⟩
  have hUpper : 17 ≤ 2*(q : ℝ)^e := h₁.2
  have hLower : (q : ℝ)^e/2 ≤ 1 := h₂.1
  linarith only [hUpper,hLower]

/-- Pairing short factors (17,17) and (17,19) forces different spectral
subdyads, even though all short factors come from one Type II dyad. -/
theorem spectralSeventeenOneSeparateSubdyads {S : SecondPoissonSpectralBlock} {j k : ℕ}
    (hj : j ∈ Finset.range S.count) (hk : k ∈ Finset.range S.count)
    (hD : (S.term j).g = Nat.gcd 17 17) (hE : (S.term k).g = Nat.gcd 17 19) :
    (S.term j).spectralSubdyad ∈ S.spectralSubdyads ∧
    (S.term k).spectralSubdyad ∈ S.spectralSubdyads ∧
    (S.term j).spectralSubdyad ≠ (S.term k).spectralSubdyad := by
  refine ⟨SecondPoissonSpectralBlock.mem_spectralSubdyads.mpr ⟨j,hj,rfl⟩,
    SecondPoissonSpectralBlock.mem_spectralSubdyads.mpr ⟨k,hk,rfl⟩, ?_⟩
  intro h
  have hG := congrArg (fun sub : SpectralSubdyad => sub.2.1) h
  change (S.term j).g.log2 = (S.term k).g.log2 at hG
  rw [hD,hE] at hG
  exact (show (Nat.gcd 17 17).log2 ≠ (Nat.gcd 17 19).log2 by decide) hG

theorem spectralSeventeenOneNoSharedBox {D E : SecondPoissonSpectralTerm}
    {G : HardBlockGeometry} {q : ℕ} {R : RawSpectralBox}
    (hD : D.g = Nat.gcd 17 17) (hE : E.g = Nat.gcd 17 19) :
    ¬ (D.inBlock G q R ∧ E.inBlock G q R) := by
  rintro ⟨hBlockD,hBlockE⟩
  obtain ⟨_,_,_,_,_,_,_,hG₁,_⟩ := hBlockD.pairFactors
  obtain ⟨_,_,_,_,_,_,_,hG₂,_⟩ := hBlockE.pairFactors
  rw [hD, show Nat.gcd 17 17 = 17 by decide] at hG₁
  rw [hE, show Nat.gcd 17 19 = 1 by decide] at hG₂
  exact spectralSeventeenOneIncompatible q R.g ⟨hG₁, by simpa only [Nat.cast_one] using hG₂⟩

/-- The spectral provider uses the Hecke numerator from this completed term. -/
def SecondPoissonSpectralTerm.matchesSpectralData (D : SecondPoissonSpectralTerm)
    (A : HeightAnalyticProviders) (G : HardBlockGeometry)
    (c : Option SpectralArithmeticComponent) : Prop :=
  let K := D.trace G
  (A.spectralData K.level D.pair.P K.left K.right K.test c).P = D.pair.P

/-- The matched singleton scales lie in the original dyads of (5.13)–(5.14).
Their density is bounded by the dyadic product with a fixed constant. -/
theorem SecondPoissonSpectralTerm.lengthsInDyads {D : SecondPoissonSpectralTerm}
    {A : HeightAnalyticProviders} {G : HardBlockGeometry} {q : ℕ} {R : RawSpectralBox}
    {c : Option SpectralArithmeticComponent}
    (hBlock : D.inBlock G q R) (hMatch : D.matchesSpectralData A G c)
    (hValid : let K := D.trace G
      (A.spectralData K.level D.pair.P K.left K.right K.test c).Valid K.level K.left K.right K.test) :
    let K := D.trace G
    let d := A.spectralData K.level D.pair.P K.left K.right K.test c
    d.continuousLength₁ ∈ Set.Icc (D.differenceScale / 2) (2 * D.differenceScale) ∧
      d.continuousLength₂ ∈ Set.Icc (D.frequencyScale / 2) (2 * D.frequencyScale) ∧
      d.D₂ ≤ 4 * (D.differenceScale * D.frequencyScale) /
        ((d.u₀ : ℝ) * d.v₀ * d.heckeDivisor * d.Q₀) := by
  let K := D.trace G
  let d := A.spectralData K.level D.pair.P K.left K.right K.test c
  change d.continuousLength₁ ∈ Set.Icc (D.differenceScale / 2) (2 * D.differenceScale) ∧
    d.continuousLength₂ ∈ Set.Icc (D.frequencyScale / 2) (2 * D.frequencyScale) ∧
    d.D₂ ≤ 4 * (D.differenceScale * D.frequencyScale) /
      ((d.u₀ : ℝ) * d.v₀ * d.heckeDivisor * d.Q₀)
  change d.P = D.pair.P at hMatch
  change d.Valid K.level ((D.pair.P : ℤ) * (D.difference.natAbs : ℤ)) K.right K.test at hValid
  obtain ⟨hLen₁, hLen₂, hD₂⟩ := SpectralLocalData.completedLengths hValid hMatch
  have hAbs : K.right.natAbs = D.frequency.natAbs := by
    change (if D.difference < 0 then -D.frequency else D.frequency).natAbs = D.frequency.natAbs
    split <;> simp
  rw [Int.natAbs_natCast] at hLen₁ hD₂
  rw [hAbs] at hLen₂ hD₂
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hLen₁] using hBlock.differenceSize
  · simpa only [hLen₂] using hBlock.frequencySize
  · have hV : 0 ≤ 2 * D.differenceScale :=
      (Nat.cast_nonneg D.difference.natAbs).trans hBlock.differenceSize.2
    rw [hD₂]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul hBlock.differenceSize.2 hBlock.frequencySize.2 (by positivity) hV)
      (by positivity)).trans_eq ?_
    ring

/-- Provenance of the completed terms within the same first-Poisson block. -/
structure HardReductionContext where
  lines : HardLineSources
  secondPoisson : SecondPoissonSpectralBlock
  profile : ℕ → ℂ → ℝ → ℂ
  shortMajorant : ℝ → ℝ
  orientation : ℝ
  numeratorSupport : Finset ℕ
  denominatorCutoff : ℕ
  typeIIDyad : Option TypeIIDyad

/-- Restrict only the spectral terms of the current factor group. -/
def HardReductionContext.withSpectralSubdyad (context : HardReductionContext)
    (sub : SpectralSubdyad) : HardReductionContext :=
  { context with secondPoisson := context.secondPoisson.restrictToSubdyad sub }

/-- The unphased first-Poisson coefficient with the shared AFE profile
before a denominator Möbius coefficient is inserted. -/
def HardReductionContext.firstMode (S : HardReductionContext) (t : ℂ) (a : ℕ × ℤ) : ℂ :=
  poissonCoefficient (S.profile a.1) t a.2

/-- The Type II first-Poisson modes paired after Cauchy–Schwarz carry
the actual signed short factor in the chosen channel of (4.3). The
long arithmetic coefficient and its d-mask enter before Cauchy–Schwarz,
and the completed long weight is the smooth majorant. -/
def HardReductionContext.typeIIFirstMode (S : HardReductionContext) (t : ℂ)
    (i : Fin 4) (f m : ℕ) (a : ℕ × ℤ) : ℂ :=
  (typeIIShortWeight S.denominatorCutoff (S.lines.line a.1).d i f m : ℂ) * S.firstMode t a

/-- Reinsert the long factor channelwise to recover the pre-Cauchy
Type II mode on the same AFE line. -/
theorem typeIIOriginalMode_eq_channels (S : HardReductionContext) (t : ℂ)
    (f m : ℕ) (a : ℕ × ℤ) :
    ((if Nat.Coprime (S.lines.line a.1).d (f*m) then
      denominatorTypeIIWeight S.denominatorCutoff f m else 0 : ℤ) : ℂ) * S.firstMode t a =
      ∑ i : Fin 4, (typeIILongWeight S.denominatorCutoff (S.lines.line a.1).d i m : ℂ) *
        S.typeIIFirstMode t i f m a := by
  rw [denominatorTypeIIWeight_masked_channels, Int.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Int.cast_mul, HardReductionContext.typeIIFirstMode, mul_assoc]

/-- At each long index, pair first-Poisson modes with amplitudes evaluated
on the current block's AFE profiles. -/
def SecondPoissonSpectralTerm.firstPairWeightAt (D : SecondPoissonSpectralTerm)
    (S : HardReductionContext) (m₀ : ℕ) : ℂ :=
  ∑ a ∈ D.firstPairsAt m₀,
    S.typeIIFirstMode D.height D.channel (D.s*D.g*D.α) m₀ a.1 *
      star (S.typeIIFirstMode D.height D.channel (D.s*D.g*D.β) m₀ a.2)

structure SecondPoissonSpectralTerm.fromFirstPoisson (D : SecondPoissonSpectralTerm)
    (S : HardReductionContext) (G : HardBlockGeometry) (η : ℝ) : Prop where
  orientation : Orientation S.orientation
  displaced : D.height = displacedHeight η S.orientation G.box.r D.height.re
  hasOrigins : ∀ m₀ ∈ D.pair.longSupport, (D.firstPairsAt m₀).Nonempty
  retainedPairs : ∀ m₀ ∈ D.pair.longSupport, ∀ a ∈ D.firstPairsAt m₀,
    let L := S.lines.line a.1.1
    let R := S.lines.line a.2.1
    let k₁ := L.displacement * a.1.2
    let k₂ := R.displacement * a.2.2
    a.1.1 ∈ Finset.range S.lines.count ∧ a.2.1 ∈ Finset.range S.lines.count ∧
    a.1.2 ∈ (Finset.Icc (-(D.firstCutoff : ℤ)) (D.firstCutoff : ℤ)).erase 0 ∧
    a.2.2 ∈ (Finset.Icc (-(D.firstCutoff : ℤ)) (D.firstCutoff : ℤ)).erase 0 ∧
    L.aInt ∈ S.numeratorSupport ∧ R.aInt ∈ S.numeratorSupport ∧ L.u = R.u ∧
    L.d = G.gcd ∧ R.d = G.gcd ∧
    S.denominatorCutoff < D.s * D.g * D.α ∧
    denominatorTypeIIChannelActive D.channel (D.s * D.g * D.α) m₀ ∧
    S.denominatorCutoff < D.s * D.g * D.β ∧
    denominatorTypeIIChannelActive D.channel (D.s * D.g * D.β) m₀ ∧
    S.typeIIDyad = some (typeIIDyadKey (D.s * D.g * D.α) m₀ D.channel) ∧
    S.typeIIDyad = some (typeIIDyadKey (D.s * D.g * D.β) m₀ D.channel) ∧
    L.v = D.s * D.g * D.α * m₀ ∧ R.v = D.s * D.g * D.β * m₀ ∧
    k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ |(k₁ : ℝ)| ≤ G.frequencyLength ∧ |(k₂ : ℝ)| ≤ G.frequencyLength ∧
    D.difference = (D.β : ℤ) * k₁ - D.α * k₂
  /-- The same grouped difference coefficient works at every retained long
  index only after separating the long weight there. -/
  differenceWeight : ∀ m₀ ∈ D.pair.longSupport,
    D.firstPairWeightAt S m₀ = D.pair.longWeight m₀ * D.pair.deltaWeight D.difference
  /-- The block uses one normalized short-variable majorant in Cauchy–Schwarz
  and in the subsequent second Poisson transform. -/
  shortMajorantWindow : ContDiff ℝ ∞ S.shortMajorant ∧ HasCompactSupport S.shortMajorant ∧
    (∀ u, 0 ≤ S.shortMajorant u) ∧ S.shortMajorant 1 = 1
  shortProfileEq : ∀ u, D.shortProfile u = (S.shortMajorant u : ℂ)
  /-- The majorant is one at the paired samples and dominates the squared
  coefficient windows appearing in their AFE profiles. -/
  shortMajorizes : ∀ m₀ ∈ D.pair.longSupport, ∀ a ∈ D.firstPairsAt m₀,
    let L := S.lines.line a.1.1
    let R := S.lines.line a.2.1
    let u := (L.u : ℝ) / (G.scales.A / G.gcd)
    S.shortMajorant u = 1 ∧
      (S.lines.coefficientLeft ((L.aInt : ℝ) / G.scales.A)) ^ 2 ≤ S.shortMajorant u ∧
      (S.lines.coefficientLeft ((R.aInt : ℝ) / G.scales.A)) ^ 2 ≤ S.shortMajorant u

/-- The retained (Δ,k) summand of the second nonzero Poisson series on
the completed long support, with the dyadic cutoffs of the separated test. -/
def SecondPoissonSpectralTerm.retainedMode (D : SecondPoissonSpectralTerm)
    (G : HardBlockGeometry) : ℂ :=
  D.differenceCutoff ((D.difference.natAbs : ℝ) / D.differenceScale) *
    D.frequencyCutoff ((D.frequency.natAbs : ℝ) / D.frequencyScale) *
    (∑ m₀ ∈ D.pair.longSupport, D.pair.longWeight m₀ * D.pair.deltaWeight D.difference *
      typeIIMode (D.pair.Q * m₀) ((D.pair.P : ℤ) * D.difference) D.frequency
        (fun u => D.shortProfile (u / (G.scales.A / G.gcd))))

theorem secondPoissonMode_empty {D : SecondPoissonSpectralTerm} {G : HardBlockGeometry}
    (h : D.pair.longSupport = ∅) : D.retainedMode G = 0 := by
  simp [SecondPoissonSpectralTerm.retainedMode, h]

/-- An admitted completed mode uses a genuinely sampled long modulus. -/
theorem secondPoissonLongSupport_nonempty {D : SecondPoissonSpectralTerm}
    {G : HardBlockGeometry} {q : ℕ} {R : RawSpectralBox} (h : D.inBlock G q R) :
    D.pair.longSupport.Nonempty :=
  ⟨D.longIndex, h.longRetained⟩

def SecondPoissonSpectralTerm.traceAt (D : SecondPoissonSpectralTerm) (G : HardBlockGeometry)
    (freqPair : ℝ × ℝ) : SpectralBlockTerm :=
  ({ D with ξ := freqPair.1, ξ' := freqPair.2 } : SecondPoissonSpectralTerm).trace G

def SecondPoissonSpectralTerm.fourierCoefficient (D : SecondPoissonSpectralTerm)
    (G : HardBlockGeometry) (freqPair : ℝ × ℝ) : ℂ :=
  ((G.scales.A / G.gcd : ℝ) : ℂ) * D.pair.deltaWeight D.difference *
    Complex.exp ((2 * Real.pi *
      ((D.difference.natAbs : ℝ) / D.differenceScale * freqPair.1 +
       (D.frequency.natAbs : ℝ) / D.frequencyScale * freqPair.2) : ℝ) * Complex.I)

def SecondPoissonSpectralTerm.integrand (D : SecondPoissonSpectralTerm)
    (A : HeightAnalyticProviders) (G : HardBlockGeometry) (tag : Option SpectralArithmeticDyad)
    (i : Fin 3) (freqPair : ℝ × ℝ) : ℂ :=
  let K := D.traceAt G freqPair
  D.fourierCoefficient G freqPair *
    ∑ c ∈ spectralComponentIndices K.level D.pair.P tag, K.value A D.pair.P c i

def SecondPoissonSpectralTerm.costIntegrand (D : SecondPoissonSpectralTerm)
    (A : HeightAnalyticProviders) (G : HardBlockGeometry) (tag : Option SpectralArithmeticDyad)
    (i : Fin 3) (freqPair : ℝ × ℝ) : ℝ :=
  let K := D.traceAt G freqPair
  ‖D.fourierCoefficient G freqPair‖ *
    ∑ c ∈ spectralComponentIndices K.level D.pair.P tag, K.cost A D.pair.P c i

theorem SecondPoissonSpectralTerm.traceNumerator (D : SecondPoissonSpectralTerm)
    (G : HardBlockGeometry) (f : ℝ × ℝ) {q : ℕ} {R : RawSpectralBox}
    (hB : D.inBlock G q R) (h : (D.traceAt G f).valid) :
    let K := D.traceAt G f
    0 < D.pair.P ∧ Nat.Coprime D.pair.P K.level ∧ D.pair.P ∣ K.left.natAbs := by
  obtain ⟨_,_,_,_,_,hcop,_,_,_⟩ := hB.pairFactors
  have hn := h.2.1
  change ((D.pair.P : ℤ) * (D.difference.natAbs : ℤ)) ≠ 0 at hn
  have hP : D.pair.P ≠ 0 := by
    intro hp
    exact hn (by simp [hp])
  refine ⟨Nat.pos_of_ne_zero hP, hcop, ?_⟩
  change D.pair.P ∣ ((D.pair.P : ℤ) * (D.difference.natAbs : ℤ)).natAbs
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  exact dvd_mul_right _ _

/-- Removing the Hecke numerator recovers the actual difference length,
and the sign of the second slot does not change the frequency length. -/
theorem SecondPoissonSpectralTerm.traceAt_natAbs (D : SecondPoissonSpectralTerm)
    (G : HardBlockGeometry) (f : ℝ × ℝ) (hP : 0 < D.pair.P) :
    let K := D.traceAt G f
    K.left.natAbs / D.pair.P = D.difference.natAbs ∧ K.right.natAbs = D.frequency.natAbs := by
  change ((D.pair.P : ℤ) * (D.difference.natAbs : ℤ)).natAbs / D.pair.P = D.difference.natAbs ∧
    (if D.difference < 0 then -D.frequency else D.frequency).natAbs = D.frequency.natAbs
  constructor
  · rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, Nat.mul_div_cancel_left _ hP]
  · split_ifs <;> simp only [Int.natAbs_neg]

/-- The discrete component tests the divisibility support in (5.11) on
the actual completed indices. -/
theorem SecondPoissonSpectralTerm.traceAt_supportedAt (D : SecondPoissonSpectralTerm)
    (G : HardBlockGeometry) (f : ℝ × ℝ) (hP : 0 < D.pair.P)
    (c : SpectralArithmeticComponent) :
    let K := D.traceAt G f
    c.supportedAt D.pair.P K.left K.right ↔
      c.u₀ * c.heckeDivisor ∣ D.difference.natAbs ∧ c.v₀ ∣ D.frequency.natAbs := by
  obtain ⟨hleft,hright⟩ := D.traceAt_natAbs G f hP
  change (c.u₀ * c.heckeDivisor ∣ (D.traceAt G f).left.natAbs / D.pair.P ∧
    c.v₀ ∣ (D.traceAt G f).right.natAbs) ↔
    (c.u₀ * c.heckeDivisor ∣ D.difference.natAbs ∧ c.v₀ ∣ D.frequency.natAbs)
  rw [hleft,hright]

/-- The group still uses its original Fourier coefficient. Unsupported
discrete candidates make exactly zero contribution. -/
theorem SecondPoissonSpectralTerm.integrand_supported {D : SecondPoissonSpectralTerm}
    {A : HeightAnalyticProviders} {M₁ M₂ : Mollifier} {G : HardBlockGeometry} {q : ℕ}
    {R : RawSpectralBox} (hA : LocalAnalyticContracts A M₁ M₂) (hB : D.inBlock G q R)
    (f : ℝ × ℝ) (hK : (D.traceAt G f).valid) (tag : Option SpectralArithmeticDyad)
    (i : Fin 3) :
    let K := D.traceAt G f
    D.integrand A G tag i f = D.fourierCoefficient G f *
      ∑ c ∈ (spectralComponentIndices K.level D.pair.P tag).filter
        (· ∈ spectralSupportedComponents K.level D.pair.P K.left K.right), K.value A D.pair.P c i := by
  let K := D.traceAt G f
  obtain ⟨hP,hcop,hdiv⟩ := D.traceNumerator G f hB hK
  exact congrArg (D.fourierCoefficient G f * ·)
    (hA.spectrum.spectralComponentSum_supported K.level D.pair.P K.left K.right K.test
      hK hP hcop hdiv (spectralComponentIndices K.level D.pair.P tag)
      (fun c hc => (mem_spectralComponentIndices.mp hc).1) i)

/-- Two-frequency inversion uses the geometric trace before the primitive
spectral splitting. The individual grouped integrands are integrable. -/
structure SecondPoissonSpectralTerm.FourierReconstruction (D : SecondPoissonSpectralTerm)
    (A : HeightAnalyticProviders) (G : HardBlockGeometry) (q : ℕ) (R : RawSpectralBox) : Prop where
  traces : ∀ freqPair : ℝ × ℝ,
    let K := D.traceAt G freqPair
    K.valid ∧ inSpectralDyad K.level q R.q
  integrableBranches : ∀ tag i, Integrable (D.integrand A G tag i)
  integrableCosts : ∀ tag i, Integrable (D.costIntegrand A G tag i)
  reconstruct : D.retainedMode G =
    ∫ freqPair : ℝ × ℝ, D.fourierCoefficient G freqPair *
      kuzGeometric (D.traceAt G freqPair).level (D.traceAt G freqPair).left
        (D.traceAt G freqPair).right (D.traceAt G freqPair).test

theorem secondPoissonIntegratedValue {D : SecondPoissonSpectralTerm} {A : HeightAnalyticProviders}
    {M₁ M₂ : Mollifier} {G : HardBlockGeometry} {q : ℕ} {R : RawSpectralBox}
    (hA : LocalAnalyticContracts A M₁ M₂) (hB : D.inBlock G q R)
    (h : D.FourierReconstruction A G q R) {labels : Finset (Option SpectralArithmeticDyad)} (hLabels : D.arithmeticDyads ⊆ labels) :
    D.retainedMode G = ∑ tag ∈ labels, ∑ i : Fin 3, ∫ freqPair, D.integrand A G tag i freqPair := by
  rw [h.reconstruct]
  have heq : (fun freqPair : ℝ × ℝ => D.fourierCoefficient G freqPair *
      kuzGeometric (D.traceAt G freqPair).level (D.traceAt G freqPair).left
        (D.traceAt G freqPair).right (D.traceAt G freqPair).test) =
      fun freqPair => ∑ tag ∈ labels, ∑ i : Fin 3, D.integrand A G tag i freqPair := by
    funext f
    let K := D.traceAt G f
    have hK : K.valid := (h.traces f).1
    obtain ⟨hP,hcop,hdiv⟩ := D.traceNumerator G f hB hK
    let support := spectralSupportedComponents K.level D.pair.P K.left K.right
    have hMap (c : Option SpectralArithmeticComponent) (hc : c ∈ support) :
        spectralComponentDyad c ∈ labels :=
      hLabels (Finset.mem_image.mpr
        ⟨c, spectralSupportedComponents_subset K.level D.pair.P K.left K.right hc, rfl⟩)
    have hGroup (tag : Option SpectralArithmeticDyad) :
        support.filter (fun c => spectralComponentDyad c = tag) =
          (spectralComponentIndices K.level D.pair.P tag).filter (· ∈ support) := by
      ext c
      simp only [Finset.mem_filter, mem_spectralComponentIndices]
      exact ⟨fun ⟨hs,ht⟩ =>
        ⟨⟨spectralSupportedComponents_subset K.level D.pair.P K.left K.right hs,ht⟩,hs⟩,
        fun ⟨⟨_,ht⟩,hs⟩ => ⟨hs,ht⟩⟩
    rw [K.traceIdentity_supported A hA D.pair.P hK hP hcop hdiv,
      ← Finset.sum_fiberwise_of_maps_to hMap (fun c => ∑ i : Fin 3, K.value A D.pair.P c i), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro tag _
    rw [hGroup, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => (D.integrand_supported hA hB f hK tag i).symm)
  rw [heq, integral_finsetSum _ (fun tag _ => integrable_finsetSum _ (fun i _ => h.integrableBranches tag i))]
  exact Finset.sum_congr rfl (fun tag _ => integral_finsetSum _ (fun i _ => h.integrableBranches tag i))

/-- The scale of a whole spectral block uses the largest of its three
budget exponents after the outer Cauchy–Schwarz square root. -/
def spectralScaleTarget (G : HardBlockGeometry) (q : ℕ) (R : RawSpectralBox) (χ ε : ℝ) : ℝ :=
  G.poissonNorm q * (q : ℝ)^(spectralEnvelopeExponent G R χ + ε)

theorem spectralScaleTarget_eq_hardSourceTarget {G : HardBlockGeometry} {q : ℕ}
    {R : RawSpectralBox} {ρ χ ε : ℝ} (h : G.branch = .spectrum R) :
    spectralScaleTarget G q R χ ε = hardSourceTarget G q ρ χ ε := by
  unfold spectralScaleTarget hardSourceTarget HardBlockGeometry.localExponent
  rw [h]
  congr 2
  ring

/-- Actual positive factors from the separated Fourier seminorm, oldform
lift, the physical dyads and the Bessel kernels. -/
structure SpectralScaleFactors where
  logFourierMass : ℝ
  lift : ℝ
  discreteLength : ℝ
  firstDensity : ℝ
  secondDensity : ℝ
  exceptionalY : ℝ
  regularY : ℝ
  continuousLength : ℝ
  continuousFirst : ℝ
  continuousSecond : ℝ

def SpectralScaleFactors.groupedMajorant (F : SpectralScaleFactors)
    (L : ℝ) (branch : SpectralBudgetCase) : ℝ :=
  match branch with
  | .density =>
    F.logFourierMass * L * F.discreteLength * F.lift * F.firstDensity * F.secondDensity *
      (1 + F.exceptionalY)
  | .diagonal =>
    F.logFourierMass * L * F.discreteLength * F.lift * F.firstDensity *
      (F.regularY + F.exceptionalY)
  | .continuous =>
    F.logFourierMass * L * F.continuousLength * F.continuousFirst * F.continuousSecond * F.regularY

def SpectralPower (q x e : ℝ) : Prop := 0 ≤ x ∧ x ≤ q^e

private theorem SpectralPower.mul {q x y a b : ℝ} (hq : 0 < q)
    (hx : SpectralPower q x a) (hy : SpectralPower q y b) :
    SpectralPower q (x*y) (a+b) := by
  refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
  rw [Real.rpow_add hq]
  exact mul_le_mul hx.2 hy.2 hy.1 (Real.rpow_nonneg hq.le _)

/-- The scale allowances are imposed separately on the normalization,
fibre sequence, and individual spectral factors. -/
structure SpectralComponentPowers (G : HardBlockGeometry) (q : ℕ) (R : RawSpectralBox)
    (χ ε csPrefix L : ℝ) (F : SpectralScaleFactors) : Prop where
  pairCauchy : SpectralPower q csPrefix (R.arithmeticPrefix / 2 + ε/5)
  groupedSequence : SpectralPower q L (R.m2 / 2 + ε/5)
  fourierMass : SpectralPower q F.logFourierMass (ε/5)
  oldformLift : SpectralPower q F.lift (R.q0 - R.q + (R.u0 + R.v0) / 2 + ε/5)
  discreteLength : SpectralPower q F.discreteLength ((R.kv - R.v0) / 2 + ε/5)
  firstDensity : SpectralPower q F.firstDensity (R.d1 / 2 + ε/5)
  firstDensityOne : 1 ≤ F.firstDensity
  secondDensity : SpectralPower q F.secondDensity
    ((R.xv + R.kv - R.u0 - R.v0 - R.rm - R.q0) / 2 + ε/5)
  exceptional : SpectralPower q F.exceptionalY ((7/64) * R.exceptional + ε/5)
  exceptionalOne : 1 ≤ F.exceptionalY
  regular : SpectralPower q F.regularY (G.box.h / 2 + χ + ε/5)
  regularOne : 1 ≤ F.regularY
  continuousLength : SpectralPower q F.continuousLength (R.kv / 2 + ε/5)
  continuousFirst : SpectralPower q F.continuousFirst (max (R.xv - R.q) 0 / 2 + ε/5)
  continuousSecond : SpectralPower q F.continuousSecond (max (R.kv - R.q) 0 / 2 + ε/5)

theorem spectralComponentProductBound {G : HardBlockGeometry} {q : ℕ} {R : RawSpectralBox}
    {χ ε csPrefix L : ℝ} {F : SpectralScaleFactors}
    (hq : 1 ≤ (q : ℝ)) (hε : 0 ≤ ε) (h : SpectralComponentPowers G q R χ ε csPrefix L F)
    (branch : SpectralBudgetCase) :
    csPrefix * F.groupedMajorant L branch ≤ 2 * (q : ℝ)^(2 * spectralBranchExponent G R branch χ + 2*ε) := by
  have hq₀ : 0 < (q : ℝ) := zero_lt_one.trans_le hq
  have combine {x y a b : ℝ} := @SpectralPower.mul (q : ℝ) x y a b hq₀
  have hbase := combine (combine h.pairCauchy h.fourierMass) h.groupedSequence
  have hdBase := combine (combine (combine hbase h.discreteLength) h.oldformLift) h.firstDensity
  have hce : SpectralPower (q : ℝ) L ((2*R.j + R.fibre)/2 + ε/5) := by
    refine ⟨h.groupedSequence.1, h.groupedSequence.2.trans ?_⟩
    apply Real.rpow_le_rpow_of_exponent_le hq
    unfold RawSpectralBox.m2
    linarith only [min_le_left (2*R.j + R.fibre) (R.xv + 2*R.fibre)]
  have hcont := combine (combine (combine (combine (combine h.pairCauchy h.fourierMass)
    hce) h.continuousLength) h.continuousFirst) h.continuousSecond
  cases branch with
  | density =>
    have hEnd := combine (combine hdBase h.secondDensity) h.exceptional
    have hPos := (combine hdBase h.secondDensity).1
    have hSize : 1 + F.exceptionalY ≤ 2 * F.exceptionalY := by linarith [h.exceptionalOne]
    have hStep := mul_le_mul_of_nonneg_left hSize hPos
    calc
      _ ≤ 2 * (csPrefix * F.logFourierMass * L * F.discreteLength * F.lift *
          F.firstDensity * F.secondDensity * F.exceptionalY) := by
        unfold SpectralScaleFactors.groupedMajorant
        convert hStep using 1 <;> ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (hEnd.2.trans ?_) (by norm_num)
        apply Real.rpow_le_rpow_of_exponent_le hq
        unfold spectralBranchExponent RawSpectralBox.densityRaw RawSpectralBox.discretePrefix
        linarith
  | diagonal =>
    have hEnd := combine (combine hdBase h.regular) h.exceptional
    have hSize : F.regularY + F.exceptionalY ≤ 2 * (F.regularY * F.exceptionalY) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h.regularOne) h.exceptional.1,
        mul_nonneg (sub_nonneg.mpr h.exceptionalOne) h.regular.1]
    have hStep := mul_le_mul_of_nonneg_left hSize hdBase.1
    calc
      _ ≤ 2 * (csPrefix * F.logFourierMass * L * F.discreteLength * F.lift *
          F.firstDensity * F.regularY * F.exceptionalY) := by
        unfold SpectralScaleFactors.groupedMajorant
        convert hStep using 1 <;> ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (hEnd.2.trans ?_) (by norm_num)
        apply Real.rpow_le_rpow_of_exponent_le hq
        unfold spectralBranchExponent RawSpectralBox.diagonalRaw RawSpectralBox.discretePrefix
        linarith
  | continuous =>
    have hEnd := combine hcont h.regular
    calc
      _ = csPrefix * F.logFourierMass * L * F.continuousLength * F.continuousFirst *
          F.continuousSecond * F.regularY := by unfold SpectralScaleFactors.groupedMajorant; ring
      _ ≤ (q : ℝ)^(2 * spectralBranchExponent G R .continuous χ + 2*ε) := by
        refine hEnd.2.trans ?_
        apply Real.rpow_le_rpow_of_exponent_le hq
        unfold spectralBranchExponent RawSpectralBox.continuousRaw
        linarith
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

/-- The grouped difference sequence is the retained sequence of actual
first-Poisson pair weights. Take its l² norm on each short pair. -/
def SecondPoissonSpectralTerm.groupedSequenceNorm (D : SecondPoissonSpectralTerm) : ℝ :=
  Real.sqrt (∑ n ∈ D.pair.deltaSupport.erase 0, ‖D.pair.deltaWeight n‖^2)

def SecondPoissonSpectralBlock.groupedSequenceNorm (S : SecondPoissonSpectralBlock) : ℝ := by
  classical
  exact (insert 0 ((Finset.range S.count).image
    (fun j => (S.term j).groupedSequenceNorm))).max' ⟨0, Finset.mem_insert_self _ _⟩

def SecondPoissonSpectralBlock.shortPairCount (S : SecondPoissonSpectralBlock) : ℕ :=
  ((Finset.range S.count).image (fun j => let D := S.term j; (D.channel,D.s,D.g,D.α,D.β))).card

/-- Equation (5.21), with the count of the actual distinct short pairs
and the reduced length B'. The first Poisson normalization stays outside. -/
def spectralCauchyPrefactor (G : HardBlockGeometry) (S : SecondPoissonSpectralBlock) : ℝ :=
  (S.shortPairCount : ℝ) / (G.shortFactorLength * (G.scales.B / G.gcd))

def spectralTraceNormalizer (G : HardBlockGeometry) (S : SecondPoissonSpectralBlock) : ℂ :=
  ((S.shortPairCount : ℝ) * (G.scales.A / G.gcd) : ℝ)

/-- The left-hand side of the outer Cauchy–Schwarz estimate comes from the
actual retained second-Poisson modes. -/
def signedSpectralTrace (G : HardBlockGeometry) (S : SecondPoissonSpectralBlock) : ℂ :=
  (∑ j ∈ Finset.range S.count, (S.term j).retainedMode G) / spectralTraceNormalizer G S

/-- Group the original signed Fourier coefficients at one arithmetic dyad. -/
def signedSpectralComponent (A : HeightAnalyticProviders) (G : HardBlockGeometry)
    (S : SecondPoissonSpectralBlock) (tag : Option SpectralArithmeticDyad) (i : Fin 3) : ℂ :=
  (∑ j ∈ Finset.range S.count, ∫ freqPair, (S.term j).integrand A G tag i freqPair) /
    spectralTraceNormalizer G S

def signedSpectralArithmeticTrace (A : HeightAnalyticProviders) (G : HardBlockGeometry)
    (S : SecondPoissonSpectralBlock) (tag : Option SpectralArithmeticDyad) : ℂ :=
  ∑ i : Fin 3, signedSpectralComponent A G S tag i

theorem signedSpectralTrace_exact {A : HeightAnalyticProviders} {M₁ M₂ : Mollifier}
    {G : HardBlockGeometry} {S : SecondPoissonSpectralBlock} {q : ℕ} {R : RawSpectralBox}
    (hA : LocalAnalyticContracts A M₁ M₂)
    (h : ∀ j ∈ Finset.range S.count, (S.term j).inBlock G q R ∧
      (S.term j).FourierReconstruction A G q R) :
    signedSpectralTrace G S =
      ∑ tag ∈ S.arithmeticDyads, signedSpectralArithmeticTrace A G S tag := by
  unfold signedSpectralTrace
  calc
    _ = (∑ j ∈ Finset.range S.count, ∑ tag ∈ S.arithmeticDyads,
        ∑ i : Fin 3, ∫ f, (S.term j).integrand A G tag i f) / spectralTraceNormalizer G S := by
      congr 1
      exact Finset.sum_congr rfl (fun j hj => secondPoissonIntegratedValue hA (h j hj).1 (h j hj).2
        (S.termArithmeticDyads_subset hj))
    _ = (∑ tag ∈ S.arithmeticDyads, ∑ i : Fin 3,
        ∑ j ∈ Finset.range S.count, ∫ f, (S.term j).integrand A G tag i f) / spectralTraceNormalizer G S := by
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun tag _ => Finset.sum_comm)
    _ = _ := by simp only [signedSpectralArithmeticTrace, signedSpectralComponent, Finset.sum_div]

/-- Opposite signed summands can cancel before grouping. Applying two
different per-summand budget weights would destroy this cancellation. -/
theorem spectralVariableWeightsCanDestroyCancellation :
    (1 : ℂ) + (-1) = 0 ∧ ‖(1 : ℂ) * 1 + 0 * (-1)‖ = 1 := by
  norm_num

def spectralFourierSeminorm (K : SpectralBlockTerm) : ℝ :=
  spectralTestNorm K.test * (1 + |Real.log (spectralTestScale K.test)|)

/-- The direct, pointwise factors in the grouped trace bound. -/
structure SpectralPointwiseEnvelope (D : SecondPoissonSpectralTerm)
    (A : HeightAnalyticProviders) (G : HardBlockGeometry)
    (freqPair : ℝ × ℝ) (c : Option SpectralArithmeticComponent) (F : SpectralScaleFactors) : Prop where
  lift : let K := D.traceAt G freqPair
    (A.spectralData K.level D.pair.P K.left K.right K.test c).liftNorm K.level ≤ F.lift
  firstDensity : let K := D.traceAt G freqPair
    Real.sqrt (1 + (A.spectralData K.level D.pair.P K.left K.right K.test c).D₁) ≤ F.firstDensity
  secondDensity : let K := D.traceAt G freqPair
    Real.sqrt (A.spectralData K.level D.pair.P K.left K.right K.test c).D₂ ≤ F.secondDensity
  discreteLength : let K := D.traceAt G freqPair
    Real.sqrt (D.frequencyScale / (A.spectralData K.level D.pair.P K.left K.right K.test c).v₀) ≤ F.discreteLength
  exceptionalY : let K := D.traceAt G freqPair
    1 + (A.spectralData K.level D.pair.P K.left K.right K.test c).Y^(-7/32 : ℝ) ≤ F.exceptionalY
  regularY : let K := D.traceAt G freqPair
    (A.spectralData K.level D.pair.P K.left K.right K.test c).z ≤ F.regularY
  continuousLength : let K := D.traceAt G freqPair
    Real.sqrt (A.spectralData K.level D.pair.P K.left K.right K.test c).continuousLength₂ ≤ F.continuousLength
  continuousFirst : let K := D.traceAt G freqPair
    Real.sqrt (1 + (A.spectralData K.level D.pair.P K.left K.right K.test c).continuousLength₁ / K.level) ≤
      F.continuousFirst
  continuousSecond : let K := D.traceAt G freqPair
    Real.sqrt (1 + (A.spectralData K.level D.pair.P K.left K.right K.test c).continuousLength₂ / K.level) ≤
      F.continuousSecond

/-- Scale envelopes stated in terms of the physical completed dyads.
The numerator of the Kloosterman argument is absent from the length factors. -/
structure SpectralDyadEnvelope (D : SecondPoissonSpectralTerm)
    (A : HeightAnalyticProviders) (G : HardBlockGeometry)
    (freqPair : ℝ × ℝ) (c : Option SpectralArithmeticComponent) (F : SpectralScaleFactors) : Prop where
  lift : let K := D.traceAt G freqPair
    (A.spectralData K.level D.pair.P K.left K.right K.test c).liftNorm K.level ≤ F.lift
  firstDensity : let K := D.traceAt G freqPair
    Real.sqrt (1 + (A.spectralData K.level D.pair.P K.left K.right K.test c).D₁) ≤ F.firstDensity
  secondDensity : let K := D.traceAt G freqPair
    let d := A.spectralData K.level D.pair.P K.left K.right K.test c
    Real.sqrt (4 * (D.differenceScale * D.frequencyScale) /
      ((d.u₀ : ℝ) * d.v₀ * d.heckeDivisor * d.Q₀)) ≤ F.secondDensity
  discreteLength : let K := D.traceAt G freqPair
    Real.sqrt (D.frequencyScale / (A.spectralData K.level D.pair.P K.left K.right K.test c).v₀) ≤ F.discreteLength
  exceptionalY : let K := D.traceAt G freqPair
    1 + (A.spectralData K.level D.pair.P K.left K.right K.test c).Y^(-7/32 : ℝ) ≤ F.exceptionalY
  regularY : let K := D.traceAt G freqPair
    (A.spectralData K.level D.pair.P K.left K.right K.test c).z ≤ F.regularY
  continuousLength : Real.sqrt (2 * D.frequencyScale) ≤ F.continuousLength
  continuousFirst : Real.sqrt (1 + (2 * D.differenceScale) / (D.traceAt G freqPair).level) ≤
    F.continuousFirst
  continuousSecond : Real.sqrt (1 + (2 * D.frequencyScale) / (D.traceAt G freqPair).level) ≤
    F.continuousSecond

theorem spectralDyadEnvelope_pointwise {D : SecondPoissonSpectralTerm}
    {A : HeightAnalyticProviders} {M₁ M₂ : Mollifier} {G : HardBlockGeometry} {q : ℕ}
    {R : RawSpectralBox} {F : SpectralScaleFactors} (hA : LocalAnalyticContracts A M₁ M₂)
    (hB : D.inBlock G q R) (hD : D.FourierReconstruction A G q R)
    (freqPair : ℝ × ℝ) (c : Option SpectralArithmeticComponent)
    (hc : c ∈ spectralAllComponents (D.traceAt G freqPair).level D.pair.P)
    (h : SpectralDyadEnvelope D A G freqPair c F) :
    SpectralPointwiseEnvelope D A G freqPair c F := by
  let K := D.traceAt G freqPair
  let d := A.spectralData K.level D.pair.P K.left K.right K.test c
  let D' : SecondPoissonSpectralTerm := { D with ξ := freqPair.1, ξ' := freqPair.2 }
  have hK := (hD.traces freqPair).1
  obtain ⟨hP,hcop,hDiv⟩ := D.traceNumerator G freqPair hB hK
  have hInput : SpectralComponentInput K.level D.pair.P K.left K.right K.test c :=
    ⟨hK,hP,hcop,hDiv,hc⟩
  have hd : d.Valid K.level K.left K.right K.test :=
    hA.spectrum.localDataValid K.level D.pair.P K.left K.right K.test c hInput
  have hMatches : D'.matchesSpectralData A G c :=
    (hA.spectrum.localDataMatches K.level D.pair.P K.left K.right K.test c hInput).1
  have hB' : D'.inBlock G q R :=
    ⟨hB.differenceRetained, hB.frequencyNonzero, hB.longModuli, hB.differenceSize,
      hB.frequencySize, hB.differenceDyad, hB.frequencyDyad, hB.modulusDyad,
      hB.numeratorDyad, hB.pairFactors, hB.longRetained, hB.longSupportExact,
      hB.shortProfileBound⟩
  obtain ⟨h₁, h₂, hD₂⟩ := D'.lengthsInDyads hB' hMatches hd
  have hq₀ : 0 ≤ (K.level : ℝ) := by positivity
  exact ⟨h.lift, h.firstDensity, (Real.sqrt_le_sqrt hD₂).trans h.secondDensity,
    h.discreteLength, h.exceptionalY, h.regularY,
    (Real.sqrt_le_sqrt h₂.2).trans h.continuousLength,
    (Real.sqrt_le_sqrt (add_le_add le_rfl (div_le_div_of_nonneg_right h₁.2 hq₀))).trans h.continuousFirst,
    (Real.sqrt_le_sqrt (add_le_add le_rfl (div_le_div_of_nonneg_right h₂.2 hq₀))).trans h.continuousSecond⟩

def SpectralFourierControlled (G : HardBlockGeometry)
    (S : SecondPoissonSpectralBlock) (F : SpectralScaleFactors) : Prop :=
  ∀ j ∈ Finset.range S.count,
    let f := fun freqPair : ℝ × ℝ => spectralFourierSeminorm ((S.term j).traceAt G freqPair)
    Integrable f ∧ (∫ freqPair, f freqPair) ≤ F.logFourierMass

/-- The two additive sieve squares before splitting the regular bound. -/
def groupedSieveProduct (D₁ D₂ U : ℝ) : ℝ :=
  Real.sqrt (U^2 + D₁) * Real.sqrt (U^2 + D₂)

def groupedRegularUpperLayer (Z D₁ D₂ : ℝ) (i : ℕ) : ℝ :=
  let U := Z * (2 : ℝ)^i
  groupedSieveProduct D₁ D₂ U * (Z/U)^4

def groupedRegularLayers (Z D₁ D₂ : ℝ) : ℝ :=
  (groupedSieveProduct D₁ D₂ Z + ∑' i : ℕ, groupedRegularUpperLayer Z D₁ D₂ i) / Z

/-- Split the additive squares only after the regular trace has been
grouped. The p = 1 contribution loses Z⁻¹, while the p = 2 term leaves Z. -/
theorem groupedRegularLayersBound {Z D₁ D₂ : ℝ}
    (hZ : 1 ≤ Z) (h₁ : 0 ≤ D₁) (h₂ : 0 ≤ D₂) :
    Summable (groupedRegularUpperLayer Z D₁ D₂) ∧
    groupedRegularLayers Z D₁ D₂ ≤ 3 * Real.sqrt (1+D₁) * (Z + Real.sqrt D₂) := by
  let A := Real.sqrt (1+D₁)
  let D := Real.sqrt D₂
  have hZ₀ : 0 < Z := zero_lt_one.trans_le hZ
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hu (i : ℕ) : 1 ≤ Z * (2 : ℝ)^i :=
    hZ.trans (le_mul_of_one_le_right hZ₀.le (one_le_pow₀ (by norm_num)))
  have hb (i : ℕ) : groupedRegularUpperLayer Z D₁ D₂ i ≤
      A * (dyadicUpperLayer Z 2 i + D * dyadicUpperLayer Z 1 i) := by
    let U := Z * (2 : ℝ)^i
    unfold groupedRegularUpperLayer groupedSieveProduct
    change Real.sqrt (U^2+D₁) * Real.sqrt (U^2+D₂) * (Z/U)^4 ≤ _
    have hh := mul_le_mul_of_nonneg_right (constantOneSieveSplit (hu i) h₁ h₂)
      (pow_nonneg (by positivity : 0 ≤ Z/U) 4)
    refine hh.trans_eq ?_
    simp only [dyadicUpperLayer, show (Z * (2 : ℝ)^i) = U from rfl, Real.rpow_ofNat, Real.rpow_one]
    ring
  obtain ⟨hs₂, ht₂⟩ := dyadicLayerSummationInfinite (p := 2) (ε := 0) hZ₀ le_rfl (by norm_num)
  obtain ⟨hs₁, ht₁⟩ := dyadicLayerSummationInfinite (p := 1) (ε := 0) hZ₀ (by norm_num) (by norm_num)
  simp only [add_zero] at hs₂ hs₁ ht₂ ht₁
  have hm := (hs₂.add (hs₁.mul_left D)).mul_left A
  have hs := Summable.of_nonneg_of_le (fun i => by
    unfold groupedRegularUpperLayer groupedSieveProduct
    positivity) hb hm
  have ht := hs.tsum_le_tsum hb hm
  rw [tsum_mul_left, hs₂.tsum_add (hs₁.mul_left _), tsum_mul_left] at ht
  have hz := constantOneSieveSplit hZ h₁ h₂
  refine ⟨hs, ?_⟩
  unfold groupedRegularLayers groupedSieveProduct
  calc
    _ ≤ (A * (Z^2 + Z*D) +
        A * ((∑' i : ℕ, dyadicUpperLayer Z 2 i) + D*(∑' i : ℕ, dyadicUpperLayer Z 1 i))) / Z :=
      div_le_div_of_nonneg_right (add_le_add hz ht) hZ₀.le
    _ = A * ((Z^2 + ∑' i : ℕ, dyadicUpperLayer Z 2 i) / Z) +
        A * D * ((Z + ∑' i : ℕ, dyadicUpperLayer Z 1 i) / Z) := by ring
    _ ≤ _ := by
      have htwo : (Z^2 + ∑' i : ℕ, dyadicUpperLayer Z 2 i)/Z ≤ 3*Z := by
        simpa only [Real.rpow_ofNat, show (2 : ℝ)-1 = 1 by norm_num, Real.rpow_one] using ht₂
      have hone : (Z + ∑' i : ℕ, dyadicUpperLayer Z 1 i)/Z ≤ 3 := by
        simpa [Real.rpow_one] using ht₁
      exact (add_le_add (mul_le_mul_of_nonneg_left htwo hA)
        (mul_le_mul_of_nonneg_left hone (mul_nonneg hA hD))).trans_eq (by dsimp [A,D]; ring)

/-- For the grouped exceptional spectrum the same product is at U = 1. -/
theorem groupedExceptionalSieveBound {D₁ D₂ : ℝ} (h₁ : 0 ≤ D₁) (h₂ : 0 ≤ D₂) :
    groupedSieveProduct D₁ D₂ 1 ≤ Real.sqrt (1+D₁) * (1 + Real.sqrt D₂) := by
  simpa [groupedSieveProduct] using constantOneSieveSplit le_rfl h₁ h₂

def SpectralScaleFactors.groupedDiscretePrefix (F : SpectralScaleFactors) (L : ℝ) : ℝ :=
  F.logFourierMass * L * F.discreteLength * F.lift

def SpectralScaleFactors.groupedTotalMajorant (F : SpectralScaleFactors) (L : ℝ) : ℝ :=
  F.groupedMajorant L .density + F.groupedMajorant L .diagonal + F.groupedMajorant L .continuous

/-- The regular, exceptional and continuous estimates concern the
unmodified signed sums of the actual completed spectra. In each retained
spectral dyad the regular estimate uses its full low cutoff U = Z and
higher layers. The Fourier envelope absorbs fixed constants and the small
powers before allocating the additive square majorants. -/
structure GroupedSpectralComparison (A : HeightAnalyticProviders) (G : HardBlockGeometry)
    (S : SecondPoissonSpectralBlock) (q : ℕ) (R : RawSpectralBox)
    (tag : Option SpectralArithmeticDyad) (F : SpectralScaleFactors) : Prop where
  fourierSeminorm : SpectralFourierControlled G S F
  groupedSieve :
    SpectralFourierControlled G S F →
    (∀ j ∈ Finset.range S.count, ∀ freqPair c,
      let D := S.term j
      let K := D.traceAt G freqPair
      c ∈ spectralComponentIndices K.level D.pair.P tag →
        K.inRawDyads (A.spectralData K.level D.pair.P K.left K.right K.test c) q R ∧
        SpectralPointwiseEnvelope D A G freqPair c F) →
    let L := S.groupedSequenceNorm
    let D₁ := F.firstDensity^2 - 1
    let D₂ := F.secondDensity^2
    (∃ Z : ℝ, 1 ≤ Z ∧ Z ≤ F.regularY ∧
      ‖signedSpectralComponent A G S tag 0‖ ≤ F.groupedDiscretePrefix L *
        groupedRegularLayers Z D₁ D₂) ∧
    ‖signedSpectralComponent A G S tag 1‖ ≤ F.groupedDiscretePrefix L *
      F.exceptionalY * groupedSieveProduct D₁ D₂ 1 ∧
    ‖signedSpectralComponent A G S tag 2‖ ≤ F.groupedMajorant L .continuous

/-- A primitive level, two dilation scales, and the Hecke divisor scale. -/
structure SpectralArithmeticExponents where
  q0 : ℝ
  u0 : ℝ
  v0 : ℝ
  rm : ℝ

/-- The physical outer dyad is shared, while each arithmetic dyad gets its
own four inner exponents. -/
def spectralArithmeticRawBox (R : RawSpectralBox) (a : SpectralArithmeticExponents) : RawSpectralBox :=
  { R with q0 := a.q0, u0 := a.u0, v0 := a.v0, rm := a.rm }

/-- The outer Cauchy–Schwarz comparison uses the complete retained trace.
Each arithmetic dyad must separately validate its actual component data
and supply its estimate at the corresponding raw box. -/
def SpectralHardSource (A : HeightAnalyticProviders) (G : HardBlockGeometry)
    (context : HardReductionContext) (q : ℕ) (η : ℝ) (R : RawSpectralBox)
    (χ ε : ℝ) (value : ℂ) : Prop :=
  let S := context.secondPoisson
  (∀ j ∈ Finset.range S.count,
    (S.term j).inBlock G q R ∧ (S.term j).fromFirstPoisson context G η ∧
      (S.term j).FourierReconstruction A G q R) ∧
  ‖value‖ ≤ G.poissonNorm q * Real.sqrt (spectralCauchyPrefactor G S * ‖signedSpectralTrace G S‖) ∧
  ∃ exponentsAt : Option SpectralArithmeticDyad → SpectralArithmeticExponents,
    ∀ tag ∈ S.arithmeticDyads,
      let W := spectralArithmeticRawBox R (exponentsAt tag)
      RawSpectralAdmissible W χ ∧
      ∃ F : SpectralScaleFactors,
        SpectralComponentPowers G q W χ ε (spectralCauchyPrefactor G S) S.groupedSequenceNorm F ∧
        (∀ j ∈ Finset.range S.count, ∀ freqPair c,
          let D := S.term j
          let K := D.traceAt G freqPair
          c ∈ spectralComponentIndices K.level D.pair.P tag →
            K.inRawDyads (A.spectralData K.level D.pair.P K.left K.right K.test c) q W ∧
            SpectralDyadEnvelope D A G freqPair c F) ∧
        GroupedSpectralComparison A G S q W tag F

theorem spectralHardSource_retained {A : HeightAnalyticProviders} {G : HardBlockGeometry}
    {context : HardReductionContext} {q : ℕ} {η : ℝ} {R : RawSpectralBox}
    {χ ε : ℝ} {value : ℂ}
    (h : SpectralHardSource A G context q η R χ ε value)
    {j : ℕ} (hj : j ∈ Finset.range context.secondPoisson.count) :
    let D := context.secondPoisson.term j
    D.pair.longSupport.Nonempty ∧
      (∀ m₀ ∈ D.pair.longSupport, (D.firstPairsAt m₀).Nonempty ∧
        D.firstPairWeightAt context m₀ = D.pair.longWeight m₀ * D.pair.deltaWeight D.difference) ∧
      (∀ u, D.shortProfile u = (context.shortMajorant u : ℂ)) := by
  have hBlock := (h.1 j hj).1
  have hFirst := (h.1 j hj).2.1
  exact ⟨secondPoissonLongSupport_nonempty hBlock,
    fun m₀ hm₀ => ⟨hFirst.hasOrigins m₀ hm₀, hFirst.differenceWeight m₀ hm₀⟩,
    hFirst.shortProfileEq⟩

/-- An empty completion cannot account for a nonzero spectral residual. -/
theorem spectralHardSource_empty {A : HeightAnalyticProviders} {G : HardBlockGeometry}
    {context : HardReductionContext} {q : ℕ} {η : ℝ} {R : RawSpectralBox}
    {χ ε : ℝ} {value : ℂ}
    (hn : context.secondPoisson.count = 0) (h : SpectralHardSource A G context q η R χ ε value) :
    value = 0 := by
  have hv : ‖value‖ ≤ 0 := by
    simpa [signedSpectralTrace, hn] using h.2.1
  exact norm_eq_zero.mp (le_antisymm hv (norm_nonneg _))

/-- Singleton estimates control the same arithmetic component as the grouped large sieve. -/
theorem signedSpectralTrace_singletonBound {A : HeightAnalyticProviders} {M₁ M₂ : Mollifier}
    (hA : LocalAnalyticContracts A M₁ M₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ G (S : SecondPoissonSpectralBlock) q R tag i,
      (∀ j ∈ Finset.range S.count, (S.term j).inBlock G q R ∧
        (S.term j).FourierReconstruction A G q R) →
      ‖signedSpectralComponent A G S tag i‖ ≤
        (C * ∑ j ∈ Finset.range S.count, ∫ freqPair, (S.term j).costIntegrand A G tag i freqPair) /
          ‖spectralTraceNormalizer G S‖ := by
  obtain ⟨C,hC,hb⟩ := spectralHardTermBound hA
  refine ⟨C,hC,?_⟩
  intro G S q R tag i h
  unfold signedSpectralComponent
  rw [norm_div, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  let D := S.term j
  obtain ⟨hB,hD⟩ := h j hj
  change ‖∫ f, D.integrand A G tag i f‖ ≤ C * ∫ f, D.costIntegrand A G tag i f
  have hi := hD.integrableBranches tag i
  have hcost := hD.integrableCosts tag i
  have hpoint (f : ℝ × ℝ) : ‖D.integrand A G tag i f‖ ≤ C * D.costIntegrand A G tag i f := by
    let K := D.traceAt G f
    have hK : K.valid := (hD.traces f).1
    obtain ⟨hP,hcop,hdiv⟩ := D.traceNumerator G f hB hK
    have hsum : ‖∑ c ∈ spectralComponentIndices K.level D.pair.P tag, K.value A D.pair.P c i‖ ≤
        C * ∑ c ∈ spectralComponentIndices K.level D.pair.P tag, K.cost A D.pair.P c i := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun c hc =>
        hb K D.pair.P c i ⟨hK,hP,hcop,hdiv,(mem_spectralComponentIndices.mp hc).1⟩
    change ‖D.fourierCoefficient G f *
        (∑ c ∈ spectralComponentIndices K.level D.pair.P tag, K.value A D.pair.P c i)‖ ≤
      C * (‖D.fourierCoefficient G f‖ *
        ∑ c ∈ spectralComponentIndices K.level D.pair.P tag, K.cost A D.pair.P c i)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hsum (norm_nonneg _)).trans_eq (by ring)
  calc
    _ ≤ ∫ f, ‖D.integrand A G tag i f‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ f, C * D.costIntegrand A G tag i f := integral_mono hi.norm (hcost.const_mul C) hpoint
    _ = _ := integral_const_mul _ _

/-- Apply (5.15)–(5.18) to the positive majorants of the grouped traces.
Only the regular common diagonal and the continuous estimate pay Z. -/
theorem groupedSpectralBound_unsplit {A : HeightAnalyticProviders}
    {G : HardBlockGeometry} {S : SecondPoissonSpectralBlock} {q : ℕ} {R : RawSpectralBox}
    {χ ε : ℝ} {F : SpectralScaleFactors} (tag : Option SpectralArithmeticDyad)
    (hPowers : SpectralComponentPowers G q R χ ε (spectralCauchyPrefactor G S)
      S.groupedSequenceNorm F)
    (hCompare : GroupedSpectralComparison A G S q R tag F)
    (hEnvelope : ∀ j ∈ Finset.range S.count, ∀ f c,
      let D := S.term j
      let K := D.traceAt G f
      c ∈ spectralComponentIndices K.level D.pair.P tag →
        K.inRawDyads (A.spectralData K.level D.pair.P K.left K.right K.test c) q R ∧
        SpectralPointwiseEnvelope D A G f c F) :
    ‖signedSpectralArithmeticTrace A G S tag‖ ≤ 3 * F.groupedTotalMajorant S.groupedSequenceNorm := by
  let L := S.groupedSequenceNorm
  let D₁ := F.firstDensity^2 - 1
  let D₂ := F.secondDensity^2
  let P := F.groupedDiscretePrefix L
  have hD₁ : 0 ≤ D₁ := by
    have h := mul_le_mul hPowers.firstDensityOne hPowers.firstDensityOne
      zero_le_one hPowers.firstDensity.1
    dsimp [D₁]
    nlinarith only [h]
  have hD₂ : 0 ≤ D₂ := by dsimp [D₂]; positivity
  have hD₁' : Real.sqrt (1+D₁) = F.firstDensity := by
    rw [show 1+D₁ = F.firstDensity^2 by dsimp [D₁]; ring, Real.sqrt_sq hPowers.firstDensity.1]
  have hD₂' : Real.sqrt D₂ = F.secondDensity := Real.sqrt_sq hPowers.secondDensity.1
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg
    (mul_nonneg hPowers.fourierMass.1 hPowers.groupedSequence.1)
    hPowers.discreteLength.1) hPowers.oldformLift.1
  obtain ⟨⟨Z, hZ, hZMax, hr⟩, he, hc⟩ :=
    hCompare.groupedSieve hCompare.fourierSeminorm hEnvelope
  have hReg := (groupedRegularLayersBound hZ hD₁ hD₂).2
  have hExc := groupedExceptionalSieveBound hD₁ hD₂
  rw [hD₁', hD₂'] at hReg hExc
  have hZbound := mul_le_mul_of_nonneg_left (add_le_add hZMax (le_refl F.secondDensity))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hPowers.firstDensity.1)
  have hr' := hr.trans (mul_le_mul_of_nonneg_left (hReg.trans hZbound) hP)
  have he' := he.trans (mul_le_mul_of_nonneg_left hExc (mul_nonneg hP hPowers.exceptional.1))
  have he₀ : 0 ≤ P * F.exceptionalY * (F.firstDensity * (1 + F.secondDensity)) := by
    exact mul_nonneg (mul_nonneg hP hPowers.exceptional.1)
      (mul_nonneg hPowers.firstDensity.1 (by linarith only [hPowers.secondDensity.1]))
  have hc₀ := (norm_nonneg _).trans hc
  rw [signedSpectralArithmeticTrace, Fin.sum_univ_three]
  calc
    _ ≤ ‖signedSpectralComponent A G S tag 0‖ + ‖signedSpectralComponent A G S tag 1‖ +
        ‖signedSpectralComponent A G S tag 2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ P * (3 * F.firstDensity * (F.regularY + F.secondDensity)) +
        P * F.exceptionalY * (F.firstDensity * (1 + F.secondDensity)) +
        F.groupedMajorant L .continuous :=
      add_le_add (add_le_add hr' he') hc
    _ ≤ 3 * F.groupedTotalMajorant S.groupedSequenceNorm := by
      unfold SpectralScaleFactors.groupedTotalMajorant
      change _ ≤ 3 * (F.groupedMajorant L .density + F.groupedMajorant L .diagonal +
        F.groupedMajorant L .continuous)
      have he₁ := le_mul_of_one_le_left he₀ (by norm_num : (1 : ℝ) ≤ 3)
      have hc₁ := le_mul_of_one_le_left hc₀ (by norm_num : (1 : ℝ) ≤ 3)
      refine (add_le_add (add_le_add le_rfl he₁) hc₁).trans_eq ?_
      unfold SpectralScaleFactors.groupedMajorant
      dsimp only [P, SpectralScaleFactors.groupedDiscretePrefix]
      ring

/-- Sum the arithmetic spectral pieces before taking the one outer
Cauchy–Schwarz square root. A count of `N * q^ε` costs only `q^(ε/2)`. -/
theorem spectralArithmeticSumSaving_sharp {ι : Type*} {tags : Finset ι} {part : ι → ℂ}
    {q ε e N C pref scale : ℝ} {value : ℂ}
    (hq : 1 ≤ q) (hN : 0 ≤ N) (hC : 0 ≤ C) (hpref : 0 ≤ pref) (hscale : 0 ≤ scale)
    (hCount : (tags.card : ℝ) ≤ N*q^ε)
    (hPart : ∀ tag ∈ tags, pref*‖part tag‖ ≤ C*q^(2*e))
    (hCS : ‖value‖ ≤ scale*Real.sqrt (pref*‖∑ tag ∈ tags, part tag‖)) :
    ‖value‖ ≤ Real.sqrt (C*N)*scale*q^(e+ε/2) := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hTrace : pref*‖∑ tag ∈ tags, part tag‖ ≤ C*N*q^(2*(e+ε/2)) := by
    calc
      _ ≤ pref * ∑ tag ∈ tags, ‖part tag‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le tags part) hpref
      _ = ∑ tag ∈ tags, pref*‖part tag‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ _tag ∈ tags, C*q^(2*e) := Finset.sum_le_sum hPart
      _ = (tags.card : ℝ)*(C*q^(2*e)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N*q^ε)*(C*q^(2*e)) := mul_le_mul_of_nonneg_right hCount (by positivity)
      _ = _ := by
        rw [show 2*(e+ε/2) = ε+2*e by ring, Real.rpow_add hq₀]
        ring
  have hSquare : q^(2*(e+ε/2)) = (q^(e+ε/2))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq₀.le]
    congr 1
    norm_num
    ring
  have hRoot : Real.sqrt (C*N*q^(2*(e+ε/2))) = Real.sqrt (C*N)*q^(e+ε/2) := by
    rw [Real.sqrt_mul (mul_nonneg hC hN), hSquare, Real.sqrt_sq (by positivity)]
  refine hCS.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hTrace) hscale).trans_eq ?_)
  rw [hRoot]
  ring

/-- Use one full `q^ε` allowance for the arithmetic partition. -/
theorem spectralArithmeticSumSaving {ι : Type*} {tags : Finset ι} {part : ι → ℂ}
    {q ε e N C pref scale : ℝ} {value : ℂ}
    (hq : 1 ≤ q) (hε : 0 ≤ ε) (hN : 0 ≤ N) (hC : 0 ≤ C) (hpref : 0 ≤ pref) (hscale : 0 ≤ scale)
    (hCount : (tags.card : ℝ) ≤ N*q^ε)
    (hPart : ∀ tag ∈ tags, pref*‖part tag‖ ≤ C*q^(2*e))
    (hCS : ‖value‖ ≤ scale*Real.sqrt (pref*‖∑ tag ∈ tags, part tag‖)) :
    ‖value‖ ≤ Real.sqrt (C*N)*scale*q^(e+ε) := by
  exact (spectralArithmeticSumSaving_sharp hq hN hC hpref hscale hCount hPart hCS).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq (by linarith)) (by positivity))

/-- Bound one arithmetic dyad before collecting the trace for Cauchy–Schwarz. -/
theorem spectralArithmeticTraceBound {A : HeightAnalyticProviders} {G : HardBlockGeometry}
    {S : SecondPoissonSpectralBlock} {q : ℕ} {R : RawSpectralBox} {χ ε : ℝ}
    {F : SpectralScaleFactors} (hq : 1 ≤ (q : ℝ)) (hε : 0 ≤ ε)
    (tag : Option SpectralArithmeticDyad)
    (hPowers : SpectralComponentPowers G q R χ ε (spectralCauchyPrefactor G S) S.groupedSequenceNorm F)
    (hCompare : GroupedSpectralComparison A G S q R tag F)
    (hEnvelope : ∀ j ∈ Finset.range S.count, ∀ f c,
      let D := S.term j
      let K := D.traceAt G f
      c ∈ spectralComponentIndices K.level D.pair.P tag →
        K.inRawDyads (A.spectralData K.level D.pair.P K.left K.right K.test c) q R ∧
        SpectralPointwiseEnvelope D A G f c F) :
    spectralCauchyPrefactor G S * ‖signedSpectralArithmeticTrace A G S tag‖ ≤
      18 * (q : ℝ)^(2*(spectralEnvelopeExponent G R χ + ε)) := by
  have hGrouped := groupedSpectralBound_unsplit tag hPowers hCompare hEnvelope
  have hExp (b : SpectralBudgetCase) : spectralBranchExponent G R b χ ≤ spectralEnvelopeExponent G R χ := by
    unfold spectralEnvelopeExponent
    cases b
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  let e := spectralEnvelopeExponent G R χ + ε
  have hPower (b : SpectralBudgetCase) :
      spectralCauchyPrefactor G S * F.groupedMajorant S.groupedSequenceNorm b ≤ 2 * (q : ℝ)^(2*e) := by
    refine (spectralComponentProductBound hq hε hPowers b).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    apply Real.rpow_le_rpow_of_exponent_le hq
    dsimp [e]
    linarith only [hExp b]
  refine (mul_le_mul_of_nonneg_left hGrouped hPowers.pairCauchy.1).trans ?_
  have hSum := add_le_add (add_le_add (hPower .density) (hPower .diagonal)) (hPower .continuous)
  calc
    _ = 3 * (spectralCauchyPrefactor G S * F.groupedMajorant S.groupedSequenceNorm .density +
        spectralCauchyPrefactor G S * F.groupedMajorant S.groupedSequenceNorm .diagonal +
        spectralCauchyPrefactor G S * F.groupedMajorant S.groupedSequenceNorm .continuous) := by
      unfold SpectralScaleFactors.groupedTotalMajorant
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hSum (by norm_num)).trans_eq (by ring)

private theorem spectralArithmeticGeometry {G : HardBlockGeometry} {R : RawSpectralBox}
    {a : SpectralArithmeticExponents} {q : ℕ} {k lam χ δ : ℝ}
    (hG : G.Valid q k lam χ δ) (hB : SpectralBlockGeometry G.box R lam χ δ)
    (hRaw : RawSpectralAdmissible (spectralArithmeticRawBox R a) χ) :
    (G.withBranch (.spectrum (spectralArithmeticRawBox R a))).Valid q k lam χ δ := by
  have hScales : (G.withBranch (.spectrum (spectralArithmeticRawBox R a))).ScaleIdentity q := by
    obtain ⟨hA,hB',hM,hN,hd,hJ,hD,ha,hb,hr,hdd,hj,ht⟩ := hG.actualScales
    exact ⟨hA,hB',hM,hN,hd,hJ,hD,ha,hb,hr,hdd,hj,ht⟩
  exact ⟨hG.modulus, hG.length, hG.xNonneg, hG.yNonneg, hG.numeratorRange, hScales,
    ⟨hB.residual, hRaw, hB.reducedA, hB.reducedB, hB.frequency, hB.shortFactor,
      hB.shortLower, hB.shortRange⟩⟩

/-- The four arithmetic labels cost one reserved power. Apply the finite
budget to each raw box, sum the trace, and take a single square root. -/
theorem spectralHardSourceBound {A : HeightAnalyticProviders} {M₁ M₂ : Mollifier}
    (hA : LocalAnalyticContracts A M₁ M₂)
    {k ρ lam χ ε δ Δ η : ℝ} (hlim : k < 6/11) (hχ : 0 ≤ χ) (hε : 0 < ε)
    (hlam : lam ≤ 1/44) (hfreq : 4*lam+χ ≤ 1/11) (hsep : lam+χ/4+δ ≤ 3/22)
    (hRows : ∀ i, HeightRows k ρ lam χ i + 5*ε ≤ -Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop, ∀ G context R value,
      G.Valid q k lam χ δ → G.branch = .spectrum R →
      SpectralHardSource A G context q η R χ ε value →
      ‖value‖ ≤ C * ((G.gcd : ℝ)⁻¹ * (q : ℝ)^(-Δ-3*ε)) := by
  obtain ⟨N,hN,hCount⟩ := spectralArithmeticDyads_card_eventually_le hε
  refine ⟨Real.sqrt (18*N), by positivity, ?_⟩
  filter_upwards [hCount] with q hCount
  intro G context R value hG hBranch h
  let S := context.secondPoisson
  have hq : 1 ≤ q := by have := hG.modulus; omega
  have hqR : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq₀ : 0 < (q : ℝ) := zero_lt_one.trans_le hqR
  have hB : SpectralBlockGeometry G.box R lam χ δ := by
    simpa only [HardBlockGeometry.BranchValid, hBranch] using hG.branchValid
  have hExp := rawSpectralSubdyad_exponents_le_one hB.residual hB.raw hfreq hsep
    hB.reducedA hB.reducedB hB.frequency (hB.shortFactor.trans_le hB.shortRange)
  have hCard : (S.arithmeticDyads.card : ℝ) ≤ N*(q : ℝ)^ε :=
    hCount S (spectralArithmeticDyads_card_le hq hExp (fun j hj => (h.1 j hj).1))
  obtain ⟨exponentsAt,hAt⟩ := h.2.2
  let e := -Δ-4*ε+G.box.h/2+|G.box.r|/2
  have hPart (tag : Option SpectralArithmeticDyad) (htag : tag ∈ S.arithmeticDyads) :
      spectralCauchyPrefactor G S * ‖signedSpectralArithmeticTrace A G S tag‖ ≤
        18 * (q : ℝ)^(2*e) := by
    let W := spectralArithmeticRawBox R (exponentsAt tag)
    obtain ⟨hRaw,F,hPow,hData,hCompare⟩ := hAt tag htag
    have hEnv (j : ℕ) (hj : j ∈ Finset.range S.count) (f : ℝ × ℝ)
        (c : Option SpectralArithmeticComponent) :
        let D := S.term j
        let K := D.traceAt G f
        c ∈ spectralComponentIndices K.level D.pair.P tag →
          K.inRawDyads (A.spectralData K.level D.pair.P K.left K.right K.test c) q W ∧
          SpectralPointwiseEnvelope D A G f c F := fun hc =>
      ⟨(hData j hj f c hc).1,
        spectralDyadEnvelope_pointwise hA (h.1 j hj).1 (h.1 j hj).2.2 f c
          (mem_spectralComponentIndices.mp hc).1 (hData j hj f c hc).2⟩
    have hBound := spectralArithmeticTraceBound hqR hε.le tag hPow hCompare hEnv
    have hW := spectralArithmeticGeometry hG hB hRaw
    have hRawBudget := hardBlockBudget (ρ := ρ) hW hlim hχ hlam hfreq hsep
    change spectralEnvelopeExponent G W χ - G.box.h/2 - |G.box.r|/2 ≤
      (HardBranch.spectrum W).budget k ρ lam χ at hRawBudget
    have hRow := hardBranchBudget_le hRows (.spectrum W)
    have he : spectralEnvelopeExponent G W χ + ε ≤ e := by
      dsimp [e]
      linarith only [hRawBudget,hRow]
    exact hBound.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hqR (by linarith only [he])) (by norm_num))
  have hCS := h.2.1
  rw [signedSpectralTrace_exact hA (fun j hj => ⟨(h.1 j hj).1,(h.1 j hj).2.2⟩)] at hCS
  have hPref : 0 ≤ spectralCauchyPrefactor G S := by
    have hShort := hG.actualScales.shortFactorAtLeastOne
    have hDenom := hG.actualScales.positiveB
    unfold spectralCauchyPrefactor
    positivity
  have hScale : 0 ≤ G.poissonNorm q := by
    rw [hardBlockPoissonNormalization hG]
    positivity
  have hBound := spectralArithmeticSumSaving hqR hε.le hN.le (by norm_num : (0 : ℝ) ≤ 18)
    hPref hScale hCard hPart hCS
  have hExponent : -G.box.h/2-|G.box.r|/2 + (e+ε) = -Δ-3*ε := by dsimp [e]; ring
  calc
    _ ≤ Real.sqrt (18*N) * (G.poissonNorm q * (q : ℝ)^(e+ε)) := hBound.trans_eq (by ring)
    _ = _ := by
      rw [hardBlockPoissonNormalization hG, mul_assoc ((G.gcd : ℝ)⁻¹), ← Real.rpow_add hq₀, hExponent]

/-- All first-Poisson modes in the current modulus, denominator and
grouped frequency slot. Each origin names a physical line of this block. -/
def TypeILine.retainedOrigins (D : TypeILine) (S : HardReductionContext)
    (G : HardBlockGeometry) (n : ℤ) : Finset (ℕ × ℤ) := by
  classical
  exact ((Finset.range S.lines.count).product
    ((Finset.Icc (-(D.firstCutoff : ℤ)) (D.firstCutoff : ℤ)).erase 0)).filter fun a =>
      let L := S.lines.line a.1
      0 < n ∧ L.d = G.gcd ∧ D.u = L.u ∧
      (L.v : ℤ) = (D.f : ℤ)*D.vDivisor*n ∧ L.aInt ∈ S.numeratorSupport ∧
      D.frequency = L.displacement*a.2

/-- The completion is built from the AFE profiles of the originating
block, at its displaced height and on the actual retained divisor lattice. -/
structure TypeILine.fromBlock (D : TypeILine) (S : HardReductionContext)
    (G : HardBlockGeometry) (η : ℝ) : Prop where
  orientation : Orientation S.orientation
  displaced : D.height = displacedHeight η S.orientation G.box.r D.height.re
  frequencySize : |(D.frequency : ℝ)| ≤ G.frequencyLength
  sameProfile : D.lineProfile = S.profile
  shortRange : 0 < D.f ∧ D.f ≤ S.denominatorCutoff
  originsExact : ∀ n, D.origins n = D.retainedOrigins S G n
  samplesExact : ∀ n, n ∈ D.sampleSupport ↔ (D.retainedOrigins S G n).Nonempty
  intervalCovers : ∀ n ∈ D.sampleSupport, D.lower ≤ n ∧ n ≤ D.upper

/-- The arithmetic coefficient outside the Type I completion. In the
remaining variable n the coefficient is one, including at nonsquarefree n. -/
def TypeILine.splitWeight (D : TypeILine) (S : HardReductionContext) (G : HardBlockGeometry) : ℂ :=
  (typeIDivisorWeight S.denominatorCutoff G.gcd D.f D.vDivisor : ℂ)

/-- At d=f=v_d=1 the short convolution supplies -1 at denominator 4,
whose original Möbius coefficient vanishes. -/
theorem typeIUnitLongFactorFour (A : ℂ) :
    (typeIDivisorWeight 1 1 1 1 : ℂ) * A = -A ∧
    (ArithmeticFunction.moebius 4 : ℂ) * A = 0 := by
  obtain ⟨h₄,h₁⟩ := denominatorTypeIAtFour
  simp [typeIDivisorWeight, h₄, h₁]

theorem typeIActualAFEAmplitude {D : TypeILine} {S : HardReductionContext}
    {G : HardBlockGeometry} {η : ℝ} (h : D.fromBlock S G η) (n : ℤ) :
    D.amplitude n = ∑ a ∈ D.retainedOrigins S G n, S.firstMode D.height a := by
  simp only [TypeILine.amplitude, h.sameProfile, h.originsExact, HardReductionContext.firstMode]

/-- The endpoints cover the entire retained divisor lattice. -/
theorem typeISharpEqSmoothOfFromBlock {D : TypeILine} {S : HardReductionContext}
    {G : HardBlockGeometry} {η : ℝ} (h : D.fromBlock S G η) :
    D.sharp G = D.smooth G := by
  unfold TypeILine.sharp TypeILine.smooth
  rw [Finset.filter_eq_self.mpr h.intervalCovers]

/-- Every retained sample survives the hard endpoint interpolation. -/
theorem typeISharpAtRetainedSample {D : TypeILine} {S : HardReductionContext}
    {G : HardBlockGeometry} {η : ℝ} {n : ℤ} (h : D.fromBlock S G η)
    (hn : n ∈ D.sampleSupport) (hL : 0 < D.length G) :
    D.sharp G ((n : ℝ)/D.length G) = D.smooth G ((n : ℝ)/D.length G) := by
  rw [D.sharp_at G hL n, ite_eq_left (h.intervalCovers n hn)]

/-- The interval [2,2] cannot cover a retained sample at 1. -/
theorem typeICroppedSingletonImpossible {D : TypeILine} {S : HardReductionContext}
    {G : HardBlockGeometry} {η : ℝ} (hOne : (1 : ℤ) ∈ D.sampleSupport)
    (h : ({ D with lower := 2, upper := 2 } : TypeILine).fromBlock S G η) : False := by
  have hLower : (2 : ℤ) ≤ 1 := (h.intervalCovers 1 hOne).1
  norm_num at hLower

/-- The completed coefficient sums the actual AFE amplitudes over all
retained samples. The hard endpoints exclude none of them. -/
theorem typeIActualAFECoefficient {D : TypeILine} {S : HardReductionContext}
    {G : HardBlockGeometry} {η : ℝ} (h : D.fromBlock S G η)
    (hL : 0 < D.length G) (q : ℕ) (a : ZMod D.u) :
    D.coefficient G q a =
      (∑ n ∈ D.sampleSupport,
        (∑ b ∈ D.retainedOrigins S G n, S.firstMode D.height b) *
          Complex.exp ((2*Real.pi*(D.phase G q/((n : ℝ)/D.length G) -
            (n : ℝ)*(a.val : ℝ)/D.u) : ℝ)*Complex.I)) / (D.u : ℂ) := by
  have hoff (n : ℤ) (hn : n ∉ D.sampleSupport) :
      oscillatorySample D.u (D.length G) (D.phase G q) (D.sharp G) a n = 0 := by
    unfold oscillatorySample
    rw [typeISharpEqSmoothOfFromBlock h]
    unfold TypeILine.smooth
    rw [typeIGridProfile_at hL, ite_eq_right hn, zero_mul]
  unfold TypeILine.coefficient oscillatoryCompletionCoeff
  rw [tsum_eq_sum hoff]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  unfold oscillatorySample
  rw [typeISharpAtRetainedSample h hn hL]
  unfold TypeILine.smooth
  rw [typeIGridProfile_at hL, ite_eq_left hn, typeIActualAFEAmplitude h n]

/-- The entire smooth and sharp profiles and all completed coefficients
vanish for a zero originating AFE family at the displaced height. -/
theorem typeIActualAFEZero {D : TypeILine} {S : HardReductionContext}
    {G : HardBlockGeometry} {η : ℝ} (h : D.fromBlock S G η)
    (hz : ∀ j ∈ Finset.range S.lines.count, S.profile j D.height = 0) :
    D.smooth G = 0 ∧ D.sharp G = 0 ∧
      ∀ q : ℕ, (∀ a : ZMod D.u, D.coefficient G q a = 0) ∧
        D.zero G q = 0 ∧ D.nonzero G q = 0 := by
  have hamplitude (n : ℤ) : D.amplitude n = 0 := by
    rw [typeIActualAFEAmplitude h n]
    apply Finset.sum_eq_zero
    intro a ha
    have hline : a.1 ∈ Finset.range S.lines.count :=
      (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1
    simp [HardReductionContext.firstMode, poissonCoefficient, hz a.1 hline]
  have hsmooth : D.smooth G = 0 := by ext x; simp [TypeILine.smooth, typeIGridProfile, hamplitude]
  have hsharp : D.sharp G = 0 := by ext x; simp [TypeILine.sharp, typeIGridProfile, hamplitude]
  have hcoeff (q : ℕ) (a : ZMod D.u) : D.coefficient G q a = 0 := by
    simp [TypeILine.coefficient, hsharp, oscillatoryCompletionCoeff, oscillatorySample]
  exact ⟨hsmooth, hsharp, fun q =>
    ⟨hcoeff q, by simp [TypeILine.zero, hcoeff], by simp [TypeILine.nonzero, hcoeff]⟩⟩

/-- The real weight of the second Poisson summation is determined on the
whole real line by the same normalized majorant used in Cauchy–Schwarz. -/
def TypeIISource.normalizedShortProfile (_D : TypeIISource) (S : HardReductionContext)
    (G : HardBlockGeometry) (u : ℝ) : ℂ :=
  (S.shortMajorant (u / (G.scales.A / G.gcd)) : ℂ)

/-- The paired coefficient is taken from the true first-Poisson profiles
at the two retained frequencies. -/
def TypeIISource.firstPairWeightAt (D : TypeIISource) (S : HardReductionContext)
    (m₀ : ℕ) (Δ : ℤ) : ℂ :=
  ∑ a ∈ D.firstPairsAt m₀ Δ,
    S.typeIIFirstMode D.height D.channel (D.s*D.g*D.α) m₀ a.1 *
      star (S.typeIIFirstMode D.height D.channel (D.s*D.g*D.β) m₀ a.2)

def TypeIISource.actualEqualDifference (D : TypeIISource) (S : HardReductionContext)
    (G : HardBlockGeometry) : ℂ :=
  ∑ m₀ ∈ D.pair.longSupport,
    if 0 ∈ D.pair.deltaSupport then
      D.firstPairWeightAt S m₀ 0 *
        typeIIPeriodized (D.pair.Q * m₀) 0 (D.normalizedShortProfile S G)
    else 0

/-- The separate zero-frequency integral for nonzero differences. -/
def TypeIISource.actualSecondZero (D : TypeIISource) (S : HardReductionContext)
    (G : HardBlockGeometry) : ℂ :=
  ∑ m₀ ∈ D.pair.longSupport, ∑ Δ ∈ D.pair.deltaSupport.erase 0,
    D.firstPairWeightAt S m₀ Δ *
      (((D.pair.Q * m₀ : ℕ) : ℂ)⁻¹ * classicalKloosterman (D.pair.Q * m₀) 0
        ((D.pair.P : ℤ) * Δ) * (∫ u : ℝ, D.normalizedShortProfile S G u))

/-- Separate first-Poisson sources for the equal-difference term and the
zero frequency of the completed nonzero differences. -/
structure TypeIISource.Valid (D : TypeIISource) (S : HardReductionContext)
    (G : HardBlockGeometry) (q : ℕ) (η : ℝ) : Prop where
  pairLevel : 0 < D.pair.Q
  pairFactors : 0 < D.s ∧ 0 < D.g ∧ Nat.Coprime D.α D.β ∧
    D.pair.P * D.s = q ∧ D.pair.Q = D.g * D.α * D.β ∧
    Nat.Coprime D.pair.P D.pair.Q
  longSupport : ∀ m₀ ∈ D.pair.longSupport, 0 < m₀
  smoothWeight : ContDiff ℝ ∞ D.weight
  compactWeight : HasCompactSupport D.weight
  weightEq : D.weight = D.normalizedShortProfile S G
  shortMajorantNonneg : ∀ u, 0 ≤ S.shortMajorant u
  shortMajorantAtOne : S.shortMajorant 1 = 1
  orientation : Orientation S.orientation
  displaced : D.height = displacedHeight η S.orientation G.box.r D.height.re
  secondSummable : ∀ m₀ ∈ D.pair.longSupport, ∀ Δ ∈ D.pair.deltaSupport.erase 0,
    Summable (fun k => typeIIMode (D.pair.Q*m₀) ((D.pair.P : ℤ)*Δ) k D.weight)
  retainedPairs : ∀ m₀ ∈ D.pair.longSupport, ∀ Δ ∈ D.pair.deltaSupport,
    ∀ a ∈ D.firstPairsAt m₀ Δ,
    let L := S.lines.line a.1.1
    let R := S.lines.line a.2.1
    let k₁ := L.displacement * a.1.2
    let k₂ := R.displacement * a.2.2
    a.1.1 ∈ Finset.range S.lines.count ∧ a.2.1 ∈ Finset.range S.lines.count ∧
    a.1.2 ∈ (Finset.Icc (-(D.frequencyCutoff : ℤ)) (D.frequencyCutoff : ℤ)).erase 0 ∧
    a.2.2 ∈ (Finset.Icc (-(D.frequencyCutoff : ℤ)) (D.frequencyCutoff : ℤ)).erase 0 ∧
    L.aInt ∈ S.numeratorSupport ∧ R.aInt ∈ S.numeratorSupport ∧ L.u = R.u ∧
    L.d = G.gcd ∧ R.d = G.gcd ∧
    S.denominatorCutoff < D.s * D.g * D.α ∧
    denominatorTypeIIChannelActive D.channel (D.s * D.g * D.α) m₀ ∧
    S.denominatorCutoff < D.s * D.g * D.β ∧
    denominatorTypeIIChannelActive D.channel (D.s * D.g * D.β) m₀ ∧
    S.typeIIDyad = some (typeIIDyadKey (D.s * D.g * D.α) m₀ D.channel) ∧
    S.typeIIDyad = some (typeIIDyadKey (D.s * D.g * D.β) m₀ D.channel) ∧
    L.v = D.s*D.g*D.α*m₀ ∧ R.v = D.s*D.g*D.β*m₀ ∧
    k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ |(k₁ : ℝ)| ≤ G.frequencyLength ∧ |(k₂ : ℝ)| ≤ G.frequencyLength ∧
    Δ = (D.β : ℤ)*k₁ - D.α*k₂
  shortMajorizes : ∀ m₀ ∈ D.pair.longSupport, ∀ Δ ∈ D.pair.deltaSupport,
    ∀ a ∈ D.firstPairsAt m₀ Δ,
    let L := S.lines.line a.1.1
    let R := S.lines.line a.2.1
    let u := (L.u : ℝ) / (G.scales.A / G.gcd)
    S.shortMajorant u = 1 ∧
      (S.lines.coefficientLeft ((L.aInt : ℝ) / G.scales.A)) ^ 2 ≤ S.shortMajorant u ∧
      (S.lines.coefficientLeft ((R.aInt : ℝ) / G.scales.A)) ^ 2 ≤ S.shortMajorant u
  equalDifferenceCoefficient : ∀ m₀ ∈ D.pair.longSupport, 0 ∈ D.pair.deltaSupport →
    D.pair.longWeight m₀ * D.pair.deltaWeight 0 = D.firstPairWeightAt S m₀ 0
  secondZeroCoefficient : ∀ m₀ ∈ D.pair.longSupport, ∀ Δ ∈ D.pair.deltaSupport.erase 0,
    D.pair.longWeight m₀ * D.pair.deltaWeight Δ = D.firstPairWeightAt S m₀ Δ

theorem typeIIElementarySourceComponents {D : TypeIISource} {S : HardReductionContext}
    {G : HardBlockGeometry} {q : ℕ} {η : ℝ} (h : D.Valid S G q η) :
    D.pair.equalDifference D.weight = D.actualEqualDifference S G ∧
    D.pair.secondZero D.weight = D.actualSecondZero S G := by
  constructor
  · rw [h.weightEq]
    unfold TypeIIPairData.equalDifference TypeIISource.actualEqualDifference
    refine Finset.sum_congr rfl fun m₀ hm => ?_
    by_cases hΔ : 0 ∈ D.pair.deltaSupport
    · simp [hΔ, ← mul_assoc, h.equalDifferenceCoefficient m₀ hm hΔ]
    · simp [hΔ]
  · rw [h.weightEq]
    unfold TypeIIPairData.secondZero TypeIISource.actualSecondZero
    refine Finset.sum_congr rfl fun m₀ hm => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Δ hΔ => ?_
    rw [← mul_assoc, h.secondZeroCoefficient m₀ hm Δ hΔ]
    simp [typeIIMode]

/-- The two elementary contributions and the retained nonzero frequencies
all use precisely the same second-Poisson test. -/
theorem typeIIElementarySource (spec : TypeIICompletionSpec)
    {D : TypeIISource} {S : HardReductionContext} {G : HardBlockGeometry}
    {q : ℕ} {η : ℝ} (h : D.Valid S G q η) :
    ‖D.simple q‖ ≤ D.cost := by
  have hc := typeIIElementarySourceComponents h
  have hcompleted := typeIISplitCompletedPair spec h.pairLevel h.longSupport h.smoothWeight
    h.compactWeight h.secondSummable
  have hraw : D.simple q = D.pair.full D.weight - D.pair.nonzeroModes D.weight := by
    unfold TypeIISource.simple
    rw [hcompleted, add_sub_cancel_right]
  have hseparate : D.pair.full D.weight - D.pair.nonzeroModes D.weight =
      D.actualEqualDifference S G + D.actualSecondZero S G := by
    rw [hcompleted, add_sub_cancel_right, hc.1, hc.2]
  rw [hraw, hseparate, ← hc.1, ← hc.2]
  exact norm_add_le _ _

/-- Fixing the originating block rules out an alteration of its completed
weight off the sampled integers, even if some aggregate remained unchanged. -/
theorem typeIIElementarySourceNoOffSampleBump {D E : TypeIISource}
    {S : HardReductionContext} {q : ℕ} {G : HardBlockGeometry} {η : ℝ}
    (hD : D.Valid S G q η) (hE : E.Valid S G q η)
    (bump : ℝ → ℂ) (hb : ∀ u : ℝ, E.weight u = D.weight u + bump u) :
    ∀ u : ℝ, bump u = 0 := by
  intro u
  specialize hb u
  rw [hD.weightEq, hE.weightEq] at hb
  exact add_left_cancel (hb.symm.trans (add_zero _).symm)

/-- Every admissible branch supplies its actual source and a comparison
against its own independently calculated scale. -/
def HardBlockReduction (A : HeightAnalyticProviders) (G : HardBlockGeometry)
    (context : HardReductionContext) (q : ℕ)
    (i : ℂ × ℕ) (k ρ χ ε η : ℝ) (value : ℂ) (branch : HardBranch) : Prop :=
  let target := hardSourceTarget G q ρ χ ε
  match branch with
  | .typeINonzero =>
    ∃ (count : ℕ) (D : ℕ → TypeILine),
      (∀ j ∈ Finset.range count, (D j).Valid G q ∧ (D j).fromBlock context G η) ∧
      FiniteSourceComparison count value
        (fun j => ‖(D j).splitWeight context G * (D j).nonzero G q‖)
        (fun j => ‖(D j).splitWeight context G‖ * (D j).nonzeroCost G q) target
  | .typeIZero =>
    ∃ (count : ℕ) (D : ℕ → TypeILine),
      (∀ j ∈ Finset.range count, (D j).Valid G q ∧ (D j).fromBlock context G η) ∧
      FiniteSourceComparison count value
        (fun j => ‖(D j).splitWeight context G * (D j).zero G q‖)
        (fun j => ‖(D j).splitWeight context G‖ * (D j).zeroCost q) target
  | .typeIIElementary =>
    ∃ (count : ℕ) (D : ℕ → TypeIISource),
      (∀ j ∈ Finset.range count, (D j).Valid context G q η) ∧
      FiniteSourceComparison count value (fun j => ‖(D j).simple q‖)
        (fun j => (D j).cost) target
  | .spectrum R => SpectralHardSource A G context q η R χ ε value
  | .denominator => False
  | .numeratorWeil =>
    ∃ D : NumeratorGrouping, D.support ⊆ context.numeratorSupport ∧ NumeratorCompletionMatch D G q i A ρ ∧
      D.grouped = A.weil q i ∧
      (G.box.k / 2 < G.box.threshold ρ →
        WeightedSourceComparison value ‖D.original‖
          (numeratorWeilCost G.scales q ε (G.box.threshold ρ)) target)
  | .numeratorRamanujan =>
    ∃ D : NumeratorGrouping, D.support ⊆ context.numeratorSupport ∧ NumeratorCompletionMatch D G q i A ρ ∧
      D.grouped = A.ramanujan q i ∧
      WeightedSourceComparison value ‖D.original‖ (numeratorRamanujanCost G.scales q ε) target
  | .fourthMoment =>
    ∃ (D : NumeratorGrouping) (S : FourthMomentSlots),
      D.support ⊆ context.numeratorSupport ∧ NumeratorCompletionMatch D G q i A ρ ∧ S.Valid G q k χ ∧
      D.grouped = A.fourthRaw q i S.u S.j S.s S.t ∧
      (S.ratio ≤ 1 → WeightedSourceComparison value ‖D.original‖ (S.majorant q ε) target)

theorem hardSourceTarget_nonneg {G : HardBlockGeometry} {q : ℕ} {k ρ lam χ ε δ : ℝ}
    (h : G.Valid q k lam χ δ) : 0 ≤ hardSourceTarget G q ρ χ ε := by
  unfold hardSourceTarget
  rw [hardBlockPoissonNormalization h]
  positivity

/-- Transport the five provider estimates through their genuine source
comparisons. All constants are uniform before choosing the prime, shift and
block. The finite geometry budget is applied to the resulting scale. -/
theorem hardBranchProviderBound {A : HeightAnalyticProviders} {M₁ M₂ : Mollifier} (hA : LocalAnalyticContracts A M₁ M₂)
    {k ρ lam χ ε δ η : ℝ} (hk : k < 6/11) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop, ∀ (i : ℂ × ℕ) (G : HardBlockGeometry)
      (context : HardReductionContext) (v : ℂ),
      G.Valid q k lam χ δ → G.box.k / 2 < G.box.threshold ρ →
      (∀ R, G.branch ≠ .spectrum R) →
      HardBlockReduction A G context q i k ρ χ ε η v G.branch →
      ‖v‖ ≤ C * hardSourceTarget G q ρ χ ε := by
  obtain ⟨C₁,hC₁,hTypeI⟩ := typeINonzeroSource hA.oscillatory
  obtain ⟨C₃,hC₃,hWeil⟩ := hA.numerator.weilCompletion ε hε
  obtain ⟨C₄,hC₄,hRam⟩ := hA.numerator.ramanujanCompletion ε hε
  obtain ⟨C₅,hC₅,hRaw⟩ := hA.numerator.rawFourthMoment ε hε
  let C₆ := Real.sqrt (Real.sqrt C₅)
  have hC₆ : 0 ≤ C₆ := Real.sqrt_nonneg _
  let C := 1+C₁+C₃+C₄+C₆
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  filter_upwards [hWeil,hRam,hRaw,numeratorCollisionBound (χ := χ) hA hk] with q hW hR hF hc
  intro i G context v hg hcut hNoSpec hr
  have htarget := hardSourceTarget_nonneg (ρ := ρ) (ε := ε) hg
  have grow {a : ℝ} (ha : a ≤ C) (hv : ‖v‖ ≤ a * hardSourceTarget G q ρ χ ε) :
      ‖v‖ ≤ C * hardSourceTarget G q ρ χ ε :=
    hv.trans (mul_le_mul_of_nonneg_right ha htarget)
  cases hj : G.branch with
  | typeINonzero =>
    rw [hj] at hr
    obtain ⟨n,d,hd,hcmp⟩ := hr
    exact grow (a := C₁) (by dsimp [C]; linarith)
      (hcmp.bound hC₁.le fun j hj => by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hTypeI (d j) G q (hd j hj).1) (norm_nonneg _)).trans_eq
          (by ring))
  | typeIZero =>
    rw [hj] at hr
    obtain ⟨n,d,hd,hcmp⟩ := hr
    exact grow (a := 1) (by dsimp [C]; linarith)
      (hcmp.bound zero_le_one fun j hj => by
        rw [norm_mul, one_mul]
        exact mul_le_mul_of_nonneg_left (typeIZeroSource (hd j hj).1) (norm_nonneg _))
  | typeIIElementary =>
    rw [hj] at hr
    obtain ⟨n,d,hd,hcmp⟩ := hr
    exact grow (a := 1) (by dsimp [C]; linarith)
      (hcmp.bound zero_le_one fun j hj => by
        simpa only [one_mul] using typeIIElementarySource hA.typeII (hd j hj))
  | spectrum R => exact (hNoSpec R hj).elim
  | denominator =>
    rw [hj] at hr
    exact hr.elim
  | numeratorWeil =>
    rw [hj] at hr
    obtain ⟨D,_,hD,hEq,hcmp⟩ := hr
    apply grow (a := C₃) (by dsimp [C]; linarith)
    apply (hcmp hcut).bound hC₃.le
    rw [numeratorGroupingIdentity hA hD.grouping,hEq]
    simpa only [hD.scales,hD.cutoff,numeratorWeilCost,mul_assoc] using hW i
  | numeratorRamanujan =>
    rw [hj] at hr
    obtain ⟨D,_,hD,hEq,hcmp⟩ := hr
    apply grow (a := C₄) (by dsimp [C]; linarith)
    apply hcmp.bound hC₄.le
    rw [numeratorGroupingIdentity hA hD.grouping,hEq]
    simpa only [hD.scales,numeratorRamanujanCost,mul_assoc] using hR i
  | fourthMoment =>
    rw [hj] at hr
    obtain ⟨D,S,_,hD,hS,hEq,hcmp⟩ := hr
    apply grow (a := C₆) (by dsimp [C]; linarith)
    apply (hcmp (hc i G S hD.scales hS)).bound hC₆
    rw [numeratorGroupingIdentity hA hD.grouping,hEq]
    exact fourthRootBound hC₅.le (norm_nonneg _)
      (by simpa only [mul_assoc] using
        hF i S.u S.j S.s S.t hS.modulus hS.frequency hS.short (hS.short.trans hS.long))


def HardBlocks.reductionContext (B : HardBlocks) (p : Fin 2) (M₁ M₂ : Mollifier)
    (q : ℕ) (z : ℂ) (b : ℕ) (η : ℝ) (group : Option TypeIIDyad) : HardReductionContext :=
  let G := B.geometry q b
  let source := B.lineSources q b
  let orientation := B.orientation q b
  ⟨source, B.secondPoisson q z b group, source.denominatorFreeProfile p M₁ M₂ q η orientation G z,
    B.shortMajorant q b, orientation,
    supportAt (if orientation = 1 then M₁ else M₂) q, ⌊(q : ℝ)^G.box.t0⌋₊, group⟩

/-- Every active spectral subdyad uses its own raw box at the physical
factor-group scale and only the retained terms belonging to that subdyad. -/
def TypeIIDyadDisplacementReduction (A : HeightAnalyticProviders) (G : HardBlockGeometry)
    (context : HardReductionContext) (q : ℕ) (i : ℂ × ℕ) (k ρ χ ε η : ℝ)
    (group : TypeIIDyad) (value : ℂ) : Prop :=
  ∃ (vElem : ℂ) (vSpecAt : SpectralSubdyad → ℂ) (RAt : SpectralSubdyad → RawSpectralBox),
    value = vElem + ∑ sub ∈ context.secondPoisson.spectralSubdyads, vSpecAt sub ∧
    HardBlockReduction A (G.withTypeIIDyad q group .typeIIElementary) context
      q i k ρ χ ε η vElem .typeIIElementary ∧
    ∀ sub ∈ context.secondPoisson.spectralSubdyads,
      let R := RAt sub
      RawSpectralAdmissible R χ ∧ R.a = G.box.a' ∧ R.b = G.box.b' ∧ R.j = G.box.j ∧
      R.t = (G.withTypeIIDyad q group .typeIIElementary).box.t ∧
      HardBlockReduction A (G.withTypeIIDyad q group (.spectrum R))
        (context.withSpectralSubdyad sub) q i k ρ χ ε η (vSpecAt sub) (.spectrum R)

/-- The Type I completions share the parent geometry. Each canonical Type
II dyad has its own completed pair and integrability hypotheses. -/
def DenominatorDisplacementReduction (A : HeightAnalyticProviders) (B : HardBlocks) (p : Fin 2)
    (M₁ M₂ : Mollifier) (W : ℕ → ℂ → ℂ) (τ T : ℕ → ℝ) (q : ℕ) (z : ℂ) (b : ℕ)
    (k ρ χ ε η : ℝ) : Prop :=
  let G := B.geometry q b
  let context := B.reductionContext p M₁ M₂ q z b η none
  let BI := B.withTypeIProfile p M₁ M₂ η
  DisplacedProfileIntegrable W τ T BI η q z b ∧
    (∃ vNonzero vZero : ℂ, displacedIntegral W τ T BI η q z b = vNonzero + vZero ∧
      HardBlockReduction A (G.withBranch .typeINonzero) context q (z,b) k ρ χ ε η vNonzero .typeINonzero ∧
      HardBlockReduction A (G.withBranch .typeIZero) context q (z,b) k ρ χ ε η vZero .typeIZero) ∧
    ∀ group ∈ B.typeIIDyads q b,
      TypeIIDyadSourceCoverage (B.lineSources q b) G q group →
      let BII := B.withTypeIIDyadProfile p M₁ M₂ η group
      DisplacedProfileIntegrable W τ T BII η q z b ∧
        TypeIIDyadDisplacementReduction A G (B.reductionContext p M₁ M₂ q z b η (some group))
          q (z,b) k ρ χ ε η group (displacedIntegral W τ T BII η q z b)

/-- Numerator routes use their physical displaced integral directly. -/
def HardDisplacementReduction (A : HeightAnalyticProviders) (B : HardBlocks) (p : Fin 2)
    (M₁ M₂ : Mollifier) (W : ℕ → ℂ → ℂ) (τ T : ℕ → ℝ) (q : ℕ) (z : ℂ) (b : ℕ)
    (k ρ χ ε η : ℝ) : Prop :=
  let G := B.geometry q b
  match G.branch with
  | .denominator => DenominatorDisplacementReduction A B p M₁ M₂ W τ T q z b k ρ χ ε η
  | .numeratorWeil | .numeratorRamanujan | .fourthMoment =>
    HardBlockReduction A G (B.reductionContext p M₁ M₂ q z b η none)
      q (z,b) k ρ χ ε η (displacedIntegral W τ T B η q z b) G.branch
  | .typeINonzero | .typeIZero | .typeIIElementary | .spectrum _ => False

private theorem completedPairBound {u v w : ℂ} {C L : ℝ} (h : u = v + w)
    (hv : ‖v‖ ≤ C*L) (hw : ‖w‖ ≤ C*L) : ‖u‖ ≤ (2*C)*L := by
  rw [h]
  exact ((norm_add_le _ _).trans (add_le_add hv hw)).trans_eq (by ring)

/-- Sum one elementary term and a finite family with a common exponent.
The cardinality estimate supplies the single extra power in this sum. -/
private theorem dyadicBranchSumBound {ι : Type*} {groups : Finset ι} {I : ℂ} {F : ι → ℂ}
    {q C N d e ε : ℝ} (hq : 1 ≤ q) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hCount : (groups.card : ℝ) ≤ N*q^ε)
    (hI : ‖I‖ ≤ C*(d*q^e)) (hF : ∀ g ∈ groups, ‖F g‖ ≤ C*(d*q^e)) :
    ‖I + ∑ g ∈ groups, F g‖ ≤ (C*(1+N))*d*q^(e+ε) := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hone : 1 ≤ q^ε := Real.one_le_rpow hq hε
  let L := C*(d*q^e)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hb : 1+(groups.card : ℝ) ≤ (1+N)*q^ε :=
    (add_le_add hone hCount).trans_eq (by ring)
  calc
    _ ≤ ‖I‖ + ∑ g ∈ groups, ‖F g‖ := (norm_add_le _ _).trans
      (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ L + ∑ _g ∈ groups, L := add_le_add hI (Finset.sum_le_sum hF)
    _ = (1+(groups.card : ℝ))*L := by rw [Finset.sum_const, nsmul_eq_mul, add_mul, one_mul]
    _ ≤ ((1+N)*q^ε)*L := mul_le_mul_of_nonneg_right hb hL
    _ = _ := by
      rw [Real.rpow_add hq₀]
      dsimp [L]
      ring

/-- Within one Type II factor group, charge the number of active spectral
subdyads once. The elementary term uses the same uniform bound. -/
theorem spectralSubdyadBranchBound {subs : Finset SpectralSubdyad} {E : ℂ}
    {F : SpectralSubdyad → ℂ} {q C N d Δ ε : ℝ}
    (hq : 1 ≤ q) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hCount : (subs.card : ℝ) ≤ N*q^ε)
    (hE : ‖E‖ ≤ C*(d*q^(-Δ-3*ε)))
    (hF : ∀ sub ∈ subs, ‖F sub‖ ≤ C*(d*q^(-Δ-3*ε))) :
    ‖E + ∑ sub ∈ subs, F sub‖ ≤ (C*(1+N))*(d*q^(-Δ-2*ε)) := by
  simpa only [show -Δ-3*ε+ε = -Δ-2*ε by ring, mul_assoc] using
    dyadicBranchSumBound hq hε hC hd hCount hE hF

/-- Add the actual Type II factor-group integrals at the cost of their own
cardinality, after summing any spectral subdyads within them. -/
theorem denominatorGroupedBranchBound {groups : Finset TypeIIDyad} {I : ℂ} {F : TypeIIDyad → ℂ}
    {q C N d Δ ε : ℝ} (hq : 1 ≤ q) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hCount : (groups.card : ℝ) ≤ N*q^ε)
    (hI : ‖I‖ ≤ C*(d*q^(-Δ-2*ε)))
    (hF : ∀ g ∈ groups, ‖F g‖ ≤ C*(d*q^(-Δ-2*ε))) :
    ‖I + ∑ g ∈ groups, F g‖ ≤ (C*(1+N))*d*q^(-Δ-ε) := by
  simpa only [show -Δ-2*ε+ε = -Δ-ε by ring] using
    dyadicBranchSumBound hq hε hC hd hCount hI hF

/-- A leaf at its own scales uses one row of the height budget. One small
power is reserved for each of the spectral-subdyad, factor-dyad and
gcd-weighted block sums. -/
theorem hardBranchSaving_of_bound {G : HardBlockGeometry} {q : ℕ} {value : ℂ}
    {k ρ lam χ ε δ Δ C : ℝ}
    (hG : G.Valid q k lam χ δ) (hlim : k < 6/11) (hχ : 0 ≤ χ)
    (hlam : lam ≤ 1/44) (hfreq : 4*lam+χ ≤ 1/11) (hsep : lam+χ/4+δ ≤ 3/22)
    (hRows : ∀ i, HeightRows k ρ lam χ i + 5*ε ≤ -Δ) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (h : ‖value‖ ≤ C * hardSourceTarget G q ρ χ ε) :
    ‖value‖ ≤ C * ((G.gcd : ℝ)⁻¹ * (q : ℝ)^(-Δ-3*ε)) := by
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast (show 1 ≤ q by have := hG.modulus; omega)
  have hq₀ : (0 : ℝ) < q := zero_lt_one.trans_le hq
  have hraw := hardBlockBudget (ρ := ρ) hG hlim hχ hlam hfreq hsep
  have hrow := hardBranchBudget_le hRows G.branch
  have hpow := Real.rpow_le_rpow_of_exponent_le hq
    (show G.localExponent ρ χ + ε ≤ -Δ-3*ε by linarith only [hraw,hrow,hε])
  have hexp : -G.box.h / 2 - |G.box.r| / 2 +
      (G.localExponent ρ χ + G.box.h / 2 + |G.box.r| / 2 + ε) =
      G.localExponent ρ χ + ε := by ring
  have hscale : hardSourceTarget G q ρ χ ε =
      (G.gcd : ℝ)⁻¹ * (q : ℝ)^(G.localExponent ρ χ + ε) := by
    unfold hardSourceTarget
    rw [hardBlockPoissonNormalization hG, mul_assoc, ← Real.rpow_add hq₀, hexp]
  rw [hscale] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (G.gcd : ℝ)⁻¹)) hC)

/-- The two unrestricted continuum orientations and the small-product region. -/
inductive EasyRegion where
  | small | original | exchanged

def EasyRegion.value (D : EasyBlockData) (S : DyadicScales) (q : ℕ) : EasyRegion → ℂ
  | .small => D.signedSum q S
  | .original => D.signedSum q S - D.continuumZero q S false
  | .exchanged => D.signedSum q S - D.continuumZero q S true

def EasyRegion.cost (S : DyadicScales) (q : ℕ) (ε : ℝ) : EasyRegion → ℝ
  | .small => (q : ℝ)^(-1+ε) * Real.sqrt S.volume
  | .original => (q : ℝ)^ε *
      (((q : ℝ)/(S.B*S.M))^(-1/6+ε) + Real.sqrt (S.A/S.N) + Real.sqrt (S.M/S.B))
  | .exchanged => (q : ℝ)^ε *
      (((q : ℝ)/(S.A*S.N))^(-1/6+ε) + Real.sqrt (S.B/S.M) + Real.sqrt (S.N/S.A))

def EasyRegion.valid (S : DyadicScales) (q : ℕ) (δ η : ℝ) : EasyRegion → Prop
  | .small => S.volume ≤ (q : ℝ)^(2-2*δ)
  | .original => S.B*S.M ≤ (q : ℝ)^(1-6*δ+η) ∧
        S.A ≤ (q : ℝ)^(-2*δ)*S.N ∧ S.M ≤ (q : ℝ)^(-2*δ)*S.B
  | .exchanged => S.A*S.N ≤ (q : ℝ)^(1-6*δ+η) ∧
        S.B ≤ (q : ℝ)^(-2*δ)*S.M ∧ S.N ≤ (q : ℝ)^(-2*δ)*S.A

/-- Recover the signed finite sum and each exact continuum zero before
applying the estimate for the corresponding easy region. -/
theorem easyRegionSourceBound {A : HeightAnalyticProviders} {M₁ M₂ : Mollifier} (hA : LocalAnalyticContracts A M₁ M₂)
    {δ η ε : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop, ∀ (i : ℂ × ℝ × ℕ) (R : EasyRegion),
      R.valid (A.scales q i) q δ η →
      ‖R.value (A.easyData q i) (A.scales q i) q‖ ≤ C * R.cost (A.scales q i) q ε := by
  obtain ⟨C₁,hC₁,h₁⟩ := hA.easy.small δ ε hδ hε
  obtain ⟨C₂,hC₂,h₂⟩ := hA.easy.unbalanced δ η ε hδ hη hε
  obtain ⟨C₃,hC₃,h₃⟩ := hA.easy.unbalancedExchanged δ η ε hδ hη hε
  let C := C₁+C₂+C₃
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [hA.easy.exactLocal,h₁,h₂,h₃] with q hExact h₁ h₂ h₃
  intro i R hR
  obtain ⟨_,_,_,_,_,hb,hz⟩ := hExact i
  have grow (a : ℝ) (ha : 0 < a) (haC : a ≤ C) (hv :
      ‖R.value (A.easyData q i) (A.scales q i) q‖ ≤ a * R.cost (A.scales q i) q ε) :
      ‖R.value (A.easyData q i) (A.scales q i) q‖ ≤ C * R.cost (A.scales q i) q ε :=
    hv.trans (mul_le_mul_of_nonneg_right haC
      ((mul_nonneg_iff_of_pos_left ha).mp ((norm_nonneg _).trans hv)))
  cases R with
  | small =>
    apply grow C₁ hC₁ (by dsimp [C]; linarith)
    simpa only [EasyRegion.value,EasyRegion.cost,← hb,mul_assoc] using h₁ i hR
  | original =>
    apply grow C₂ hC₂ (by dsimp [C]; linarith)
    simpa only [EasyRegion.value,EasyRegion.cost,← hb,← hz false,mul_assoc] using h₂ i hR
  | exchanged =>
    apply grow C₃ hC₃ (by dsimp [C]; linarith)
    simpa only [EasyRegion.value,EasyRegion.cost,← hb,← hz true,mul_assoc] using h₃ i hR

/-- A recombination tile uses the same AFE and hard-cutoff coefficients
before either integer summation or continuum evaluation. -/
structure RecombinationTile where
  geometry : HardBlockGeometry
  windows : HardLineSources
  mSupport : Finset ℕ
  nSupport : Finset ℕ

def RecombinationTile.scales (D : RecombinationTile) : DyadicScales := D.geometry.scales

def RecombinationTile.kernel (D : RecombinationTile) (p : Fin 2) (M₁ M₂ : Mollifier)
    (q : ℕ) (η : ℝ) (z : ℂ) (t m n : ℝ) : ℂ :=
  let S := D.scales
  let W := D.windows
  let w := if W.reflected then -z else z
  if 0 < m ∧ 0 < n then
    ((∑ a ∈ supportAt M₁ q, coefficient M₁ q a * W.coefficientLeft ((a : ℝ)/S.A) /
      (Real.sqrt a : ℂ)) *
     (∑ b ∈ supportAt M₂ q, star (coefficient M₂ q b) * W.coefficientRight ((b : ℝ)/S.B) /
      (Real.sqrt b : ℂ))) *
    W.momentLeft (m/S.M) * W.momentRight (n/S.N) *
      mellinWeight q p z t η (Real.pi*m*n/q) W.reflected /
      ((m : ℂ)^(1/2+w+(t : ℂ)*Complex.I) * (n : ℂ)^(1/2+w-(t : ℂ)*Complex.I))
  else 0

def RecombinationTile.unrestricted (D : RecombinationTile) (p : Fin 2) (M₁ M₂ : Mollifier)
    (q : ℕ) (η : ℝ) (z : ℂ) (t : ℝ) (mask : ℕ → ℕ → Bool) : ℂ :=
  ∑ m ∈ D.mSupport, ∑ n ∈ D.nSupport,
    if mask m n then D.kernel p M₁ M₂ q η z t m n else 0

def RecombinationTile.continuum (D : RecombinationTile) (p : Fin 2) (M₁ M₂ : Mollifier)
    (q : ℕ) (η : ℝ) (z : ℂ) (t : ℝ) (replaceM replaceN : Bool) : ℂ :=
  if replaceM then
    if replaceN then ∫ m : ℝ, ∫ n : ℝ, D.kernel p M₁ M₂ q η z t m n
    else ∫ m : ℝ, ∑ n ∈ D.nSupport, D.kernel p M₁ M₂ q η z t m n
  else if replaceN then ∑ m ∈ D.mSupport, ∫ n : ℝ, D.kernel p M₁ M₂ q η z t m n
  else D.unrestricted p M₁ M₂ q η z t (fun _ _ => true)

/-- An actual signed integer congruence, using four dyadic windows and
retaining the original coefficient supports and parity factor. -/
def RecombinationTile.congruence (D : RecombinationTile) (p : Fin 2) (M₁ M₂ : Mollifier)
    (q : ℕ) (η : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  let S := D.scales
  let W := D.windows
  let w := if W.reflected then -z else z
  ∑ a ∈ supportAt M₁ q, ∑ b ∈ supportAt M₂ q,
    ∑ m ∈ D.mSupport, ∑ n ∈ D.nSupport,
      let am := (a : ℤ) * m
      let bn := (b : ℤ) * n
      let pos : ℂ := if (q : ℤ) ∣ am-bn then 1 else 0
      let neg : ℂ := if (q : ℤ) ∣ am+bn then (-1)^p.val else 0
      (pos+neg) * coefficient M₁ q a * star (coefficient M₂ q b) *
      W.coefficientLeft ((a : ℝ)/S.A) * W.coefficientRight ((b : ℝ)/S.B) *
      W.momentLeft ((m : ℝ)/S.M) * W.momentRight ((n : ℝ)/S.N) *
      mellinWeight q p z t η (Real.pi*m*n/q) W.reflected /
      ((Real.sqrt a : ℂ) * (Real.sqrt b : ℂ) *
       (m : ℂ)^(1/2+w+(t : ℂ)*Complex.I) * (n : ℂ)^(1/2+w-(t : ℂ)*Complex.I))

inductive RecombinationRegion where
  | small | original | exchanged | hard
  deriving DecidableEq

/-- The first-Poisson zero after returning to the original orientation,
with the principal continuum term subtracted as in (6.1). -/
def RecombinationTile.regularZero (D : RecombinationTile) (p : Fin 2) (M₁ M₂ : Mollifier)
    (q : ℕ) (η : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  let S := D.windows
  let r := Real.log (D.scales.N/D.scales.M) / ell q
  (heightPhase q 1 r t *
    (∑ j ∈ Finset.range S.count, poissonZero (S.profile p M₁ M₂ q η 1 D.geometry z j) t)) -
    ((1+(-1 : ℂ)^p.val) / q) * D.continuum p M₁ M₂ q η z t true true

structure RecombinationSourceData where
  retained : ℕ → Finset ℕ
  tile : ℕ → ℕ → RecombinationTile
  region : ℕ → ℕ → RecombinationRegion
  extendedTile : ℕ → ℤ × ℤ → RecombinationTile
  continuedRegion : ℕ → ℤ × ℤ → RecombinationRegion
  productCutoff : ℕ → ℝ
  extension : ℕ → ℤ × ℤ → Bool
  smallScale : ℕ → ℤ × ℤ → Bool
  easyCount : ℕ → ℕ
  easyRegion : ℕ → ℕ → EasyRegion
  easyTile : ℕ → ℕ → ℕ

def EasyRegion.tileRegion : EasyRegion → RecombinationRegion
  | .small => .small
  | .original => .original
  | .exchanged => .exchanged

/-- The AFE amplitude carried by both the integer congruence and its
continuous zero frequency. The block's normalizing factors cancel the
square roots in the two localized coefficient sequences. -/
def easyTileAmplitude (D : RecombinationTile) (p : Fin 2) (q : ℕ) (η : ℝ)
    (z : ℂ) (t m n : ℝ) : ℂ :=
  let S := D.scales
  let w := if D.windows.reflected then -z else z
  if 0 < m ∧ 0 < n then
    ((Real.sqrt S.volume : ℂ) / ((Real.sqrt S.A : ℂ) * Real.sqrt S.B)) *
      mellinWeight q p z t η (Real.pi*m*n/q) D.windows.reflected /
      ((m : ℂ)^(1/2+w+(t : ℂ)*Complex.I) * (n : ℂ)^(1/2+w-(t : ℂ)*Complex.I))
  else 0

/-- On each easy region the estimated signed block uses the exact tile
of the recombination, including the integer moment supports and AFE branch. -/
structure EasyTileBinding (A : HeightAnalyticProviders) (X : RecombinationSourceData)
    (p : Fin 2) (q : ℕ) (η : ℝ) (z : ℂ) (t : ℝ) (j : ℕ) : Prop where
  retained : X.easyTile q j ∈ X.retained q
  region : (X.easyRegion q j).tileRegion = X.region q (X.easyTile q j)
  scales : A.scales q (z,t,j) = (X.tile q (X.easyTile q j)).scales
  leftWindow : (A.easyData q (z,t,j)).aWindow =
    (X.tile q (X.easyTile q j)).windows.coefficientLeft
  rightWindow : (A.easyData q (z,t,j)).bWindow =
    (X.tile q (X.easyTile q j)).windows.coefficientRight
  mSupport : (A.easyData q (z,t,j)).mSupport = (X.tile q (X.easyTile q j)).mSupport
  nSupport : (A.easyData q (z,t,j)).nSupport = (X.tile q (X.easyTile q j)).nSupport
  mWindow : (A.easyData q (z,t,j)).mWeight =
    fun x => ((X.tile q (X.easyTile q j)).windows.momentLeft x : ℂ)
  nWindow : (A.easyData q (z,t,j)).nWeight =
    fun x => ((X.tile q (X.easyTile q j)).windows.momentRight x : ℂ)
  amplitude : (A.easyData q (z,t,j)).amplitude =
    easyTileAmplitude (X.tile q (X.easyTile q j)) p q η z t

def RecombinationSourceData.originalSum (X : RecombinationSourceData) (p : Fin 2) (M₁ M₂ : Mollifier)
    (q : ℕ) (η : ℝ) (z : ℂ) (t : ℝ) (I : Finset ℕ) (mask : ℕ → ℕ → Bool) : ℂ :=
  ∑ j ∈ I, (X.tile q j).unrestricted p M₁ M₂ q η z t mask

def RecombinationSourceData.arithmeticNorm (X : RecombinationSourceData) (p : Fin 2) (M₁ M₂ : Mollifier)
    (q : ℕ) (η : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  let F := ((parityFamily q p).card : ℂ)
  let ordinary := ∑ j ∈ X.retained q, (X.tile q j).congruence p M₁ M₂ q η z t
  let all := X.originalSum p M₁ M₂ q η z t (X.retained q)
    (fun m n => decide (¬ q ∣ m*n))
  ((((q : ℂ)-1)/(2*F))-1) * ordinary +
    (((1+(-1 : ℂ)^p.val)/q) - (if p = 0 then F⁻¹ else 0)) * all +
    ((1+(-1 : ℂ)^p.val)/q) *
      X.originalSum p M₁ M₂ q η z t (X.retained q) (fun m n => decide (q ∣ m*n))

def RecombinationSourceData.principal (X : RecombinationSourceData) (p : Fin 2) (M₁ M₂ : Mollifier)
    (q : ℕ) (η : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  -((1+(-1 : ℂ)^p.val)/q) *
    X.originalSum p M₁ M₂ q η z t ((X.retained q).filter fun j => X.region q j = .small)
      (fun _ _ => true)

def RecombinationSourceData.continuumComparison (X : RecombinationSourceData) (p : Fin 2) (M₁ M₂ : Mollifier)
    (q : ℕ) (η : ℝ) (z : ℂ) (t : ℝ) (tiles : Finset ℕ) : ℂ :=
  ((1+(-1 : ℂ)^p.val)/q) *
    (∑ j ∈ tiles,
      let D := X.tile q j
      let region := X.region q j
      D.continuum p M₁ M₂ q η z t (decide (region = .exchanged ∨ region = .hard))
        (decide (region = .original ∨ region = .hard)) -
      D.unrestricted p M₁ M₂ q η z t (fun _ _ => true))

/-- Euler comparison in the hard region, after the principal subtraction. -/
def RecombinationSourceData.euler (X : RecombinationSourceData) (p : Fin 2) (M₁ M₂ : Mollifier)
    (q : ℕ) (η : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  X.continuumComparison p M₁ M₂ q η z t ((X.retained q).filter fun j => X.region q j = .hard)

/-- The one-variable continuum comparison belongs to the easy regions. -/
def RecombinationSourceData.easyContinuum (X : RecombinationSourceData) (p : Fin 2) (M₁ M₂ : Mollifier)
    (q : ℕ) (η : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  X.continuumComparison p M₁ M₂ q η z t
    ((X.retained q).filter fun j => X.region q j = .original ∨ X.region q j = .exchanged)

def RecombinationSourceData.gridTerm (X : RecombinationSourceData) (p : Fin 2) (M₁ M₂ : Mollifier)
    (q : ℕ) (η : ℝ) (z : ℂ) (t : ℝ) (mask : ℕ → ℤ × ℤ → Bool) (g : ℤ × ℤ) : ℂ :=
  if mask q g then (X.extendedTile q g).regularZero p M₁ M₂ q η z t else 0

/-- The regular grid past the large-product cutoff is part of the
truncation error. The small-scale region has its own row. -/
def RecombinationSourceData.largeProductGrid (X : RecombinationSourceData)
    (q : ℕ) (g : ℤ × ℤ) : Bool :=
  let S := (X.extendedTile q g).scales
  decide (1 ≤ S.M ∧ 1 ≤ S.N ∧ X.productCutoff q < S.M * S.N)

def RecombinationSourceData.largeProductAfe (X : RecombinationSourceData)
    (p : Fin 2) (M₁ M₂ : Mollifier) (q : ℕ) (η : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  ((parityFamily q p).card : ℂ)⁻¹ *
    ∑ χ ∈ parityFamily q p,
      (afeProductTail q p χ z t η false (X.productCutoff q) +
        afeProductTail q p χ z t η true (X.productCutoff q)) *
        mollifierValue M₁ q χ * star (mollifierValue M₂ q χ)

def RecombinationSourceData.normError (X : RecombinationSourceData) (p : Fin 2) (M₁ M₂ : Mollifier)
    (q : ℕ) (η : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  X.arithmeticNorm p M₁ M₂ q η z t + X.largeProductAfe p M₁ M₂ q η z t -
    ∑' g, X.gridTerm p M₁ M₂ q η z t X.largeProductGrid g

def easyParity (p : Fin 2) (σ : ℤ) : ℂ := if σ = 1 then 1 else (-1)^p.val

theorem easyParity_norm (p : Fin 2) (σ : ℤ) : ‖easyParity p σ‖ = 1 := by
  unfold easyParity
  split <;> simp [norm_pow]

def RecombinationSourceData.easyTerm (X : RecombinationSourceData) (A : HeightAnalyticProviders)
    (p : Fin 2) (q : ℕ) (z : ℂ) (t : ℝ) (j : ℕ) : ℂ :=
  let i := (z,t,j)
  easyParity p (A.easyData q i).sign *
    (X.easyRegion q j).value (A.easyData q i) (A.scales q i) q

def RecombinationSourceData.error (X : RecombinationSourceData) (A : HeightAnalyticProviders)
    (p : Fin 2) (M₁ M₂ : Mollifier) (q : ℕ) (η : ℝ) (z : ℂ) (t : ℝ) (i : Fin 6) : ℂ :=
  ![X.normError p M₁ M₂ q η z t,
    (∑ j ∈ Finset.range (X.easyCount q), X.easyTerm A p q z t j) +
      X.easyContinuum p M₁ M₂ q η z t,
    X.principal p M₁ M₂ q η z t,
    -(∑' g, X.gridTerm p M₁ M₂ q η z t X.extension g),
    X.euler p M₁ M₂ q η z t,
    -(∑' g, X.gridTerm p M₁ M₂ q η z t X.smallScale g)] i

def HeightPointwiseBound (f : ℕ → ℂ → ℝ → ℂ) (T : ℕ → ℝ) (e : ℝ) (growth : ℕ) : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ = 1/ell q →
    ∀ t ∈ Set.Icc (-(T q)) (T q), ‖f q z t‖ ≤ C*(q : ℝ)^e*(1+|t|)^growth

theorem HeightPointwiseBound.add {f g : ℕ → ℂ → ℝ → ℂ} {T : ℕ → ℝ} {e : ℝ} {growth : ℕ}
    (hf : HeightPointwiseBound f T e growth) (hg : HeightPointwiseBound g T e growth) :
    HeightPointwiseBound (fun q z t => f q z t + g q z t) T e growth := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨K,hK,hg⟩ := hg
  refine ⟨C+K, add_pos hC hK, ?_⟩
  filter_upwards [hf,hg] with q hqf hqg
  intro z hz t ht
  exact (norm_add_le _ _).trans
    ((add_le_add (hqf z hz t ht) (hqg z hz t ht)).trans_eq (by ring))

theorem HeightPointwiseBound.sub {f g : ℕ → ℂ → ℝ → ℂ} {T : ℕ → ℝ} {e : ℝ} {growth : ℕ}
    (hf : HeightPointwiseBound f T e growth) (hg : HeightPointwiseBound g T e growth) :
    HeightPointwiseBound (fun q z t => f q z t - g q z t) T e growth := by
  have hneg : HeightPointwiseBound (fun q z t => -g q z t) T e growth := by
    simpa only [HeightPointwiseBound, norm_neg] using hg
  simpa only [sub_eq_add_neg] using hf.add hneg

/-- The local analytic obligations are imposed on the arithmetic sources:
normalization, easy-region completion, principal subtraction, extension of
the residual grid, Euler summation, and the small-scale grid. -/
structure ErrorSourceSpec (A : HeightAnalyticProviders) (X : RecombinationSourceData)
    (p : Fin 2) (M₁ M₂ : Mollifier) (T : ℕ → ℝ) (E : LocalErrors)
    (k δ η ε : ℝ) (growth : ℕ) : Prop where
  identity : ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ = 1/ell q →
    ∀ t ∈ Set.Icc (-(T q)) (T q), ∀ i,
      E.term q z i t = X.error A p M₁ M₂ q η z t i
  easyTileBinding : ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ = 1/ell q →
    ∀ t ∈ Set.Icc (-(T q)) (T q), ∀ j ∈ Finset.range (X.easyCount q),
      EasyTileBinding A X p q η z t j
  easyTileCoverage : ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ = 1/ell q →
    ∀ t ∈ Set.Icc (-(T q)) (T q), ∀ i ∈ X.retained q, X.region q i ≠ .hard →
    ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
      ∃! j, j ∈ Finset.range (X.easyCount q) ∧ X.easyTile q j = i ∧
        (A.easyData q (z,t,j)).sign = σ
  easyRegion : ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ = 1/ell q →
    ∀ t ∈ Set.Icc (-(T q)) (T q), ∀ j ∈ Finset.range (X.easyCount q),
      (X.easyRegion q j).valid (X.tile q (X.easyTile q j)).scales q δ η
  easyScales : ∃ c > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
    ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ = 1/ell q → ∀ t ∈ Set.Icc (-(T q)) (T q),
      (∑ j ∈ Finset.range (X.easyCount q),
        (X.easyRegion q j).cost (X.tile q (X.easyTile q j)).scales q ε₀)
        ≤ c*(q : ℝ)^(-δ+ε)*(1+|t|)^growth
  gridClassification : ∀ q g,
    let M := (X.extendedTile q g).scales.M
    let N := (X.extendedTile q g).scales.N
    X.smallScale q g = decide (M < 1 ∨ N < 1) ∧
    X.extension q g = decide
      (1 ≤ M ∧ 1 ≤ N ∧ M*N ≤ X.productCutoff q ∧ X.continuedRegion q g ≠ .hard)
  gridSummable : ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ = 1/ell q →
    ∀ t ∈ Set.Icc (-(T q)) (T q),
      Summable (X.gridTerm p M₁ M₂ q η z t X.extension) ∧
        Summable (X.gridTerm p M₁ M₂ q η z t X.smallScale) ∧
        Summable (X.gridTerm p M₁ M₂ q η z t X.largeProductGrid)
  afeProductSummable : ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ = 1/ell q →
    ∀ t ∈ Set.Icc (-(T q)) (T q), ∀ χ ∈ parityFamily q p, ∀ reflected : Bool,
      let tail := afeProductTailTerm q p χ z t η reflected (X.productCutoff q)
      (∀ m, Summable (tail m)) ∧ Summable (fun m => ∑' n, tail m n)
  arithmeticNormEstimate : HeightPointwiseBound (fun q z t => X.arithmeticNorm p M₁ M₂ q η z t) T (-δ+ε) growth
  afeProductEstimate : HeightPointwiseBound (fun q z t => X.largeProductAfe p M₁ M₂ q η z t) T (-δ+ε) growth
  gridProductEstimate : HeightPointwiseBound
    (fun q z t => ∑' g, X.gridTerm p M₁ M₂ q η z t X.largeProductGrid g) T (-δ+ε) growth
  easyContinuumEstimate : HeightPointwiseBound
    (fun q z t => X.easyContinuum p M₁ M₂ q η z t) T (-δ+ε) growth
  principalEstimate : HeightPointwiseBound (fun q z t => X.principal p M₁ M₂ q η z t) T (-δ+ε) growth
  extensionEstimate : HeightPointwiseBound
    (fun q z t => ∑' g, X.gridTerm p M₁ M₂ q η z t X.extension g) T (-δ+ε) growth
  eulerEstimate : HeightPointwiseBound (fun q z t => X.euler p M₁ M₂ q η z t) T (4*k-5/2+ε) growth
  scaleEstimate : HeightPointwiseBound
    (fun q z t => ∑' g, X.gridTerm p M₁ M₂ q η z t X.smallScale g) T (3*k/4-1/2+ε) growth

theorem normLocalErrorSourceBound {A : HeightAnalyticProviders} {X : RecombinationSourceData}
    {p : Fin 2} {M₁ M₂ : Mollifier} {T : ℕ → ℝ} {E : LocalErrors}
    {k δ η ε : ℝ} {growth : ℕ} (h : ErrorSourceSpec A X p M₁ M₂ T E k δ η ε growth) :
    HeightPointwiseBound (fun q z t => X.normError p M₁ M₂ q η z t) T (-δ+ε) growth :=
  (h.arithmeticNormEstimate.add h.afeProductEstimate).sub h.gridProductEstimate

/-- The provider's easy block is localized on the very tile whose signed
congruence and continuous zero enter the error decomposition. -/
theorem easyTileMollifierBinding {A : HeightAnalyticProviders} {M₁ M₂ : Mollifier}
    (hA : LocalAnalyticContracts A M₁ M₂)
    {X : RecombinationSourceData} {p : Fin 2} {T : ℕ → ℝ} {E : LocalErrors}
    {k δ η ε : ℝ} {growth : ℕ} (h : ErrorSourceSpec A X p M₁ M₂ T E k δ η ε growth) :
    ∃ R : ℝ, 1 < R ∧ ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ = 1/ell q →
      ∀ t ∈ Set.Icc (-(T q)) (T q), ∀ j ∈ Finset.range (X.easyCount q),
        EasyTileBinding A X p q η z t j ∧
          (A.easyData q (z,t,j)).Localized (X.tile q (X.easyTile q j)).scales M₁ M₂ q R := by
  obtain ⟨R,hR,hL⟩ := hA.easy.localization
  refine ⟨R,hR,?_⟩
  filter_upwards [h.easyTileBinding,hL] with q hB hL
  intro z hz t ht j hj
  have hb := hB z hz t ht j hj
  exact ⟨hb, hb.scales ▸ hL (z,t,j)⟩

theorem easyLocalErrorSourceBound {A : HeightAnalyticProviders} {M₁ M₂ : Mollifier}
    (hA : LocalAnalyticContracts A M₁ M₂)
    {X : RecombinationSourceData} {p : Fin 2} {T : ℕ → ℝ} {E : LocalErrors}
    {k δ η ε : ℝ} {growth : ℕ} (hδ : 0 < δ) (hη : 0 < η)
    (h : ErrorSourceSpec A X p M₁ M₂ T E k δ η ε growth) :
    HeightPointwiseBound (fun q z t => ∑ j ∈ Finset.range (X.easyCount q), X.easyTerm A p q z t j)
      T (-δ+ε) growth := by
  obtain ⟨c,hc,ε₀,hε₀,hS⟩ := h.easyScales
  obtain ⟨C,hC,hEasy⟩ := easyRegionSourceBound hA hδ hη hε₀
  obtain ⟨_,_,hTile⟩ := easyTileMollifierBinding hA h
  refine ⟨C*c,by positivity,?_⟩
  filter_upwards [h.easyRegion,hS,hEasy,hTile] with q hRegion hScale hBound hTile
  intro z hz t ht
  calc
    _ ≤ ∑ j ∈ Finset.range (X.easyCount q), ‖X.easyTerm A p q z t j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (X.easyCount q), C * (X.easyRegion q j).cost
        (X.tile q (X.easyTile q j)).scales q ε₀ :=
      Finset.sum_le_sum fun j hj => by
        have hb := (hTile z hz t ht j hj).1
        have hv : (X.easyRegion q j).valid (A.scales q (z,t,j)) q δ η := by
          rw [hb.scales]
          exact hRegion z hz t ht j hj
        have hEstimate := hBound (z,t,j) (X.easyRegion q j) hv
        simpa only [RecombinationSourceData.easyTerm, norm_mul, easyParity_norm, one_mul,
          hb.scales] using hEstimate
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hScale z hz t ht) hC.le).trans_eq (by ring)

private theorem pointwiseErrorIntegralBound {W : ℕ → ℂ → ℂ} {τ Bwin T : ℕ → ℝ}
    {D growth : ℕ} {e : ℝ} {f : ℕ → ℂ → ℝ → ℂ} (hW : EntireWindowFamily W τ Bwin D)
    (hD : growth+2 ≤ D) (hT : ∀ᶠ q in OddPrimeAtTop, 0 < T q)
    (hf : HeightPointwiseBound f T e growth) :
    CircleBound (fun q z => ∫ t in (-(T q))..T q, entireWeight W τ q t * f q z t) e := by
  obtain ⟨Dwt,hDwt,hstrip⟩ := hW.2.1
  obtain ⟨C,hC,hf⟩ := hf
  let kernel := fun t : ℝ => (1+|t|)⁻¹ ^ (2 : ℕ)
  have hi : Integrable kernel := by
    have hh := (integrable_one_add_norm (E := ℝ) (μ := volume)
      (r := (2 : ℝ)) (by simp : (Module.finrank ℝ ℝ : ℝ) < 2))
    simpa [kernel, Real.norm_eq_abs, Real.rpow_neg, Real.rpow_ofNat, inv_pow] using hh
  have hnonneg (t : ℝ) : 0 ≤ kernel t := by unfold kernel; positivity
  let A := ∫ t, kernel t
  have hA : 0 ≤ A := integral_nonneg hnonneg
  refine ⟨Dwt*C*(1+A),by positivity,?_⟩
  filter_upwards [hT,hf] with q hq hf
  intro z hz
  obtain ⟨hτ,hτ₁,_,_⟩ := hW.1 q
  let c := Dwt*C*(q : ℝ)^e/τ q
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let g := fun t : ℝ => c * kernel (t / τ q)
  have hg : Integrable g := ((integrable_comp_div_iff kernel hτ.ne').2 hi).const_mul _
  have hg₀ (t : ℝ) : 0 ≤ g t := mul_nonneg hc (hnonneg _)
  have hb t (ht : t ∈ Set.Ioc (-(T q)) (T q)) :
      ‖entireWeight W τ q t * f q z t‖ ≤ g t := by
    let X := 1+|t/τ q|
    have hX : 1 ≤ X := by dsimp [X]; linarith [abs_nonneg (t/τ q)]
    have hX₀ : 0 < X := zero_lt_one.trans_le hX
    have ht' : |t| ≤ |t/τ q| := by
      rw [abs_div,abs_of_pos hτ]
      exact (le_div_iff₀ hτ).2 (mul_le_of_le_one_right (abs_nonneg _) hτ₁)
    have hw₀ : ‖W q ((t/τ q : ℝ) : ℂ)‖ ≤ Dwt/X^D := by
      simpa [X] using hstrip q (t/τ q) 0
    have hw : ‖entireWeight W τ q t‖ ≤ (τ q)⁻¹*(Dwt/X^D) := by
      unfold entireWeight scaledWeight
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hw₀ (by positivity)
    have hp : (1+|t|)^growth ≤ X^growth :=
      pow_le_pow_left₀ (by positivity) (show 1+|t| ≤ 1+|t/τ q| by linarith) growth
    have hff := hf z hz t ⟨ht.1.le,ht.2⟩
    have hxD : X^(growth+2) ≤ X^D := pow_le_pow_right₀ hX hD
    rw [norm_mul]
    calc
      _ ≤ ((τ q)⁻¹*(Dwt/X^D)) * (C*(q : ℝ)^e*(1+|t|)^growth) :=
        mul_le_mul hw hff (norm_nonneg _) (by positivity)
      _ ≤ ((τ q)⁻¹*(Dwt/X^D)) * (C*(q : ℝ)^e*X^growth) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
      _ = c*(X^growth/X^D) := by dsimp [c]; ring
      _ ≤ c*(X^growth/X^(growth+2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hxD) hc
      _ = g t := by
        change c*(X^growth/X^(growth+2)) = c*X⁻¹^(2 : ℕ)
        rw [pow_add]
        field_simp
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hmeasure := (ae_restrict_iff' (μ := volume) measurableSet_Ioc).mpr (Eventually.of_forall hb)
  refine (norm_integral_le_of_norm_le hg.integrableOn hmeasure).trans ?_
  refine (setIntegral_le_integral hg (Eventually.of_forall hg₀)).trans ?_
  have hmass : ∫ t, g t = Dwt*C*(q : ℝ)^e*A := by
    unfold g
    rw [integral_const_mul,Measure.integral_comp_div,abs_of_pos hτ,smul_eq_mul]
    dsimp [c,A]
    field_simp
  rw [hmass]
  have hn : 0 ≤ (q : ℝ)^e := by positivity
  nlinarith only [mul_nonneg (mul_nonneg hDwt.le hC.le) hn]

theorem localErrorSourceBound {A : HeightAnalyticProviders} {M₁ M₂ : Mollifier}
    (hA : LocalAnalyticContracts A M₁ M₂)
    {X : RecombinationSourceData} {p : Fin 2}
    {W : ℕ → ℂ → ℂ} {τ Bwin T : ℕ → ℝ} {D growth : ℕ} {E : LocalErrors}
    {k δ η ε : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hW : EntireWindowFamily W τ Bwin D) (hD : growth+2 ≤ D)
    (hT : ∀ᶠ q in OddPrimeAtTop, 0 < T q) (h : ErrorSourceSpec A X p M₁ M₂ T E k δ η ε growth)
    (i : Fin 6) :
    CircleBound (fun q z => errorIntegral W τ T E q z i) (ErrorRows k δ i+ε) := by
  apply pointwiseErrorIntegralBound hW hD hT
  have hp : HeightPointwiseBound (fun q z t => X.error A p M₁ M₂ q η z t i)
      T (ErrorRows k δ i+ε) growth := by
    fin_cases i
    · simpa [RecombinationSourceData.error,ErrorRows] using normLocalErrorSourceBound h
    · simpa [RecombinationSourceData.error,ErrorRows] using
        (easyLocalErrorSourceBound hA hδ hη h).add h.easyContinuumEstimate
    · simpa [RecombinationSourceData.error,ErrorRows] using h.principalEstimate
    · simpa [HeightPointwiseBound,RecombinationSourceData.error,ErrorRows] using h.extensionEstimate
    · simpa [RecombinationSourceData.error,ErrorRows] using h.eulerEstimate
    · simpa [HeightPointwiseBound,RecombinationSourceData.error,ErrorRows] using h.scaleEstimate
  obtain ⟨C,hC,hp⟩ := hp
  refine ⟨C,hC,?_⟩
  filter_upwards [hp,h.identity] with q hq he
  intro z hz t ht
  rw [he z hz t ht i]
  exact hq z hz t ht

structure RecombinationSpec (p : Fin 2) (M₁ M₂ : Mollifier) (η : ℝ)
    (T : ℕ → ℝ) (B : HardBlocks) (E : LocalErrors) (A : HeightAnalyticProviders)
    (k δ ε : ℝ) (growth : ℕ) : Prop where
  sources : ∃ X : RecombinationSourceData, ErrorSourceSpec A X p M₁ M₂ T E k δ η ε growth
  continuation : ∀ᶠ q in OddPrimeAtTop, ∀ t : ℝ,
    Tendsto (fun z : ℂ => unmergedMainTerm p M₁ M₂ q
      (z+(t : ℂ)*Complex.I) (z-(t : ℂ)*Complex.I)) (𝓝[≠] 0)
      (𝓝 (combinedMainTerm p M₁ M₂ q t))
  exactLocal : ∀ᶠ q in OddPrimeAtTop, (ell q)⁻¹ < min η (1/2) →
    ∀ z : ℂ, ‖z‖ = 1/ell q → ∀ t ∈ Set.Icc (-(T q)) (T q),
      shiftMomentKernel p M₁ M₂ q z t - shiftMainKernel p M₁ M₂ q z t =
        (∑ b ∈ Finset.range (B.count q), B.residual q z b t) + ∑ i, E.term q z i t

structure LocalHeightSpec (k ρ lam χ ε δ η ξ : ℝ) (growth a : ℕ) (p : Fin 2) (M₁ M₂ : Mollifier)
    (W : ℕ → ℂ → ℂ) (τ T radius : ℕ → ℝ) (A : HeightAnalyticProviders) (B : HardBlocks) (E : LocalErrors) : Prop where
  recombine : RecombinationSpec p M₁ M₂ η T B E A k δ ε growth
  heightCutoff : ∀ᶠ q in OddPrimeAtTop, T q = (q : ℝ)^ξ
  positiveRange : ∀ᶠ q in OddPrimeAtTop, 0 < T q ∧ 1/ell q < radius q
  integrable : HeightIntegrable (entireWeight W τ) (shiftMomentKernel p M₁ M₂)
    (shiftMainKernel p M₁ M₂) radius
  pointwiseHolomorphy : ∀ᶠ q in OddPrimeAtTop,
    ∀ z ∈ Metric.ball (0 : ℂ) (radius q) \ {0}, ∀ t : ℝ,
      DifferentiableAt ℂ (fun w => heightErrorIntegrand p M₁ M₂ W τ q w t) z
  localDerivativeMajorant : ∀ᶠ q in OddPrimeAtTop,
    ∀ z ∈ Metric.ball (0 : ℂ) (radius q) \ {0}, ∃ g : ℝ → ℝ, Integrable g ∧
      ∃ R : ℝ, 0 < R ∧
        Metric.ball z R ⊆ Metric.ball (0 : ℂ) (radius q) \ {0} ∧
        ∀ᵐ t ∂(volume : Measure ℝ), ∀ w ∈ Metric.ball z R,
          ‖deriv (fun v => heightErrorIntegrand p M₁ M₂ W τ q v t) w‖ ≤ g t
  momentContinuation : ∀ᶠ q in OddPrimeAtTop, ∀ t : ℝ,
    Tendsto (fun z => shiftedMoment p M₁ M₂ q (z+(t : ℂ)*Complex.I)
      (z-(t : ℂ)*Complex.I)) (𝓝[≠] (0 : ℂ)) (𝓝 (moment p M₁ M₂ q t))
  diskMajorant : ∀ᶠ q in OddPrimeAtTop, ∃ g : ℝ → ℝ, Integrable g ∧
    ∀ z : ℂ, ‖z‖ < radius q → ∀ t : ℝ,
      ‖entireWeight W τ q t * (shiftMomentKernel p M₁ M₂ q z t -
        shiftMainKernel p M₁ M₂ q z t)‖ ≤ g t

  actualProfiles : HardBlockProfileSpec p M₁ M₂ η B
  poisson : ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ = 1/ell q →
    ∀ b ∈ Finset.range (B.count q),
      PoissonAnalyticSpec q η (B.orientation q b) (B.ratio q b) (B.lineShift q b)
        ((B.lineSources q b).aggregatedProfile p M₁ M₂ q η (B.orientation q b)
          (B.geometry q b) z (B.lineShift q b))
  blockIntegrable : ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ = 1/ell q →
    ∀ b ∈ Finset.range (B.count q), IntervalIntegrable
      (fun t : ℝ => entireWeight W τ q t * B.residual q z b t) volume (-(T q)) (T q)
  errorIntegrable : ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ = 1/ell q → ∀ i, IntervalIntegrable
      (fun t : ℝ => entireWeight W τ q t * E.term q z i t) volume (-(T q)) (T q)
  countBound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop,
    (∑ b ∈ Finset.range (B.count q), ((B.geometry q b).gcd : ℝ)⁻¹) ≤ C*(q : ℝ)^ε
  blockGeometry : ∀ᶠ q in OddPrimeAtTop, ∀ b ∈ Finset.range (B.count q),
    (B.geometry q b).Valid q k lam χ δ
  hardReduction : ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ = 1/ell q →
    ∀ b ∈ Finset.range (B.count q),
      HardDisplacementReduction A B p M₁ M₂ W τ T q z b k ρ χ ε η
  /-- Absolute counting and normalized smooth factors in the unwindowed
  block transfer an upper bound on its AFE weights. The two powers here
  account for those factors, with the external gcd weight retained. -/
  blockMellinTransfer : ∃ C > (0 : ℝ), ∀ᶠ q in OddPrimeAtTop,
    ∀ z : ℂ, ‖z‖ = 1/ell q → ∀ b ∈ Finset.range (B.count q), ∀ t : ℂ,
      |t.im| ≤ H η → ∀ P : ℝ, 0 ≤ P →
      (∀ y : ℝ, ((q : ℝ) ^ (2 : ℕ))⁻¹ ≤ y → ∀ reflected : Bool,
        ‖mellinWeight q p z t η y reflected‖ ≤ P) →
      ‖B.residual q z b t‖ ≤ C * ((B.geometry q b).gcd : ℝ)⁻¹ *
        (q : ℝ)^(growth-a) * (1 + |t.re|)^(growth-a) * P


/-- Apply the provider at each actual geometry before summing the dyads. -/
theorem hardBlockProviderBound {A : HeightAnalyticProviders} {k ρ lam χ ε δ η ξ Δ : ℝ}
    {growth a : ℕ} {p : Fin 2} {M₁ M₂ : Mollifier} {W : ℕ → ℂ → ℂ}
    {τ T radius : ℕ → ℝ} {B : HardBlocks} {E : LocalErrors}
    (hA : LocalAnalyticContracts A M₁ M₂)
    (h : LocalHeightSpec k ρ lam χ ε δ η ξ growth a p M₁ M₂ W τ T radius A B E)
    (hk : 0 < k) (hlim : k < 6/11) (hρ : 0 < ρ) (hε : 0 < ε) (hδ : δ ≤ 1/44)
    (hχ : 0 ≤ χ) (hlam : lam ≤ 1/44) (hfreq : 4*lam+χ ≤ 1/11)
    (hsep : lam+χ/4+δ ≤ 3/22) (hRows : ∀ i, HeightRows k ρ lam χ i + 5*ε ≤ -Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop,
      ∀ z : ℂ, ‖z‖ = 1/ell q → ∀ b ∈ Finset.range (B.count q),
        ‖displacedIntegral W τ T B η q z b‖ ≤ C*((B.geometry q b).gcd : ℝ)⁻¹*(q : ℝ)^(-Δ-ε) := by
  obtain ⟨C,hC,hProvider⟩ := hardBranchProviderBound (ρ := ρ) (lam := lam) (χ := χ)
    (δ := δ) (η := η) hA hlim hε
  obtain ⟨Cs,hCs,hSpectral⟩ := spectralHardSourceBound (ρ := ρ) (η := η)
    hA hlim hχ hε hlam hfreq hsep hRows
  let M := C+Cs
  have hM : 0 < M := add_pos hC hCs
  have hCM : C ≤ M := le_add_of_nonneg_right hCs.le
  have hCsM : Cs ≤ M := le_add_of_nonneg_left hC.le
  obtain ⟨N,hN,hCount⟩ := typeIIDyad_card_eventually_le hε
  obtain ⟨Nsub,hNsub,hCountSub⟩ := spectralSubdyads_card_eventually_le hε
  let K := 2*M*(1+Nsub)
  refine ⟨K*(1+N), by dsimp [K]; positivity, ?_⟩
  filter_upwards [hProvider, hSpectral, h.blockGeometry, h.hardReduction, hardBlockSplitProfile h.actualProfiles,
    h.actualProfiles.denominatorDyad, hardBlockDenominatorCube h.actualProfiles h.blockGeometry,
    hCount, hCountSub] with q hP hSpecP hGeom hRed hSplit hDyad hCube hCard hCardSub
  intro z hz b hb
  let G := B.geometry q b
  have hg : G.Valid q k lam χ δ := hGeom b hb
  have hq : 1 ≤ (q : ℝ) := by
    exact_mod_cast (show 1 ≤ q by have := hg.modulus; omega)
  let L := (G.gcd : ℝ)⁻¹ * (q : ℝ)^(-Δ-2*ε)
  let Lleaf := (G.gcd : ℝ)⁻¹ * (q : ℝ)^(-Δ-3*ε)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLleaf : 0 ≤ Lleaf := by dsimp [Lleaf]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hLUp : Lleaf ≤ L := by
    dsimp [Lleaf,L]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq (by linarith only [hε])) (by positivity)
  have h2CK : 2*M ≤ K := le_mul_of_one_le_right (by positivity)
    (by linarith only [hNsub])
  have hCsub : M*(1+Nsub) ≤ K := by
    calc
      _ ≤ 2*(M*(1+Nsub)) := le_mul_of_one_le_left (by positivity) (by norm_num)
      _ = K := by dsimp [K]; ring
  have leaf (G' : HardBlockGeometry) (context : HardReductionContext) (v : ℂ)
      (hG' : G'.Valid q k lam χ δ)
      (hNoSpec : ∀ R, G'.branch ≠ .spectrum R)
      (hr' : HardBlockReduction A G' context q (z,b) k ρ χ ε η v G'.branch) :
      ‖v‖ ≤ M * ((G'.gcd : ℝ)⁻¹ * (q : ℝ)^(-Δ-3*ε)) := by
    have hgrow := mul_le_mul_of_nonneg_right hCM
      (show 0 ≤ (G'.gcd : ℝ)⁻¹ * (q : ℝ)^(-Δ-3*ε) by positivity)
    exact (hardBranchSaving_of_bound hG' hlim hχ hlam hfreq hsep hRows hε.le hC.le
      (hP (z,b) G' context v hG' (hardBlockThreshold hG' hk hlim hρ hδ) hNoSpec hr')).trans hgrow
  have hr := hRed z hz b hb
  cases hRoute : (B.geometry q b).branch with
  | denominator =>
    simp only [HardDisplacementReduction, hRoute] at hr
    obtain ⟨hIInt,⟨vN,vZ,hI,hNsrc,hZsrc⟩,hGroups⟩ := hr
    have hRes : ResidualHyp G.box lam χ δ := by
      simpa only [HardBlockGeometry.BranchValid, hRoute, G] using hg.branchValid
    have hDy := hDyad b hb hRoute
    have hCub := hCube b hb hRoute
    have entry (g : TypeIIDyad) (hg' : g ∈ B.typeIIDyads q b) :=
      hGroups g hg' (typeIIGroupCoverage_of_lines hg hDy hCub g)
    have hInts (g : TypeIIDyad) (hg' : g ∈ B.typeIIDyads q b) := (entry g hg').1
    have hIBound : ‖displacedIntegral W τ T (B.withTypeIProfile p M₁ M₂ η) η q z b‖ ≤ K*L := by
      obtain ⟨hGN,hGZ⟩ := hardDenominatorTypeIValid hg hRoute
      have hbnd : ‖displacedIntegral W τ T (B.withTypeIProfile p M₁ M₂ η) η q z b‖ ≤ (2*M)*Lleaf :=
        completedPairBound hI (leaf (G.withBranch .typeINonzero) _ vN hGN (by intro R hEq; cases hEq) hNsrc)
          (leaf (G.withBranch .typeIZero) _ vZ hGZ (by intro R hEq; cases hEq) hZsrc)
      exact hbnd.trans (mul_le_mul h2CK hLUp hLleaf hK)
    have hGroupBound (g : TypeIIDyad) (hg' : g ∈ B.typeIIDyads q b) :
        ‖displacedIntegral W τ T (B.withTypeIIDyadProfile p M₁ M₂ η g) η q z b‖ ≤ K*L := by
      let context := B.reductionContext p M₁ M₂ q z b η (some g)
      obtain ⟨vE,vSpecAt,RAt,heq,hElem,hSpec⟩ := (entry g hg').2
      have hCountPoly : context.secondPoisson.spectralSubdyads.card ≤ 243*(q.log2+1)^5 := by
        refine spectralSubdyads_card_le hg.modulus hRes hfreq hsep g RAt ?_
        intro sub hs
        obtain ⟨hRaw,ha,hb',hj,ht,hSrc⟩ := hSpec sub hs
        change SpectralHardSource A (G.withTypeIIDyad q g (.spectrum (RAt sub)))
          (context.withSpectralSubdyad sub) q η (RAt sub) χ ε (vSpecAt sub) at hSrc
        exact ⟨hRaw,ha,hb',hj,ht,fun j hj => (hSrc.1 j hj).1⟩
      have hSubCount := hCardSub context.secondPoisson hCountPoly
      have hElemBound := leaf (G.withTypeIIDyad q g .typeIIElementary) context vE
        (hardTypeIIDyadElementaryValid hg hRes hfreq g) (by intro R hEq; cases hEq) hElem
      have hSpecBound (sub : SpectralSubdyad) (hs : sub ∈ context.secondPoisson.spectralSubdyads) :
          ‖vSpecAt sub‖ ≤ M*Lleaf := by
        obtain ⟨hRaw,ha,hb',hj,ht,hSrc⟩ := hSpec sub hs
        have hGS := (hardTypeIIDyadBranchValid hg hRes hfreq hRaw ha hb' hj ht).2
        have hv := hSpecP (G.withTypeIIDyad q g (.spectrum (RAt sub))) (context.withSpectralSubdyad sub)
          (RAt sub) (vSpecAt sub) hGS rfl hSrc
        exact hv.trans (mul_le_mul_of_nonneg_right hCsM hLleaf)
      rw [heq]
      exact (spectralSubdyadBranchBound hq hε.le hM.le (by positivity) hSubCount
        hElemBound hSpecBound).trans (mul_le_mul_of_nonneg_right hCsub hL)
    have hGroupCount : ((B.typeIIDyads q b).card : ℝ) ≤ N*(q : ℝ)^ε :=
      hCard (B.lineSources q b) G k lam χ δ hg hRes (fun j hj => (hDy j hj).2)
    rw [← displacedIntegral_splitProfile (hSplit z hz b hb),
      displacedIntegral_typeSplit (fun j hj => denominatorShort_lt_of_cube_lt (hCub j hj))
        hIInt (typeIIProfileIntegrable_of_dyads hInts), displacedIntegral_typeIIDyads hInts]
    exact denominatorGroupedBranchBound hq hε.le hK
      (by positivity) hGroupCount hIBound hGroupBound
  | numeratorWeil | numeratorRamanujan | fourthMoment =>
    have hSrc : HardBlockReduction A G (B.reductionContext p M₁ M₂ q z b η none)
        q (z,b) k ρ χ ε η (displacedIntegral W τ T B η q z b) G.branch := by
      simpa only [HardDisplacementReduction, G, hRoute] using hr
    have hNoSpec (R : RawSpectralBox) : G.branch ≠ .spectrum R := by
      change (B.geometry q b).branch ≠ .spectrum R
      rw [hRoute]
      intro hEq
      cases hEq
    have hv : ‖displacedIntegral W τ T B η q z b‖ ≤ K*L :=
      (leaf G _ _ hg hNoSpec hSrc).trans (mul_le_mul
        ((show M ≤ 2*M by linarith only [hM]).trans h2CK) hLUp
        hLleaf hK)
    have hCount0 : ((∅ : Finset TypeIIDyad).card : ℝ) ≤ N*(q : ℝ)^ε := by
      simpa using (show 0 ≤ N*(q : ℝ)^ε by positivity)
    simpa only [Finset.sum_empty, add_zero] using denominatorGroupedBranchBound
      (groups := ∅) (F := fun _ => 0) hq hε.le hK
      (by positivity : 0 ≤ (G.gcd : ℝ)⁻¹) hCount0 hv (by simp)
  | typeINonzero | typeIZero | typeIIElementary | spectrum _ =>
    simp only [HardDisplacementReduction, hRoute] at hr

/-- The analytic reduction takes the five local-provider contracts and the AFE, and
    produces exact Poisson and recombination contracts together with their local costs. -/
structure HeightInputSpec (k : ℝ) (p : Fin 2) (M₁ M₂ : Mollifier) : Prop where
  admissible : M₁.Admissible k ∧ M₂.Admissible k
  reduce : ProductAFESpec →
    ∀ ρ lam χ ε δ : ℝ, 0 < ρ → 0 < lam → 0 < χ → 0 < ε → 0 < δ → ρ < 2*lam →
    ∀ lowerGrowth a : ℕ,
    ∃ ξ : ℝ, 0 < ξ ∧ ∃ growth : ℕ, lowerGrowth ≤ growth ∧ a ≤ growth ∧
      ∀ (W : ℕ → ℂ → ℂ) (τ Bwin : ℕ → ℝ) (D : ℕ),
        2 ≤ D → EntireWindowFamily W τ Bwin D →
        ∃ η : ℝ, 0 < η ∧ η < 1/8 ∧
          ∃ A : HeightAnalyticProviders, LocalAnalyticContracts A M₁ M₂ ∧
          ∃ T radius : ℕ → ℝ, ∃ B : HardBlocks, ∃ E : LocalErrors,
            LocalHeightSpec k ρ lam χ ε δ η ξ growth a p M₁ M₂ W τ T radius A B E

private theorem scaledEntire {W : ℕ → ℂ → ℂ} {τ Bwin : ℕ → ℝ} {D : ℕ}
    (hW : EntireWindowFamily W τ Bwin D) (q : ℕ) :
    EntireWindow (complexScaledWindow W τ q) := by
  have hw := (hW.1 q).2.2.2
  refine ⟨?_, ?_, ?_⟩
  · unfold complexScaledWindow
    exact (hw.1.comp (differentiable_id.div_const _)).const_mul _
  · intro t
    unfold complexScaledWindow
    rw [← Complex.ofReal_div, Complex.mul_im, hw.2.1]
    simp
  · intro t
    unfold complexScaledWindow
    rw [neg_div, hw.2.2 (t / (τ q : ℂ))]

private theorem windowReal_eq (W : ℕ → ℂ → ℂ) (τ : ℕ → ℝ) (q : ℕ) (t : ℝ) :
    complexScaledWindow W τ q (t : ℂ) = entireWeight W τ q t := by
  simp only [complexScaledWindow, entireWeight, scaledWeight, Complex.ofReal_div]

private theorem integrable_weighted_sub {w f g : ℝ → ℂ}
    (hf : Integrable (fun t => w t * f t)) (hg : Integrable (fun t => w t * g t)) :
    Integrable (fun t => w t * (f t-g t)) := by
  have h : (fun t => w t * (f t-g t)) =
      (fun t => w t * f t) - (fun t => w t * g t) := by
    funext t
    exact mul_sub _ _ _
  rw [h]
  exact hf.sub hg

/-- Integrate the pointwise zero/diagonal recombination, splitting the full real line first
    and displacing only the exact zero-subtracted hard blocks. -/
theorem localHeightIdentity {k ρ lam χ ε δ η ξ : ℝ} {growth a : ℕ} {p : Fin 2} {M₁ M₂ : Mollifier}
    {W : ℕ → ℂ → ℂ} {τ T radius Bwin : ℕ → ℝ} {D : ℕ} {B : HardBlocks} {E : LocalErrors}
    (hη : 0 < η) (hW : EntireWindowFamily W τ Bwin D)
    {A : HeightAnalyticProviders} (h : LocalHeightSpec k ρ lam χ ε δ η ξ growth a p M₁ M₂ W τ T radius A B E) :
    ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ = 1/ell q →
      shiftedHeightError p M₁ M₂ W τ q z =
      (∑ b ∈ Finset.range (B.count q), displacedIntegral W τ T B η q z b) +
      (∑ b ∈ Finset.range (B.count q), verticalIntegral W τ T B η q z b) +
      (∑ i, errorIntegral W τ T E q z i) + tailIntegral p M₁ M₂ W τ T q z := by
  filter_upwards [h.recombine.exactLocal, h.positiveRange, h.integrable, h.poisson,
    h.actualProfiles.coordinateIdentity,
    h.blockIntegrable, h.errorIntegrable, eventually_inv_log_lt η hη]
    with q heq hr hi hp hprofile hb he hq
  intro z hz
  let main := fun t : ℝ => entireWeight W τ q t *
    (shiftMomentKernel p M₁ M₂ q z t - shiftMainKernel p M₁ M₂ q z t)
  let first := fun b t => entireWeight W τ q t * B.residual q z b (t : ℂ)
  let rest := fun (i : Fin 6) t => entireWeight W τ q t * E.term q z i t
  have hzrad : ‖z‖ < radius q := hz.trans_lt hr.2
  have hmain : Integrable main := integrable_weighted_sub (hi z hzrad).1 (hi z hzrad).2
  have hle : -(T q) ≤ T q := by linarith [hr.1]
  have split : shiftedHeightError p M₁ M₂ W τ q z =
      (∫ t in (-(T q))..T q, main t) + tailIntegral p M₁ M₂ W τ T q z := by
    rw [intervalIntegral.integral_of_le hle]
    exact (integral_add_compl measurableSet_Ioc hmain).symm
  have hfirst : IntervalIntegrable (fun t => ∑ b ∈ Finset.range (B.count q), first b t)
      volume (-(T q)) (T q) := by
    have hEq : (fun t => ∑ b ∈ Finset.range (B.count q), first b t) =
        ∑ b ∈ Finset.range (B.count q), first b := by
      funext t
      rw [Finset.sum_apply]
    rw [hEq]
    exact IntervalIntegrable.sum _ (f := first) (fun b hb' => hb z hz b hb')
  have hrest : IntervalIntegrable (fun t => ∑ i, rest i t) volume (-(T q)) (T q) := by
    have hEq : (fun t => ∑ i, rest i t) = ∑ i, rest i := by
      funext t
      rw [Finset.sum_apply]
    rw [hEq]
    exact IntervalIntegrable.sum Finset.univ (f := rest) (fun i _ => he z hz i)
  have decomp : ∫ t in (-(T q))..T q, main t =
      ∫ t in (-(T q))..T q,
        (∑ b ∈ Finset.range (B.count q), first b t) + ∑ i, rest i t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc (-(T q)) (T q) := by simpa [Set.uIcc_of_le hle] using ht
    simp only [main, first, rest, heq hq z hz t ht', mul_add, Finset.mul_sum]
  rw [split, decomp, intervalIntegral.integral_add hfirst hrest,
    intervalIntegral.integral_finsetSum (fun b hb' => hb z hz b hb'),
    intervalIntegral.integral_finsetSum (fun i _ => he z hz i)]
  have hc : (∑ b ∈ Finset.range (B.count q), ∫ t in (-(T q))..T q, first b t) =
      ∑ b ∈ Finset.range (B.count q),
        (displacedIntegral W τ T B η q z b + verticalIntegral W τ T B η q z b) := by
    apply Finset.sum_congr rfl
    intro b hb'
    have Hc := (hp z hz b hb').contour _ (scaledEntire hW q) _ hr.1
    rw [← hprofile z hz b hb'] at Hc
    unfold displacedIntegral verticalIntegral BlockWeight HardBlocks.residual
    simp only [first, HardBlocks.residual, ← windowReal_eq W τ q]
    calc
      _ = _ := Hc
      _ = _ := by abel
  rw [hc, Finset.sum_add_distrib]
  rfl

private theorem circleBound_add {f g : ℕ → ℂ → ℂ} {e : ℝ}
    (hf : CircleBound f e) (hg : CircleBound g e) : CircleBound (fun q z => f q z + g q z) e := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C+D, by positivity, ?_⟩
  filter_upwards [hf,hg] with q hf hg
  intro z hz
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf z hz) (hg z hz))

private theorem circleBound_mono {f : ℕ → ℂ → ℂ} {e d : ℝ}
    (h : e ≤ d) (hf : CircleBound f e) : CircleBound f d := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [hf,eventually_five_le] with q hh hq
  intro z hz
  have hq' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  exact (hh z hz).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hq' h) hC.le)

private theorem circleBound_finset {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ → ℂ) (e : ℝ)
    (hf : ∀ i, CircleBound (f i) e) : CircleBound (fun q z => ∑ i ∈ s, f i q z) e := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, by norm_num, Eventually.of_forall fun q z _ => ?_⟩
    simp only [Finset.sum_empty, norm_zero, one_mul]
    exact Real.rpow_nonneg (by positivity) _
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using circleBound_add (hf a) ih

/-- Sum block bounds with their actual external gcd weights. -/
theorem circleBlockWeightedSum {N : ℕ → ℕ} {weight : ℕ → ℕ → ℝ}
    {F : ℕ → ℂ → ℕ → ℂ} {e ε : ℝ}
    (hN : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop,
      (∑ b ∈ Finset.range (N q), weight q b) ≤ C*(q : ℝ)^ε)
    (hF : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ = 1/ell q →
      ∀ b ∈ Finset.range (N q), ‖F q z b‖ ≤ C*weight q b*(q : ℝ)^e) :
    CircleBound (fun q z => ∑ b ∈ Finset.range (N q), F q z b) (e+ε) := by
  obtain ⟨C,hC,hN⟩ := hN
  obtain ⟨K,hK,hF⟩ := hF
  refine ⟨C*K, by positivity, ?_⟩
  filter_upwards [hN,hF,eventually_five_le] with q hq hf hqp
  intro z hz
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  calc
    _ ≤ ∑ b ∈ Finset.range (N q), ‖F q z b‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ Finset.range (N q), K*weight q b*(q : ℝ)^e :=
      Finset.sum_le_sum (hf z hz)
    _ = (∑ b ∈ Finset.range (N q), weight q b) * (K*(q : ℝ)^e) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (C*(q : ℝ)^ε) * (K*(q : ℝ)^e) :=
      mul_le_mul_of_nonneg_right hq (by positivity)
    _ = _ := by rw [Real.rpow_add hq0]; ring

theorem widenHeightKernelGrowth {p : Fin 2} {M₁ M₂ : Mollifier} {lower growth : ℕ}
    (h : lower ≤ growth) (hg : RealHeightGrowth p M₁ M₂ lower) :
    RealHeightGrowth p M₁ M₂ growth := by
  obtain ⟨C, hC, hg⟩ := hg
  refine ⟨C, hC, ?_⟩
  filter_upwards [hg, eventually_five_le] with q hg hq
  intro z hz t
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  exact (hg z hz t).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq₁ h) hC.le)
    (pow_le_pow_right₀ (by linarith [abs_nonneg t]) h) (by positivity) (by positivity))

private theorem localTailBound {k ρ lam χ ε δ η ξ : ℝ} {growth a D₀ D : ℕ}
    {p : Fin 2} {M₁ M₂ : Mollifier} {W : ℕ → ℂ → ℂ}
    {τ T radius Bwin : ℕ → ℝ} {B : HardBlocks} {E : LocalErrors}
    (hw : EntireWindowFamily W τ Bwin D) (hD : D₀ ≤ D)
    (hdecay : HeightDecay ξ growth D₀) (hreal : RealHeightGrowth p M₁ M₂ growth)
    {A : HeightAnalyticProviders} (h : LocalHeightSpec k ρ lam χ ε δ η ξ growth a p M₁ M₂ W τ T radius A B E) :
    CircleBound (tailIntegral p M₁ M₂ W τ T) (-1) := by
  obtain ⟨C, hC, hg⟩ := hreal
  obtain ⟨Cw, hCw, hW⟩ := windowScaledDecay hw
  let g := fun t : ℝ => (1 + |t|)^(-2 : ℝ)
  have hi : Integrable g := by
    simpa [g, Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp))
  have hnonneg (t : ℝ) : 0 ≤ g t := by unfold g; positivity
  have hgi : 0 ≤ ∫ t, g t := integral_nonneg hnonneg
  refine ⟨C*Cw*(1+∫ t, g t), by positivity, ?_⟩
  filter_upwards [hg, hW, h.heightCutoff, eventually_five_le, eventually_ell_one]
    with q hg hW hT hq hℓ
  intro z hz
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hz₀ : z ≠ 0 := by
    intro hz₀
    rw [hz₀, norm_zero] at hz
    exact (one_div_pos.mpr (by linarith : 0 < ell q)).ne' hz.symm
  let outside := (Set.Ioc (-(T q)) (T q))ᶜ
  let f := fun t : ℝ => entireWeight W τ q t *
    (shiftMomentKernel p M₁ M₂ q z t - shiftMainKernel p M₁ M₂ q z t)
  let A := C*Cw*(q : ℝ)^(-1 : ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  have hpoint : ∀ t ∈ outside, ‖f t‖ ≤ A * g t := by
    intro t ht
    have hXt : T q ≤ |t| := by
      have hn : ¬ (-(T q) < t ∧ t ≤ T q) := ht
      by_contra! he
      exact hn ⟨by linarith [(abs_lt.mp he).1], (abs_lt.mp he).2.le⟩
    have hh := heightDecayAt hdecay hD hq₁ (show (q : ℝ)^ξ ≤ 1 + |t| by rw [← hT]; linarith only [hXt])
    have hweight := hW (t : ℂ) (by simp)
    rw [windowReal_eq, Complex.ofReal_re] at hweight
    unfold f
    rw [norm_mul]
    calc
      _ ≤ (Cw * (q : ℝ) / (1 + |t|)^D) *
          (C * (q : ℝ)^growth * (1 + |t|)^growth) :=
        mul_le_mul hweight (by simpa [shiftMomentKernel, shiftMainKernel, hz₀] using hg z hz t)
          (norm_nonneg _) (by positivity)
      _ = (C*Cw) * ((q : ℝ)^(growth : ℝ) * (1 + |t|)^growth * ((q : ℝ) / (1 + |t|)^D)) := by
        rw [Real.rpow_natCast]
        ring
      _ ≤ (C*Cw) * ((q : ℝ)^(-1 : ℝ) / (1 + |t|)^2) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = A * g t := by
        unfold A g
        rw [show (1 + |t|)^(-2 : ℝ) = ((1 + |t|)^ (2 : ℕ))⁻¹ by
          rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]]
        ring
  have hae := (ae_restrict_iff' (μ := volume) measurableSet_Ioc.compl).mpr
    (Eventually.of_forall hpoint)
  have hbd : ‖∫ t in outside, f t‖ ≤ ∫ t in outside, A * g t :=
    norm_integral_le_of_norm_le (hi.const_mul A).integrableOn hae
  have hsubset : (∫ t in outside, A * g t) ≤ ∫ t, A * g t :=
    setIntegral_le_integral (hi.const_mul A) (Eventually.of_forall fun t => mul_nonneg hA (hnonneg t))
  apply hbd.trans (hsubset.trans ?_)
  rw [integral_const_mul]
  unfold A
  have hr : 0 ≤ C*Cw*(q : ℝ)^(-1 : ℝ) := by positivity
  calc
    _ ≤ C*Cw*(q : ℝ)^(-1 : ℝ) * (1 + ∫ t, g t) := mul_le_mul_of_nonneg_left (by linarith) hr
    _ = _ := by ring

private theorem localVerticalBound {k ρ lam χ ε δ η ξ : ℝ} {growth a D₀ D : ℕ}
    {p : Fin 2} {M₁ M₂ : Mollifier} {W : ℕ → ℂ → ℂ}
    {τ T radius Bwin : ℕ → ℝ} {B : HardBlocks} {E : LocalErrors}
    (hη : 0 < η) (hη' : η < 1/8) (hw : EntireWindowFamily W τ Bwin D)
    (hD : D₀ ≤ D) (hdecay : HeightDecay ξ growth D₀)
    (ha : a ≤ growth) (hstrip : StripMellinGrowth a η)
    {A : HeightAnalyticProviders} (h : LocalHeightSpec k ρ lam χ ε δ η ξ growth a p M₁ M₂ W τ T radius A B E) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop,
      ∀ z : ℂ, ‖z‖ = 1/ell q → ∀ b ∈ Finset.range (B.count q),
        ‖verticalIntegral W τ T B η q z b‖ ≤ C*((B.geometry q b).gcd : ℝ)⁻¹*(q : ℝ)^(-1 : ℝ) := by
  obtain ⟨c, hc, htrans⟩ := h.blockMellinTransfer
  obtain ⟨d, hd, hkernel⟩ := hstrip
  let C := c * d
  have hC : 0 < C := mul_pos hc hd
  have hg : ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ = 1/ell q →
      ∀ b ∈ Finset.range (B.count q), ∀ t : ℂ, |t.im| ≤ H η →
      ‖B.residual q z b t‖ ≤ C * ((B.geometry q b).gcd : ℝ)⁻¹ * (q : ℝ)^growth * (1 + |t.re|)^growth := by
    filter_upwards [htrans, hkernel] with q ht hk
    intro z hz b hb t hti
    have hh := ht z hz b hb t hti (d * (q : ℝ)^a * (1 + |t.re|)^a)
        (by positivity) (hk p z t hz hti)
    have he : growth - a + a = growth := Nat.sub_add_cancel ha
    exact hh.trans_eq (by
      dsimp [C]
      have Eq (x : ℝ) : x^growth = x^(growth-a) * x^a := by rw [← pow_add, he]
      rw [Eq (q : ℝ), Eq (1 + |t.re|)]
      ring)
  obtain ⟨Cw, hCw, hW⟩ := windowScaledDecay hw
  refine ⟨C*Cw, by positivity, ?_⟩
  filter_upwards [hg, hW, h.heightCutoff, h.poisson, eventually_five_le] with q hg hW hT hp hq
  intro z hz b hb
  let wd := ((B.geometry q b).gcd : ℝ)⁻¹
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hT₀ : 0 ≤ T q := by rw [hT]; positivity
  let Y := H η * B.orientation q b * ratioSign (B.ratio q b)
  have hsgn : |B.orientation q b| = 1 := by
    rcases (hp z hz b hb).orientation with he | he <;> simp [he]
  have hars : |ratioSign (B.ratio q b)| ≤ 1 := by
    unfold ratioSign
    split_ifs <;> norm_num
  have hH : 0 ≤ H η := by unfold H; linarith
  have hY : |Y| ≤ H η := by
    dsimp only [Y]
    rw [abs_mul, abs_mul, abs_of_nonneg hH, hsgn, mul_one]
    exact mul_le_of_le_one_right hH hars
  have habs : |Y| ≤ 1/2 := hY.trans (by unfold H; linarith)
  have hyAbs (y : ℝ) (hy : y ∈ Set.uIoc 0 Y) : |y| ≤ |Y| := by
    have hz' := Set.uIoc_subset_uIcc hy
    exact abs_le.mpr ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans hz'.1,
      hz'.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩
  have hpoint (t : ℂ) (hi : |t.im| ≤ H η) (ht : |t.re| = T q) :
      ‖BlockWeight W τ B q z b t‖ ≤ (C*Cw)*wd*(q : ℝ)^(-1 : ℝ) := by
    have hh := heightDecayAt hdecay hD hq₁ (show (q : ℝ)^ξ ≤ 1 + |t.re| by rw [ht, ← hT]; linarith)
    unfold BlockWeight
    rw [norm_mul]
    calc
      _ ≤ (Cw * (q : ℝ) / (1 + |t.re|)^D) *
          (C * wd * (q : ℝ)^growth * (1 + |t.re|)^growth) :=
        mul_le_mul (hW t (hi.trans (by unfold H; linarith))) (hg z hz b hb t hi)
          (norm_nonneg _) (by positivity)
      _ = (C*Cw)*wd * ((q : ℝ)^(growth : ℝ) * (1 + |t.re|)^growth * ((q : ℝ) / (1 + |t.re|)^D)) := by
        rw [Real.rpow_natCast]
        ring
      _ ≤ (C*Cw)*wd * ((q : ℝ)^(-1 : ℝ) / (1 + |t.re|)^2) :=
        mul_le_mul_of_nonneg_left hh (by dsimp [wd]; positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_self (by positivity) (one_le_pow₀ (by linarith [abs_nonneg t.re]))) (by dsimp [wd]; positivity)
  have ha := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun y : ℝ => BlockWeight W τ B q z b ((-(T q) : ℝ)+(y : ℂ)*Complex.I))
    (fun (y : ℝ) (hy : y ∈ Set.uIoc 0 Y) =>
      hpoint _ (by simpa using (hyAbs y hy).trans hY) (by simp [abs_of_nonneg hT₀]))
  have hb' := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun y : ℝ => BlockWeight W τ B q z b ((T q : ℝ)+(y : ℂ)*Complex.I))
    (fun (y : ℝ) (hy : y ∈ Set.uIoc 0 Y) =>
      hpoint _ (by simpa using (hyAbs y hy).trans hY) (by simp [abs_of_nonneg hT₀]))
  unfold verticalIntegral
  change ‖Complex.I * _ - Complex.I * _‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_I, one_mul]
  rw [sub_zero] at ha hb'
  have ht := mul_le_mul_of_nonneg_left habs (show 0 ≤ (C*Cw)*wd*(q : ℝ)^(-1 : ℝ) by dsimp [wd]; positivity)
  exact (add_le_add ha hb').trans (by linarith only [ht])

/-- A locally uniform integrable bound on the actual complex derivative
allows differentiation under the height integral. Its derivative is measurable
as a limit of measurable difference quotients. -/
theorem differentiableOn_integral_of_pointwise_deriv_majorant
    {F : ℂ → ℝ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hInt : ∀ z ∈ s, Integrable (F z))
    (hPoint : ∀ z ∈ s, ∀ t : ℝ, DifferentiableAt ℂ (fun w => F w t) z)
    (hMajor : ∀ z ∈ s, ∃ g : ℝ → ℝ, Integrable g ∧ ∃ R : ℝ, 0 < R ∧
      Metric.ball z R ⊆ s ∧
      ∀ᵐ t ∂(volume : Measure ℝ), ∀ w ∈ Metric.ball z R,
        ‖deriv (fun v => F v t) w‖ ≤ g t) :
    DifferentiableOn ℂ (fun z => ∫ t, F z t) s := by
  classical
  intro z hz
  obtain ⟨g, hg, R, hR, hsub, hB⟩ := hMajor z hz
  let F₀ (w : ℂ) (t : ℝ) := if w ∈ s then F w t else 0
  have hMeas (w : ℂ) : AEStronglyMeasurable (F₀ w) volume := by
    by_cases hw : w ∈ s
    · simpa [F₀, hw] using (hInt w hw).aestronglyMeasurable
    · simp [F₀, hw]
      exact aestronglyMeasurable_const
  have hDerivMeas : AEStronglyMeasurable (fun t => deriv (fun w => F w t) z) volume := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z)
      (f := fun w t => slope (fun u => F₀ u t) z w) ?_ ?_
    · intro w
      refine (((hMeas w).sub (hMeas z)).const_smul ((w - z)⁻¹)).congr ?_
      exact Eventually.of_forall fun t => (slope_def_module (fun u => F₀ u t) z w).symm
    · apply Eventually.of_forall
      intro t
      have hS : ∀ᶠ w in 𝓝 z, w ∈ s := hs.mem_nhds hz
      have hEq : (fun w => F₀ w t) =ᶠ[𝓝 z] (fun w => F w t) := by
        filter_upwards [hS] with w hw
        simp [F₀, hw]
      exact ((hPoint z hz t).hasDerivAt.congr_of_eventuallyEq hEq).tendsto_slope
  have hNeighborhood : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball z R := Metric.ball_mem_nhds z hR
  have hIntMeas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) volume :=
    hNeighborhood.mono fun w hw => (hInt w (hsub hw)).aestronglyMeasurable
  have hDeriv : ∀ᵐ t ∂(volume : Measure ℝ), ∀ w ∈ Metric.ball z R,
      HasDerivAt (fun v => F v t) (deriv (fun v => F v t) w) w :=
    Eventually.of_forall fun t w hw => (hPoint w (hsub hw) t).hasDerivAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hNeighborhood hIntMeas (hInt z hz)
    hDerivMeas hB hg hDeriv).2.differentiableAt.differentiableWithinAt

/-- Pointwise holomorphy and a derivative majorant on each smaller
neighborhood give holomorphy of the height integral away from zero. -/
theorem puncturedHeightHolomorphic {k ρ lam χ ε δ η ξ : ℝ} {growth a : ℕ}
    {p : Fin 2} {M₁ M₂ : Mollifier} {W : ℕ → ℂ → ℂ}
    {τ T radius : ℕ → ℝ} {B : HardBlocks} {E : LocalErrors}
    {A : HeightAnalyticProviders} (h : LocalHeightSpec k ρ lam χ ε δ η ξ growth a p M₁ M₂ W τ T radius A B E) :
    ∀ᶠ q in OddPrimeAtTop, DifferentiableOn ℂ (shiftedHeightError p M₁ M₂ W τ q)
      (Metric.ball 0 (radius q) \ {0}) := by
  filter_upwards [h.integrable, h.pointwiseHolomorphy, h.localDerivativeMajorant]
    with q hInt hPoint hMajor
  have hopen : IsOpen (Metric.ball (0 : ℂ) (radius q) \ {0}) :=
    Metric.isOpen_ball.sdiff isClosed_singleton
  change DifferentiableOn ℂ (fun z => ∫ t, heightErrorIntegrand p M₁ M₂ W τ q z t)
    (Metric.ball 0 (radius q) \ {0})
  refine differentiableOn_integral_of_pointwise_deriv_majorant hopen ?_ hPoint hMajor
  intro z hz
  have hrad : ‖z‖ < radius q := by
    simpa only [Metric.mem_ball, dist_zero_right] using hz.1
  exact integrable_weighted_sub (hInt z hrad).1 (hInt z hrad).2

/-- Integrate the punctured limits under a disk majorant, then remove the
singularity at the continued value. -/
theorem heightHolomorphic {k ρ lam χ ε δ η ξ : ℝ} {growth a : ℕ}
    {p : Fin 2} {M₁ M₂ : Mollifier} {W : ℕ → ℂ → ℂ}
    {τ T radius : ℕ → ℝ} {B : HardBlocks} {E : LocalErrors}
    {A : HeightAnalyticProviders} (h : LocalHeightSpec k ρ lam χ ε δ η ξ growth a p M₁ M₂ W τ T radius A B E) :
    ∀ᶠ q in OddPrimeAtTop, DifferentiableOn ℂ (shiftedHeightError p M₁ M₂ W τ q)
      (Metric.ball 0 (radius q)) := by
  filter_upwards [h.positiveRange, puncturedHeightHolomorphic h, h.momentContinuation,
    h.recombine.continuation, h.diskMajorant, h.integrable, eventually_ell_one]
    with q hpos hdiff hm hk hmajor hint hℓ
  obtain ⟨g, hgi, hgb⟩ := hmajor
  have hrad : 0 < radius q := (one_div_pos.mpr (by linarith)).trans hpos.2
  let f := shiftedHeightError p M₁ M₂ W τ q
  let F := fun z t => entireWeight W τ q t *
    (shiftMomentKernel p M₁ M₂ q z t - shiftMainKernel p M₁ M₂ q z t)
  have hmem : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), ‖z‖ < radius q := by
    have hh : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), z ∈ Metric.ball (0 : ℂ) (radius q) :=
      Metric.ball_mem_nhds _ hrad
    exact (hh.filter_mono nhdsWithin_le_nhds).mono fun z hz => by
      simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hnz : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
  have hlim : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 (f 0)) := by
    apply tendsto_integral_filter_of_dominated_convergence g
    · filter_upwards [hmem] with z hz
      exact (integrable_weighted_sub (hint z hz).1 (hint z hz).2).aestronglyMeasurable
    · filter_upwards [hmem] with z hz
      exact Eventually.of_forall (hgb z hz)
    · exact hgi
    · apply Eventually.of_forall
      intro t
      have hl := ((hm t).sub (hk t)).const_mul (entireWeight W τ q t)
      have he : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ),
          entireWeight W τ q t * (shiftedMoment p M₁ M₂ q (z+(t : ℂ)*Complex.I)
            (z-(t : ℂ)*Complex.I) -
            unmergedMainTerm p M₁ M₂ q (z+(t : ℂ)*Complex.I)
              (z-(t : ℂ)*Complex.I)) = F z t := by
        filter_upwards [hnz] with z hz
        simp [F, shiftMomentKernel, shiftMainKernel, hz]
      have hF0 : F 0 t = entireWeight W τ q t *
          (moment p M₁ M₂ q t - combinedMainTerm p M₁ M₂ q t) := by
        unfold F shiftMomentKernel shiftMainKernel
        rw [ite_eq_left (show (0 : ℂ) = 0 by rfl),
          ite_eq_left (show (0 : ℂ) = 0 by rfl)]
      change Tendsto (fun z => F z t) (𝓝[≠] (0 : ℂ)) (𝓝 (F 0 t))
      rw [hF0]
      exact hl.congr' he
  have hbd : BddAbove (norm ∘ f '' (Metric.ball 0 (radius q) \ {0})) := by
    refine ⟨∫ t, g t, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hr : ‖z‖ < radius q := by simpa only [Metric.mem_ball, dist_zero_right] using hz.1
    exact norm_integral_le_of_norm_le hgi (Eventually.of_forall (hgb z hr))
  have he := Complex.differentiableOn_update_limUnder_of_bddAbove
    (Metric.ball_mem_nhds (0 : ℂ) hrad) hdiff hbd
  change DifferentiableOn ℂ (Function.update f 0 (limUnder (𝓝[≠] (0 : ℂ)) f))
    (Metric.ball 0 (radius q)) at he
  rwa [hlim.limUnder_eq, Function.update_eq_self] at he

/-- A uniform boundary bound propagates to the real-height value by the maximum modulus
    principle. The continuation is on a strictly larger open disk. -/
theorem circleToZero {f : ℕ → ℂ → ℂ} {radius : ℕ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hr : ∀ᶠ q in OddPrimeAtTop, 1/ell q < radius q)
    (hh : ∀ᶠ q in OddPrimeAtTop, DifferentiableOn ℂ (f q) (Metric.ball 0 (radius q)))
    (hb : CircleBound f (-Δ)) : PowerSaving (fun q => f q 0) := by
  obtain ⟨C,hC,hb⟩ := hb
  refine ⟨Δ,hΔ,C,hC,?_⟩
  filter_upwards [hr,hh,hb,eventually_ell_one] with q hr hh hb hq
  have hpositive : 0 < 1/ell q := one_div_pos.mpr (zero_lt_one.trans_le hq)
  have hsub : Metric.closedBall (0 : ℂ) (1/ell q) ⊆ Metric.ball 0 (radius q) := by
    intro z hz
    exact (Metric.mem_closedBall.mp hz).trans_lt hr
  apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    (hh.diffContOnCl_ball hsub) _ (subset_closure (Metric.mem_ball_self hpositive))
  intro z hz
  have hzs := Metric.frontier_ball_subset_sphere hz
  exact hb z (by simpa only [Metric.mem_sphere, dist_zero_right] using hzs)

/-- Choose the required order after the window-independent cutoff and growth
exponents, then prove the error bound uniformly for every admissible window. -/
theorem entireHeightMoment {k : ℝ} (hk : 0 < k) (hlim : k < 6/11) {p : Fin 2}
    {M₁ M₂ : Mollifier} (hAFE : ProductAFESpec) (hInput : HeightInputSpec k p M₁ M₂) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧
      ∀ (W : ℕ → ℂ → ℂ) (τ Bwin : ℕ → ℝ) (D : ℕ),
        D₀ ≤ D → EntireWindowFamily W τ Bwin D →
        PowerSaving (heightError p M₁ M₂ (fun q u => W q u) τ) := by
  obtain ⟨ρ,lam,χ,ε,δ,Δ,hρ,hlam,hχ,hε,hδ,hΔ,hρlam,hRows,hErr,hVert,
      hsmall,hfreq,hsep,hsmallδ⟩ := assemblySlacks hk hlim
  obtain ⟨lowerGrowth,hreal⟩ :=
    hAFE.realKernelGrowth k p M₁ M₂ hk hlim hInput.admissible.1 hInput.admissible.2
  obtain ⟨a, hstrip⟩ := hAFE.stripKernelGrowth
  obtain ⟨ξ,hξ,growth,hLower,hStripGrowth,hreduce⟩ :=
    hInput.reduce hAFE ρ lam χ ε δ hρ hlam hχ hε hδ hρlam lowerGrowth a
  obtain ⟨D₀,hD₀,hDecay⟩ := exists_heightDecay (growth := growth) hξ
  refine ⟨D₀,hD₀,?_⟩
  intro W τ Bwin D hD hw
  obtain ⟨η,hη,hη',A,hA,T,radius,B,E,h⟩ := hreduce W τ Bwin D (hD₀.trans hD) hw
  have hshift : CircleBound (fun q z =>
      ∑ b ∈ Finset.range (B.count q), displacedIntegral W τ T B η q z b) (-Δ) := by
    have hb := hardBlockProviderBound hA h hk hlim hρ hε hsmallδ hχ.le hsmall hfreq hsep hRows
    have hs := circleBlockWeightedSum h.countBound hb
    convert hs using 2
    ring
  have hv := circleBound_mono hVert
    (circleBlockWeightedSum h.countBound (localVerticalBound hη hη' hw hD hDecay hStripGrowth (hstrip η hη hη') h))
  obtain ⟨X,hX⟩ := h.recombine.sources
  have hT := h.positiveRange.mono fun _ hh => hh.1
  have he := circleBound_finset Finset.univ _ (-Δ)
    (fun i => circleBound_mono (hErr i)
      (localErrorSourceBound hA hδ hη hw (hDecay.order.trans hD) hT hX i))
  have ht := circleBound_mono (show -1 ≤ -Δ by linarith)
    (localTailBound hw hD hDecay (widenHeightKernelGrowth hLower hreal) h)
  have asum := circleBound_add (circleBound_add (circleBound_add hshift hv) he) ht
  obtain ⟨C,hC,hasum⟩ := asum
  have hb : CircleBound (shiftedHeightError p M₁ M₂ W τ) (-Δ) := by
    refine ⟨C,hC,?_⟩
    filter_upwards [hasum,localHeightIdentity hη hw h] with q hb heq
    intro z hz
    rw [heq z hz]
    exact hb z hz
  have h0 := circleToZero hΔ (h.positiveRange.mono fun _ hh => hh.2) (heightHolomorphic h) hb
  exact powerSaving_congr (Eventually.of_forall fun q =>
    (shiftedHeightError_at_zero p M₁ M₂ W τ q).symm) h0

structure CompactTransferAnalyticSpec (p : Fin 2) (M₁ M₂ : Mollifier) : Prop where
  kernel₁ : ∀ K b, 2 ≤ K → 0 ≤ b → b < 1 →
    MainTermKernelSpec p M₁ M₁ K (compactWidth b)
  kernel₂ : ∀ K b, 2 ≤ K → 0 ≤ b → b < 1 →
    MainTermKernelSpec p M₂ M₂ K (compactWidth b)
  kernel₁₂ : ∀ K b, 2 ≤ K → 0 ≤ b → b < 1 →
    MainTermKernelSpec p M₁ M₂ K (compactWidth b)
  envelope₁ : ∀ K b, 2 ≤ K → 0 ≤ b → b < 1 →
    EnvelopeIntegrable p M₁ M₁ K (compactWidth b)
  envelope₂ : ∀ K b, 2 ≤ K → 0 ≤ b → b < 1 →
    EnvelopeIntegrable p M₂ M₂ K (compactWidth b)
  envelope₁₂ : ∀ K b, 2 ≤ K → 0 ≤ b → b < 1 →
    EnvelopeIntegrable p M₁ M₂ K (compactWidth b)
  integrableCompact : ∀ (w : ℝ → ℝ) (b : ℝ), CompactWindow w → 0 ≤ b → b < 1 →
    ∀ᶠ q in OddPrimeAtTop,
      Integrable (fun t => scaledWeight (fun u => (w u : ℂ)) (compactWidth b q) t *
        moment p M₁ M₂ q t) ∧
      Integrable (fun t => scaledWeight (fun u => (w u : ℂ)) (compactWidth b q) t *
        combinedMainTerm p M₁ M₂ q t)
  integrableLowPass : ∀ (ϑ w : ℝ → ℝ) (WL : ℝ → ℂ → ℂ) (b : ℝ),
    LowPassCutoff ϑ → CompactWindow w → 0 ≤ b → b < 1 →
    (∀ L, 1 ≤ L → IsLowPass ϑ w L (WL L)) →
    ∀ᶠ q in OddPrimeAtTop,
      Integrable (fun t => scaledWeight (fun u => WL (lowPassLength b q) u) (compactWidth b q) t *
        moment p M₁ M₂ q t) ∧
      Integrable (fun t => scaledWeight (fun u => WL (lowPassLength b q) u) (compactWidth b q) t *
        combinedMainTerm p M₁ M₂ q t)

private theorem logPowerAfterTransfer {b A : ℝ} {J : ℕ} (hJ : A+4 ≤ J*((1-b)/2)) :
    ∀ᶠ q in OddPrimeAtTop, (ell q)^4 / (lowPassLength b q)^J ≤ (ell q)^(-A) := by
  filter_upwards [eventually_ell_one] with q hq
  have hp : 0 < ell q := zero_lt_one.trans_le hq
  simp only [lowPassLength, logScale, max_eq_right hq]
  rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast (ell q) 4, ← Real.rpow_sub hp]
  exact Real.rpow_le_rpow_of_exponent_le hq (by nlinarith only [hJ])

theorem compactHeightMoment {k b : ℝ} (hk : 0 < k) (hlim : k < 6/11)
    (hb : b = 0 ∨ (1/2 < b ∧ b < 1)) {p : Fin 2} {M₁ M₂ : Mollifier}
    {ϑ w : ℝ → ℝ} (hw : CompactWindow w) (hAFE : ProductAFESpec)
    (hWindowFamily : ∀ D : ℕ, WindowTransferSpec ϑ D)
    (hInt : CompactTransferAnalyticSpec p M₁ M₂)
    (h₁ : HeightInputSpec k p M₁ M₁) (h₂ : HeightInputSpec k p M₂ M₂)
    (h₁₂ : HeightInputSpec k p M₁ M₂) :
    LogSaving (heightError p M₁ M₂ (fun _ u => (w u : ℂ)) (compactWidth b)) := by
  have hb₀ : 0 ≤ b := by
    rcases hb with h | h
    · simp [h]
    · linarith [h.1]
  have hb₁ : b < 1 := by
    rcases hb with h | h
    · norm_num [h]
    · exact h.2
  obtain ⟨D₁,_,eh₁⟩ := entireHeightMoment hk hlim hAFE h₁
  obtain ⟨D₂,_,eh₂⟩ := entireHeightMoment hk hlim hAFE h₂
  obtain ⟨D₁₂,_,eh₁₂⟩ := entireHeightMoment hk hlim hAFE h₁₂
  let D := max D₁ (max D₂ D₁₂)
  have hd₁ : D₁ ≤ D := le_max_left _ _
  have hd₂ : D₂ ≤ D := (le_max_left D₂ D₁₂).trans (le_max_right _ _)
  have hd₁₂ : D₁₂ ≤ D := (le_max_right D₂ D₁₂).trans (le_max_right _ _)
  have hWindows := hWindowFamily D
  let K := D+2
  have hK2 : 2 ≤ K := by omega
  have hK : 0 < K := by omega
  have hD : D ≤ 2*K := by omega
  let τ := compactWidth b
  let L := lowPassLength b
  have hE := positiveEnvelopeFamily hWindows hK hb₀ hb₁
  have ep₁ := eh₁ (fun _ => envelope K) (compactWidth b)
    (fun _ => 2*(K : ℝ)) (2*K) (hd₁.trans hD) hE
  have ep₂ := eh₂ (fun _ => envelope K) (compactWidth b)
    (fun _ => 2*(K : ℝ)) (2*K) (hd₂.trans hD) hE
  have env := envelopeMomentBound hWindows hK2 (compactWidth_pos b)
    (compactWidth_le_one hb₀)
    (hInt.kernel₁ K b hK2 hb₀ hb₁) (hInt.kernel₂ K b hK2 hb₀ hb₁)
    (hInt.envelope₁ K b hK2 hb₀ hb₁) (hInt.envelope₂ K b hK2 hb₀ hb₁) (hInt.envelope₁₂ K b hK2 hb₀ hb₁) ep₁ ep₂
  obtain ⟨WL,hWL,hstrip,happrox⟩ := hWindows.lowPass w hw K hK
  have hFamily := lowPassFamily hb₀ hb₁ (fun l hl => (hWL l hl).2) hstrip
  have hlow := powerSaving_logSaving
    (eh₁₂ (fun q => WL (lowPassLength b q)) (compactWidth b)
      (fun q => 2*lowPassLength b q) D hd₁₂ hFamily)
  intro A hA
  have hv : 0 < (1-b)/2 := by linarith
  obtain ⟨J,hJ⟩ := exists_nat_ge ((A+4)/((1-b)/2))
  have hJA : A+4 ≤ (J : ℝ)*((1-b)/2) := (div_le_iff₀ hv).mp hJ
  obtain ⟨Cj,hCj,happrox⟩ := happrox J
  obtain ⟨Ce,hCe,henv⟩ := env
  obtain ⟨Cm,hCm,hmain⟩ := (hInt.kernel₁₂ K b hK2 hb₀ hb₁).integratedAbsolute hWindows hK2
    (compactWidth_pos b) (compactWidth_le_one hb₀)
  obtain ⟨Cl,hCl,hlow⟩ := hlow A hA
  refine ⟨Cl + Cj*(Ce+Cm), by positivity, ?_⟩
  filter_upwards [henv,hmain,hlow, hInt.envelope₁₂ K b hK2 hb₀ hb₁,
    (hInt.kernel₁₂ K b hK2 hb₀ hb₁).integrableAbsolute,
    hInt.integrableCompact w b hw hb₀ hb₁,
    hInt.integrableLowPass ϑ w WL b hWindows.cutoff hw hb₀ hb₁ (fun l hl => (hWL l hl).1),
    logPowerAfterTransfer hJA] with q he hm hl hie him hic hil hp
  let err := fun t => moment p M₁ M₂ q t - combinedMainTerm p M₁ M₂ q t
  let g := fun t => scaledEnvelope K (τ q) t *
    (‖moment p M₁ M₂ q t‖ + ‖combinedMainTerm p M₁ M₂ q t‖)
  let c := Cj/(L q)^J
  have hc : 0 ≤ c := by
    exact div_nonneg hCj.le (pow_nonneg (zero_le_one.trans (lowPassLength_ge_one hb₁.le q)) _)
  have hi : Integrable (fun t => c*g t) := by
    simpa only [g,mul_add,Pi.add_apply] using (hie.add him).const_mul c
  have hpw : ∀ t : ℝ, ‖(scaledWeight (fun u => (w u : ℂ)) (τ q) t -
      scaledWeight (fun u => WL (L q) u) (τ q) t)*err t‖ ≤ c*g t := by
    intro t
    have h₁ := happrox (L q) (t/τ q) (lowPassLength_ge_one hb₁.le q)
    have hinv : 0 ≤ (τ q)⁻¹ := inv_nonneg.mpr (compactWidth_pos b q).le
    have h₂ := mul_le_mul_of_nonneg_left h₁ hinv
    have herr : ‖err t‖ ≤ ‖moment p M₁ M₂ q t‖ + ‖combinedMainTerm p M₁ M₂ q t‖ :=
      norm_sub_le _ _
    rw [norm_mul]
    have hweight : ‖scaledWeight (fun u => (w u : ℂ)) (τ q) t -
        scaledWeight (fun u => WL (L q) u) (τ q) t‖ ≤ c*scaledEnvelope K (τ q) t := by
      simp only [scaledWeight, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hinv]
      exact h₂.trans_eq (by unfold c scaledEnvelope; ring)
    refine (mul_le_mul hweight herr (norm_nonneg _)
      (mul_nonneg hc (scaledEnvelope_nonneg hWindows hK (compactWidth_pos b q) t))).trans_eq ?_
    unfold g
    ring
  have hint := norm_integral_le_of_norm_le hi (Eventually.of_forall hpw)
  rw [show (fun t => (scaledWeight (fun u => (w u : ℂ)) (τ q) t -
      scaledWeight (fun u => WL (L q) u) (τ q) t)*err t) =
      (fun t => scaledWeight (fun u => (w u : ℂ)) (τ q) t*err t -
        scaledWeight (fun u => WL (L q) u) (τ q) t*err t) from funext fun _ => sub_mul ..,
    integral_sub (integrable_weighted_sub hic.1 hic.2)
      (integrable_weighted_sub hil.1 hil.2), integral_const_mul] at hint
  have hg : (∫ t, g t) = envelopeIntegral p M₁ M₂ K τ q +
      envelopeMainIntegral p M₁ M₂ K τ q := by
    unfold g envelopeIntegral envelopeMainIntegral
    simp_rw [mul_add]
    exact integral_add hie him
  rw [hg] at hint
  have hsum : envelopeIntegral p M₁ M₂ K τ q + envelopeMainIntegral p M₁ M₂ K τ q ≤
      (Ce+Cm)*(ell q)^4 := by
    exact (add_le_add ((le_abs_self _).trans he) ((le_abs_self _).trans hm)).trans_eq (by ring)
  have hd : c*((Ce+Cm)*(ell q)^4) ≤ Cj*(Ce+Cm)*(ell q)^(-A) := by
    have h := mul_le_mul_of_nonneg_left hp (show 0 ≤ Cj*(Ce+Cm) by positivity)
    exact (show c*((Ce+Cm)*(ell q)^4) = Cj*(Ce+Cm)*((ell q)^4/(L q)^J) by
      unfold c; ring).le.trans h
  change ‖heightError p M₁ M₂ (fun _ u => (w u : ℂ)) τ q‖ ≤ _
  have htri := norm_add_le
    (heightError p M₁ M₂ (fun _ u => (w u : ℂ)) τ q -
      heightError p M₁ M₂ (fun q u => WL (L q) u) τ q)
    (heightError p M₁ M₂ (fun q u => WL (L q) u) τ q)
  rw [sub_add_cancel] at htri
  exact htri.trans ((add_le_add (hint.trans ((mul_le_mul_of_nonneg_left hsum hc).trans hd)) hl).trans_eq
    (by ring))


end
end Analysis
end FareyGoldbach.TwistedMomentSixElevenths
