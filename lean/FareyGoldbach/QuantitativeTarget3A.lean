import FareyGoldbach.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Algebraic and numerical certificate for the direct reflected correlation

The conditional assembly theorem takes the analytic residual and slice bounds as hypotheses.
Its estimates are uniform in the integer index once those hypotheses are uniform.
-/

open scoped BigOperators

namespace QuantitativeTarget3A

/-- The direct equation on one slice, after factoring both sides. -/
theorem direct_equation {U V Q m n a q₀ : ℤ} (hU : U = m * n) (hV : V = a * q₀) :
    U + V = Q ↔ m * n + a * q₀ = Q := by
  rw [hU, hV]

/-- Eliminate a common cofactor from the two representations. -/
theorem determinant_of_direct {Q m n r s a b q₀ : ℤ}
    (h₁ : m * n + a * q₀ = Q) (h₂ : r * s + b * q₀ = Q) :
    b * (m * n) - a * (r * s) = Q * (b - a) := by
  linear_combination b * h₁ - a * h₂

/-- Coprime labels recover a common integer cofactor from the determinant. -/
theorem direct_cofactor_iff {Q m n r s a b : ℤ} (ha : a ≠ 0) (hab : a.gcd b = 1) :
    (∃ q₀ : ℤ, m * n + a * q₀ = Q ∧ r * s + b * q₀ = Q) ↔
      b * (m * n) - a * (r * s) = Q * (b - a) := by
  constructor
  · rintro ⟨q₀, h₁, h₂⟩
    exact determinant_of_direct h₁ h₂
  · intro h
    have hcross : b * (Q - m * n) = a * (Q - r * s) := by linear_combination -h
    have hdiv : a ∣ b * (Q - m * n) := ⟨Q - r * s, hcross⟩
    obtain ⟨q₀, hq₀⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one hdiv hab
    have hright : Q - r * s = b * q₀ := by
      apply mul_left_cancel₀ ha
      rw [← hcross, hq₀]
      ring
    exact ⟨q₀, by linear_combination -hq₀, by linear_combination -hright⟩

/-- On the physical range the recovered cofactor is positive and unique. -/
theorem direct_positive_cofactor_iff {Q m n r s a b : ℤ}
    (ha : 0 < a) (hpos : m * n < Q) (hab : a.gcd b = 1) :
    (∃! q₀ : ℤ, 0 < q₀ ∧ m * n + a * q₀ = Q ∧ r * s + b * q₀ = Q) ↔
      b * (m * n) - a * (r * s) = Q * (b - a) := by
  constructor
  · rintro ⟨q₀, ⟨_, h₁, h₂⟩, _⟩
    exact determinant_of_direct h₁ h₂
  · intro h
    obtain ⟨q₀, h₁, h₂⟩ := (direct_cofactor_iff ha.ne' hab).mpr h
    have hq₀ : 0 < q₀ := by
      by_contra! hnonpos
      have := mul_nonpos_of_nonneg_of_nonpos ha.le hnonpos
      linarith
    refine ⟨q₀, ⟨hq₀, h₁, h₂⟩, ?_⟩
    rintro q ⟨_, hq, _⟩
    apply mul_left_cancel₀ ha.ne'
    linear_combination hq - h₁

/-- The gcd slice preserves the direct equation, with no primality assumption on the index. -/
theorem exact_gcd_slice {a N g U V Q : ℕ} (hg : 0 < g)
    (ha : a = g * U) (hav : N - a = g * V) (hN : N = g * Q)
    (hle : a ≤ N) (hGcd : a.gcd N = g) :
    U + V = Q ∧ U.Coprime Q ∧ V.Coprime Q := by
  have hsum : U + V = Q := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.mul_add, ← ha, ← hav, ← hN]
    omega
  have hcop : U.Coprime Q := by
    rw [ha, hN, Nat.gcd_mul_left] at hGcd
    exact Nat.eq_of_mul_eq_mul_left hg (hGcd.trans (Nat.mul_one g).symm)
  have hcop' : V.Coprime Q := by
    rw [← hsum, Nat.coprime_add_self_right]
    rw [← hsum, Nat.coprime_self_add_right] at hcop
    exact hcop.symm
  exact ⟨hsum, hcop, hcop'⟩

section Field

variable {K : Type*} [Field K]

/-- Decomposition of the two endpoint typicality indicators. -/
theorem double_exception_identity (TU TV : K) :
    1 = TV + (1 - TV) * TU + (1 - TV) * (1 - TU) := by
  ring

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Excluding two distinct classes has at most the product of two one-class densities. -/
theorem two_class_density {p : K} (hp : 2 ≤ p) :
    1 - 2 / p ≤ (1 - 1 / p) ^ 2 := by
  have h : 0 < p := zero_lt_two.trans_le hp
  have hc : (1 - 1 / p) ^ 2 - (1 - 2 / p) = (1 / p) ^ 2 := by
    field_simp [h.ne']
    ring
  linarith [sq_nonneg (1 / p : K)]

/-- The two deleted residues really are distinct modulo a prime avoiding the index. -/
theorem reflected_residues_distinct {N p : ℕ} (h : ¬ p ∣ N) :
    (0 : ZMod p) ≠ (N : ZMod p) := by
  intro heq
  exact h ((ZMod.natCast_eq_zero_iff N p).mp heq.symm)

/-- The complement of the two distinct residues has exactly `p - 2` members. -/
theorem reflected_residues_count {N p : ℕ} [NeZero p] (h : ¬ p ∣ N) :
    (((Finset.univ : Finset (ZMod p)).erase 0).erase (N : ZMod p)).card = p - 2 := by
  have hN : (N : ZMod p) ∈ (Finset.univ : Finset (ZMod p)).erase 0 :=
    Finset.mem_erase.mpr ⟨(reflected_residues_distinct h).symm, Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem hN, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, ZMod.card]
  omega

/-- All rational parameter checks, in a form also usable for a real exterior epsilon. -/
theorem parameter_budget {ε : K} (hε : 0 < ε) :
    let e := min (ε / 4) (1 / 10)
    let α := e / 4
    let j := e / 4
    let β := 1 / 2 - e
    let ρ := 1 / 2 - e / 2
    let ζ := (1 + β) / 2
    0 < e ∧ e ≤ ε / 4 ∧ e ≤ 1 / 10 ∧
      0 < α ∧ 0 < j ∧ α < β ∧ 0 < β ∧ β < 1 / 2 ∧
      β + j < ρ ∧ ρ < 1 ∧ ρ + β + j < 1 ∧ β < ζ ∧ ζ < 1 ∧
      2 * (β - α) = 1 - 5 * e / 2 ∧ 1 - ε < 2 * (β - α) ∧
      0 < 2 * (β - α) ∧ 2 * (β - α) < 1 := by
  dsimp only
  have he : 0 < min (ε / 4) (1 / 10) := lt_min (by positivity) (by norm_num)
  have heε : min (ε / 4) (1 / 10) ≤ ε / 4 := min_le_left _ _
  have hecap : min (ε / 4) (1 / 10) ≤ 1 / 10 := min_le_right _ _
  exact ⟨he, heε, hecap, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by ring,
    by linarith, by linarith, by linarith⟩

end Field

/-- The local mass includes the whole top stratum, including the zero residue. -/
def localMoment (u r : ℝ) (ν : ℕ) : ℝ :=
  (1 - u) * (∑ j ∈ Finset.range ν, r ^ j) + r ^ ν

theorem local_moment_identity (u r : ℝ) (ν : ℕ) :
    localMoment u r ν = 1 + (r - u) * (∑ j ∈ Finset.range ν, r ^ j) := by
  induction ν with
  | zero => simp [localMoment]
  | succ ν ih =>
    rw [localMoment] at ih
    rw [localMoment, Finset.sum_range_succ, pow_succ]
    linear_combination ih

/-- A geometric upper bound uniform in the multiplicity of the prime. -/
theorem local_moment_le_tsum {u r : ℝ} (hu : u ≤ r) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (ν : ℕ) :
    localMoment u r ν ≤ 1 + (r - u) * (∑' j : ℕ, r ^ j) := by
  rw [local_moment_identity]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left
      ((summable_geometric_of_lt_one hr₀ hr₁).sum_le_tsum (Finset.range ν)
        (fun j _ => pow_nonneg hr₀ j)) (sub_nonneg.mpr hu)) 1

/-- Specialization to the local exponential moment with ratio `p ^ (θ - 1)`. -/
theorem gcd_prime_power_local_bound {p θ : ℝ} (hp : 1 < p) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (ν : ℕ) :
    localMoment p⁻¹ (p ^ (θ - 1)) ν ≤
      1 + (p ^ (θ - 1) - p⁻¹) / (1 - p ^ (θ - 1)) := by
  have hr₀ : 0 ≤ p ^ (θ - 1) := Real.rpow_nonneg (zero_lt_one.trans hp).le _
  have hr₁ : p ^ (θ - 1) < 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt hp (sub_neg.mpr hθ₁)
  have hr : p⁻¹ ≤ p ^ (θ - 1) := by
    rw [← Real.rpow_neg_one p]
    exact Real.rpow_le_rpow_of_exponent_le hp.le (by linarith)
  simpa only [tsum_geometric_of_lt_one hr₀ hr₁, div_eq_mul_inv] using
    local_moment_le_tsum hr hr₀ hr₁ ν

/-- The exact gcd cutoff has harmonic cost at most `1 + (log L)^2`. -/
theorem harmonic_gcd_cutoff {L : ℝ} :
    (harmonic ⌊Real.exp ((Real.log L) ^ 2)⌋₊ : ℝ) ≤ 1 + (Real.log L) ^ 2 := by
  have h : 1 ≤ Real.exp ((Real.log L) ^ 2) :=
    Real.one_le_exp_iff.mpr (sq_nonneg _)
  simpa only [Real.log_exp] using harmonic_floor_le_one_add_log _ h

/-- Summation over gcd slices with their natural reciprocal weights. -/
theorem conditional_slice_bound {L X B : ℝ} (hL : 0 < L) (hX : 0 ≤ X) (hB : 0 ≤ B)
    (s : ℕ → ℂ)
    (hs : ∀ i : ℕ, ‖s i‖ ≤ B * X * L ^ (-1 : ℝ) * ((i + 1 : ℕ) : ℝ)⁻¹) :
    ‖∑ i ∈ Finset.range ⌊Real.exp ((Real.log L) ^ 2)⌋₊, s i‖ ≤
      B * X * L ^ (-1 : ℝ) * (1 + (Real.log L) ^ 2) := by
  let n := ⌊Real.exp ((Real.log L) ^ 2)⌋₊
  have hsum : (∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ)⁻¹) = (harmonic n : ℝ) := by
    simp [harmonic, Rat.cast_sum, Rat.cast_inv]
  calc
    _ ≤ ∑ i ∈ Finset.range n, ‖s i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range n, B * X * L ^ (-1 : ℝ) * ((i + 1 : ℕ) : ℝ)⁻¹ :=
      Finset.sum_le_sum (fun i _ => hs i)
    _ = B * X * L ^ (-1 : ℝ) * (harmonic n : ℝ) := by rw [← Finset.mul_sum, hsum]
    _ ≤ _ := mul_le_mul_of_nonneg_left harmonic_gcd_cutoff (by positivity)

/-- Quantitative absorption of every fixed polynomial in `(log L)^2`. -/
theorem log_loss_absorption (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {L : ℝ}, 1 ≤ L →
      (1 + (Real.log L) ^ 2) ^ j ≤ K * L ^ δ := by
  let t := δ / (2 * ((j : ℝ) + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨(1 + t⁻¹ ^ 2) ^ j, by positivity, ?_⟩
  intro L hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hl : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlog := Real.log_le_rpow_div hL₀.le ht
  have hbase : 1 + (Real.log L) ^ 2 ≤ (1 + t⁻¹ ^ 2) * L ^ (2 * t) := by
    have hsq := pow_le_pow_left₀ hl hlog 2
    rw [div_pow, div_eq_mul_inv, ← inv_pow, ← Real.rpow_mul_natCast hL₀.le] at hsq
    norm_num at hsq
    rw [mul_comm t 2] at hsq
    have hpow : 1 ≤ L ^ (2 * t) :=
      Real.one_le_rpow hL (by positivity)
    calc
      _ ≤ 1 + L ^ (2 * t) * t⁻¹ ^ 2 := by
        simpa only [inv_pow] using add_le_add_right hsq 1
      _ ≤ L ^ (2 * t) + L ^ (2 * t) * t⁻¹ ^ 2 := add_le_add_left hpow _
      _ = _ := by ring
  have htd : (2 * t) * (j : ℝ) ≤ δ := by
    dsimp only [t]
    rw [show (2 : ℝ) * (δ / (2 * ((j : ℝ) + 1))) * (j : ℝ) =
      δ * (j : ℝ) / ((j : ℝ) + 1) by field_simp]
    apply (div_le_iff₀ (by positivity : 0 < (j : ℝ) + 1)).mpr
    nlinarith only [hδ]
  calc
    _ ≤ ((1 + t⁻¹ ^ 2) * L ^ (2 * t)) ^ j := pow_le_pow_left₀ (by positivity) hbase _
    _ = (1 + t⁻¹ ^ 2) ^ j * L ^ ((2 * t) * (j : ℝ)) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hL₀.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL htd) (by positivity)

/-- The correlation on the original integer interval with a complex-valued weight. -/
noncomputable def reflectedCorrelation (w : ℝ → ℂ) (N : ℕ) : ℂ :=
  ∑ a ∈ Finset.Ico 1 N,
    (ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius (N - a) : ℂ) *
      w ((a : ℝ) / N)

/-- Numerical closing step, conditional on the two displayed analytic estimates. -/
theorem conditional_assembly {ε : ℝ} (hε : 0 < ε) (_hε₁ : ε < 1)
    (w : ℝ → ℂ) (j : ℕ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (residue slice : ℕ → ℂ)
    (hdecomp : ∀ N : ℕ, 3 ≤ N →
      reflectedCorrelation w N = residue N + slice N)
    (hres : ∀ N : ℕ, 3 ≤ N →
      let L := Real.log N
      let e := min (ε / 4) (1 / 10)
      ‖residue N‖ ≤ A * (N : ℝ) * L ^ (-(1 - 5 * e / 2)) *
        (1 + (Real.log L) ^ 2) ^ j)
    (hslice : ∀ N : ℕ, 3 ≤ N →
      let L := Real.log N
      ‖slice N‖ ≤ B * (N : ℝ) * L ^ (-1 : ℝ) * (1 + (Real.log L) ^ 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N →
      ‖reflectedCorrelation w N‖ ≤ C * (N : ℝ) * (Real.log N) ^ (-1 + ε) := by
  let e := min (ε / 4) (1 / 10)
  let κ := 1 - 5 * e / 2
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have heε : e ≤ ε / 4 := min_le_left _ _
  have hκ : 1 - ε < κ := by dsimp [κ]; linarith
  let δ := κ - (1 - ε)
  have hδ : 0 < δ := sub_pos.mpr hκ
  have hδε : δ ≤ ε := by dsimp [δ, κ]; linarith
  obtain ⟨K₁, hK₁, hlog₁⟩ := log_loss_absorption j hδ
  obtain ⟨K₂, hK₂, hlog₂⟩ := log_loss_absorption 1 hδ
  refine ⟨A * K₁ + B * K₂ + 1, by positivity, ?_⟩
  intro N hN
  let L := Real.log N
  have hL : 1 ≤ L := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < (N : ℝ))).mpr
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast hN)
  have hL₀ := zero_lt_one.trans_le hL
  have hkexp : -κ + δ = -1 + ε := by dsimp [δ]; ring
  have hpow₂ := Real.rpow_le_rpow_of_exponent_le hL
    (show -1 + δ ≤ -1 + ε by linarith)
  have hresN : ‖residue N‖ ≤ A * K₁ * (N : ℝ) * L ^ (-1 + ε) := by
    calc
      _ ≤ A * (N : ℝ) * L ^ (-κ) * (1 + (Real.log L) ^ 2) ^ j := hres N hN
      _ ≤ A * (N : ℝ) * L ^ (-κ) * (K₁ * L ^ δ) :=
        mul_le_mul_of_nonneg_left (hlog₁ hL) (by positivity)
      _ = _ := by rw [← hkexp, Real.rpow_add hL₀]; ring
  have hsliceN : ‖slice N‖ ≤ B * K₂ * (N : ℝ) * L ^ (-1 + ε) := by
    calc
      _ ≤ B * (N : ℝ) * L ^ (-1 : ℝ) * (1 + (Real.log L) ^ 2) := hslice N hN
      _ ≤ B * (N : ℝ) * L ^ (-1 : ℝ) * (K₂ * L ^ δ) :=
        mul_le_mul_of_nonneg_left (by simpa only [pow_one] using hlog₂ hL) (by positivity)
      _ = B * K₂ * (N : ℝ) * L ^ (-1 + δ) := by rw [Real.rpow_add hL₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow₂ (by positivity)
  rw [hdecomp N hN]
  calc
    _ ≤ ‖residue N‖ + ‖slice N‖ := norm_add_le _ _
    _ ≤ A * K₁ * (N : ℝ) * L ^ (-1 + ε) + B * K₂ * (N : ℝ) * L ^ (-1 + ε) :=
      add_le_add hresN hsliceN
    _ = (A * K₁ + B * K₂) * (N : ℝ) * L ^ (-1 + ε) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))
      (Real.rpow_nonneg hL₀.le _)


end QuantitativeTarget3A
