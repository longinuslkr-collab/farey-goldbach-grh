module

public import Mathlib
public import FareyGoldbach.DirichletRatios
public import FareyGoldbach.N2QCoverageResidual

/-! # Paper 20 finite certificate and conditional analytic assembly

The exponent and finite arithmetic sections are unconditional. The moment
and nonvanishing theorems take the stated analytic estimates and
local-to-global reductions as propositions.
-/

@[expose] public section

set_option autoImplicit false
open scoped BigOperators ContDiff Topology
open Filter MeasureTheory Finset

namespace FareyGoldbach.TwistedMoment1528

noncomputable section

/-! ## Central exponents -/

def centralExponents (k ρ : ℝ) : Fin 6 → ℝ :=
  ![(29 * k - 15) / 12 + ρ / 4, (23 * k - 12) / 6 - ρ, 3 * k - 2,
    11 * k / 2 - 3, 4 * k - 5 / 2, 3 * k / 4 - 1 / 2]

def centralCutoffOffset (k : ℝ) : ℝ :=
  min (k / 12) ((15 - 29 * k) / 12)

theorem centralEndpoint (i : Fin 6) :
    centralExponents (15 / 29) 0 i = ![0, -1 / 58, -13 / 29, -9 / 58, -25 / 58, -13 / 116] i := by
  fin_cases i <;> norm_num [centralExponents]

theorem centralRowsNegative {k : ℝ} (hk : 0 < k) (hu : k < 15 / 29) :
    0 < centralCutoffOffset k ∧ centralCutoffOffset k < k / 3 ∧
      ∀ i, centralExponents k (centralCutoffOffset k) i < 0 := by
  have hρ : 0 < centralCutoffOffset k := lt_min (by linarith) (by linarith)
  have h₁ : centralCutoffOffset k ≤ k / 12 := min_le_left _ _
  have h₂ : centralCutoffOffset k ≤ (15 - 29 * k) / 12 := min_le_right _ _
  refine ⟨hρ, by linarith, ?_⟩
  intro i
  fin_cases i <;> simp [centralExponents] <;> linarith

theorem centralStrictSlack {k : ℝ} (hk : 0 < k) (hu : k < 15 / 29) :
    ∃ ρ Δ : ℝ, 0 < ρ ∧ 0 < Δ ∧ 2 * k / 3 + ρ < k ∧
      Δ ≤ 1 / 1000 ∧ ∀ i, centralExponents k ρ i + 14 * Δ ≤ -Δ := by
  obtain ⟨hρ, hcut, hrows⟩ := centralRowsNegative hk hu
  let S : Finset (Fin 6) := univ
  have hS : S.Nonempty := ⟨0, mem_univ _⟩
  let γ := S.inf' hS fun i => -centralExponents k (centralCutoffOffset k) i
  have hγ : 0 < γ := by
    apply (Finset.lt_inf'_iff _).2
    intro i _
    exact neg_pos.mpr (hrows i)
  let Δ := min (1 / 1000) (γ / 100)
  have hΔ : 0 < Δ := lt_min (by norm_num) (by linarith)
  have hΔγ : Δ ≤ γ / 100 := min_le_right _ _
  refine ⟨centralCutoffOffset k, Δ, hρ, hΔ, by linarith, min_le_left _ _, ?_⟩
  intro i
  have hle : γ ≤ -centralExponents k (centralCutoffOffset k) i :=
    Finset.inf'_le _ (show i ∈ S from mem_univ _)
  linarith

theorem centralThreshold {k ρ : ℝ} (hρ : 0 < ρ) (h : centralExponents k ρ 0 < 0) :
    k < 15 / 29 := by
  simp [centralExponents] at h
  linarith

theorem strictLengthChain :
    (27 / 53 : ℚ) < 15 / 29 ∧ (15 / 29 : ℚ) < 9 / 17 ∧
      (9 / 17 : ℚ) < 15 / 28 ∧ (15 / 28 : ℚ) < 5 / 9 ∧
      (15 / 29 : ℚ) - 27 / 53 = 12 / 1537 ∧
      (9 / 17 : ℚ) - 15 / 29 = 6 / 493 ∧
      (15 / 28 : ℚ) - 9 / 17 = 3 / 476 ∧ (5 / 9 : ℚ) - 15 / 28 = 5 / 252 := by
  norm_num

theorem nonvanishingComparisons :
    (15 / 29 : ℚ) / (1 + 15 / 29) = 15 / 44 ∧
      (27 / 53 : ℚ) / (1 + 27 / 53) = 27 / 80 ∧
      (15 / 44 : ℚ) - 27 / 80 = 3 / 880 ∧ (27 / 80 : ℚ) < 15 / 44 := by
  norm_num

theorem nonvanishingBeatsFiveThirteenths {k : ℝ} (hk : 0 < k) :
    5 / 13 < k / (1 + k) ↔ 5 / 8 < k := by
  rw [lt_div_iff₀ (by linarith : 0 < 1 + k)]
  constructor <;> intro h <;> linarith

/-- The logarithmic hard-box geometry after deleting the three easy regions. -/
theorem centralDyadicGeometry {k δ η a b m n : ℝ}
    (ha : a ≤ k) (hb : b ≤ k) (hδ : 0 ≤ δ) (hη : η ≤ δ)
    (hprod : m + n ≤ 1 + η) (hd : 2 - 2 * δ < a + b + m + n)
    (heasy₁ : ¬(b + m ≤ 1 - 6 * δ + η ∧ a ≤ n - 2 * δ ∧ m ≤ b - 2 * δ))
    (heasy₂ : ¬(a + n ≤ 1 - 6 * δ + η ∧ b ≤ m - 2 * δ ∧ n ≤ a - 2 * δ)) :
    1 - k - 2 * δ - η ≤ a ∧ 1 - k - 2 * δ - η ≤ b ∧
      2 - 3 * k - 8 * δ ≤ m ∧ 2 - 3 * k - 8 * δ ≤ n ∧
      m ≤ k + 6 * δ ∧ n ≤ k + 6 * δ ∧ |n - m| ≤ 4 * k - 2 + 14 * δ := by
  have hA : 1 - k - 2 * δ - η ≤ a := by linarith
  have hB : 1 - k - 2 * δ - η ≤ b := by linarith
  have hM : m ≤ k + 6 * δ := by
    by_contra! hm
    exact heasy₂ ⟨by linarith, by linarith, by linarith⟩
  have hN : n ≤ k + 6 * δ := by
    by_contra! hn
    exact heasy₁ ⟨by linarith, by linarith, by linarith⟩
  refine ⟨hA, hB, by linarith, by linarith, hM, hN, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    linarith

/-- The forward support and the Poisson product scale. -/
theorem centralForwardPoissonGeometry {a b m n d g v : ℝ}
    (horient : a + m ≤ b + n) (hg : g ≤ b - d - m)
    (hv : v ≤ b + n - d - 1) :
    (a - d) + (d + m - b) - n ≤ 0 ∧
      g + v ≤ 2 * b + n - m - 2 * d - 1 := by
  constructor <;> linarith

theorem centralBlockExponentBounds {k δ ρ a b m n d j s : ℝ}
    (ha : a ≤ k) (hb : b ≤ k) (hr : n - m ≤ 4 * k - 2 + 14 * δ)
    (hj : j ≤ 2 * b + n - m - 2 * d - 1) (hs : s ≤ (a - d) / 2) :
    max (a / 4 + b) (5 * b / 4) + (n - m) / 4 + (2 * k / 3 + ρ) / 4 - 3 / 4
      ≤ centralExponents k ρ 0 + 7 * δ / 2 ∧
    -1 + a / 2 + 2 * b - (2 * k / 3 + ρ) + (n - m) / 2
      ≤ centralExponents k ρ 1 + 7 * δ ∧
    -1 + (a + b) / 2 + (n - m) / 2 ≤ centralExponents k ρ 2 + 7 * δ ∧
    j + s - (b - d) ≤ centralExponents k ρ 3 + 14 * δ - 3 * d / 2 := by
  have hmax : max (a / 4 + b) (5 * b / 4) ≤ 5 * k / 4 :=
    max_le (by linarith) (by linarith)
  simp [centralExponents]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩


/-- The logarithmic length and gcd multiplier outside the fourth moment. -/
theorem centralFourthNormalization (a b m n d : ℝ) :
    (d + m - b) - (a + b + m + n) / 2 + (b - d) +
        (3 / 4 : ℝ) * ((2 * b + n - m - 2 * d - 1) + (a - d)) =
      -3 / 4 - 9 * d / 4 + a / 4 + b + (n - m) / 4 := by
  ring

/-- The logarithmic gcd weights of Weil completion and the integer-count zero term. -/
theorem centralCompletionNormalization (a b m n d a₂ d₂ : ℝ) :
    (b + n - d - 1) + (a₂ - d₂) + 3 * (b - d) / 2 - (a + b + m + n) / 2 =
      -1 + a₂ - a / 2 + 2 * b + (n - m) / 2 - 5 * d / 2 - d₂ ∧
    (b + n - d - 1) + (a - d) - (a + b + m + n) / 2 =
      -1 + (a + b) / 2 + (n - m) / 2 - 2 * d := by
  constructor <;> ring

/-! ## Exact arithmetic and interpolation -/

open FareyGoldbach.N2QCoverageResidual.Exponents in
/-- The equal-cutoff Vaughan decomposition through the square of the cutoff. -/
theorem centralVaughan {Y n : ℕ} (hn : n ≤ Y * Y) :
    ArithmeticFunction.moebius n = 2 * moebiusBelow Y n -
      ((moebiusBelow Y * moebiusBelow Y) *
        (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n := by
  have tail {m : ℕ} (hm : m ≤ Y * Y) : (moebiusAbove Y * moebiusAbove Y) m = 0 := by
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases hleft : p.1 ≤ Y
    · simp [moebius_above_apply, Nat.not_lt_of_ge hleft]
    · have hright : p.2 ≤ Y := by
        by_contra! h₂
        have h₁ : Y < p.1 := lt_of_not_ge hleft
        have hp' := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hprod : Y * Y < p.1 * p.2 :=
          (Nat.mul_le_mul_left Y h₂.le).trans_lt (Nat.mul_lt_mul_of_pos_right h₁ (by omega))
        exact (not_lt_of_ge hm) (hp' ▸ hprod)
      simp [moebius_above_apply, Nat.not_lt_of_ge hright]
  have htail : ((moebiusAbove Y * moebiusAbove Y) *
      (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n = 0 := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    refine Finset.sum_eq_zero fun m hm => ?_
    obtain ⟨hdvd, hn0⟩ := Nat.mem_divisors.mp hm
    exact tail ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd).trans hn)
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) (moebius_truncation_convolution Y)
  simpa only [add_apply, IsSubApply.sub_apply, htail, add_zero,
    two_mul] using h

private theorem centralPairOfLargest {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxz : x ≤ z) (hyz : y ≤ z) : x * y ≤ (x * y * z) ^ (2 / 3 : ℝ) := by
  have hxy : 0 < x * y := mul_pos hx hy
  have hxyz : 0 < x * y * z := mul_pos hxy hz
  have hprod : x * y ≤ z ^ 2 := by
    simpa only [pow_two] using mul_le_mul hxz hyz hy.le hz.le
  have hcubes : (x * y) ^ 3 ≤ (x * y * z) ^ 2 := by
    calc
      _ = (x * y) ^ 2 * (x * y) := by ring
      _ ≤ (x * y) ^ 2 * z ^ 2 := mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
      _ = _ := by ring
  have hcube : ((x * y * z) ^ (2 / 3 : ℝ)) ^ (3 : ℝ) = (x * y * z) ^ 2 := by
    rw [← Real.rpow_mul hxyz.le, show (2 / 3 : ℝ) * 3 = 2 by norm_num, Real.rpow_ofNat]
  apply (Real.rpow_le_rpow_iff hxy.le (Real.rpow_nonneg hxyz.le _) (by norm_num : (0 : ℝ) < 3)).mp
  rw [Real.rpow_ofNat, hcube]
  exact hcubes

theorem centralLargestFactor {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let m := max x (max y z)
    let P := x * y * z
    (m = x ∧ y * z ≤ P ^ (2 / 3 : ℝ)) ∨
    (m = y ∧ x * z ≤ P ^ (2 / 3 : ℝ)) ∨
    (m = z ∧ x * y ≤ P ^ (2 / 3 : ℝ)) := by
  dsimp only
  by_cases hxmax : max y z ≤ x
  · refine Or.inl ⟨max_eq_left hxmax, ?_⟩
    rw [show x * y * z = y * z * x by ring]
    exact centralPairOfLargest hy hz hx ((le_max_left y z).trans hxmax)
      ((le_max_right y z).trans hxmax)
  · have hxle : x ≤ max y z := le_of_lt (lt_of_not_ge hxmax)
    rw [max_eq_right hxle]
    rcases le_total y z with hyz | hzy
    · rw [max_eq_right hyz] at hxle ⊢
      exact Or.inr (Or.inr ⟨rfl, centralPairOfLargest hx hy hz hxle hyz⟩)
    · rw [max_eq_left hzy] at hxle ⊢
      refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      rw [show x * y * z = x * z * y by ring]
      exact centralPairOfLargest hx hz hy hxle hzy

theorem centralGcdFactorLeft {a₁ a₂ b : ℕ} (h₁ : 0 < a₁) :
    let d := Nat.gcd (a₁ * a₂) b
    let d₁ := Nat.gcd a₁ d
    let d₂ := d / d₁
    d₂ ∣ a₂ ∧ Nat.Coprime (a₁ / d₁) d₂ := by
  let d := Nat.gcd (a₁ * a₂) b
  let d₁ := Nat.gcd a₁ d
  let d₂ := d / d₁
  change d₂ ∣ a₂ ∧ Nat.Coprime (a₁ / d₁) d₂
  have hd₁ : 0 < d₁ := Nat.gcd_pos_of_pos_left d h₁
  have hcop : Nat.Coprime (a₁ / d₁) d₂ := Nat.coprime_div_gcd_div_gcd hd₁
  refine ⟨hcop.symm.dvd_of_dvd_mul_left ?_, hcop⟩
  have hddvd : d ∣ a₁ * a₂ := Nat.gcd_dvd_left _ _
  have hd₁a₁ : d₁ ∣ a₁ := Nat.gcd_dvd_left _ _
  have hd₁d : d₁ ∣ d := Nat.gcd_dvd_right _ _
  have hcancel : d₁ * d₂ ∣ d₁ * ((a₁ / d₁) * a₂) := by
    change d₁ * (d / d₁) ∣ d₁ * ((a₁ / d₁) * a₂)
    rwa [← Nat.mul_assoc, Nat.mul_div_cancel' hd₁d, Nat.mul_div_cancel' hd₁a₁]
  exact Nat.dvd_of_mul_dvd_mul_left hd₁ hcancel

theorem centralGcdFactorRight {a₁ a₂ b : ℕ} (h₂ : 0 < a₂) :
    let d := Nat.gcd (a₁ * a₂) b
    let d₂ := Nat.gcd a₂ d
    let d₁ := d / d₂
    d₁ ∣ a₁ ∧ Nat.Coprime (a₂ / d₂) d₁ := by
  simpa only [Nat.mul_comm a₂ a₁] using centralGcdFactorLeft (a₂ := a₁) (b := b) h₂

theorem displacementDvd {a b d m n σ q r : ℤ}
    (ha : d ∣ a) (hb : d ∣ b) (hc : IsCoprime d q)
    (h : a * m - σ * b * n = q * r) :
    d ∣ r := by
  apply hc.dvd_of_dvd_mul_left
  rw [← h]
  exact dvd_sub (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _)

theorem moebiusGcdMask (d u v : ℕ) :
    ArithmeticFunction.moebius (d * u) * ArithmeticFunction.moebius (d * v) =
      if Nat.Coprime d (u * v) then ArithmeticFunction.moebius d ^ 2 *
        ArithmeticFunction.moebius u * ArithmeticFunction.moebius v else 0 := by
  by_cases h : Nat.Coprime d (u * v)
  · have hu := (Nat.coprime_mul_iff_right.mp h).1
    have hv := (Nat.coprime_mul_iff_right.mp h).2
    rw [ite_eq_left h, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hu,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hv]
    ring
  · rw [ite_eq_right h]
    by_contra hn
    have hs₁ := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp (left_ne_zero_of_mul hn)
    have hs₂ := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp (right_ne_zero_of_mul hn)
    apply h
    exact (Nat.coprime_iff_isRelPrime.mpr (IsRelPrime.of_squarefree_mul hs₁)).mul_right
      (Nat.coprime_iff_isRelPrime.mpr (IsRelPrime.of_squarefree_mul hs₂))

theorem sharpReducedEndpoint {K d a₁ a₂ : ℕ} (hd : 0 < d) (ha₂ : 0 < a₂) :
    d * a₁ * a₂ ≤ K ↔ a₁ ≤ K / (d * a₂) := by
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos hd ha₂)]
  rw [show a₁ * (d * a₂) = d * a₁ * a₂ by ring]

/-- Interpolation between logarithmic endpoints preserves every integer sample. -/
theorem sharpLogSample {K n : ℕ} (hK : 0 < K) (hn : 0 < n) {P : ℝ} (hP : 0 < P)
    (F : ℝ → ℂ)
    (hleft : ∀ t ≤ Real.log ((K : ℝ) / P), F t = 1)
    (hright : ∀ t ≥ Real.log (((K : ℝ) + 1) / P), F t = 0) :
    F (Real.log ((n : ℝ) / P)) = if n ≤ K then 1 else 0 := by
  split_ifs with h
  · exact hleft _ (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast h) hP.le))
  · have hkn : K + 1 ≤ n := by omega
    apply hright _
    apply Real.log_le_log (by positivity)
    apply div_le_div_of_nonneg_right _ hP.le
    exact_mod_cast hkn

theorem finiteParityOrthogonality : FareyGoldbach.DirichletRatios.ParityOrthogonalitySpec :=
  FareyGoldbach.DirichletRatios.parity_orthogonality

theorem finiteParityFamilyCount : FareyGoldbach.DirichletRatios.ParityCountSpec :=
  FareyGoldbach.DirichletRatios.parity_count

theorem parityResidueBalance (ε : ℂ) :
    2 * (1 + ε / 2) - 1 = 1 + ε := by ring

/-! ## Finite Cauchy--Schwarz for central nonvanishing -/

theorem finiteSupportCauchySchwarz {ι : Type*} (s t : Finset ι) (f : ι → ℂ)
    (ht : t ⊆ s) (hz : ∀ i ∈ s, i ∉ t → f i = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (t.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have hsum : (∑ i ∈ t, f i) = ∑ i ∈ s, f i := sum_subset ht hz
  rw [← hsum]
  calc
    _ ≤ (∑ i ∈ t, ‖f i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (t.card : ℝ) * ∑ i ∈ t, ‖f i‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq t (fun _ => (1 : ℝ)) (fun i => ‖f i‖)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => sq_nonneg ‖f i‖)) (by positivity)

open scoped Classical in
theorem nonvanishingCauchySchwarz {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    ‖∑ i, z i‖ ^ 2 ≤ ((Finset.univ.filter fun i => z i ≠ 0).card : ℝ) * ∑ i, ‖z i‖ ^ 2 := by
  apply finiteSupportCauchySchwarz _ _ z (filter_subset _ _)
  intro i _ h
  by_contra hn
  exact h (mem_filter.mpr ⟨mem_univ _, hn⟩)

theorem normalizedNonvanishingBound {ι : Type*} (s t : Finset ι) (f : ι → ℂ)
    (ht : t ⊆ s) (hz : ∀ i ∈ s, i ∉ t → f i = 0) :
    ‖(∑ i ∈ s, f i) / (s.card : ℂ)‖ ^ 2 ≤
      ((t.card : ℝ) / s.card) * ((∑ i ∈ s, ‖f i‖ ^ 2) / s.card) := by
  have h := finiteSupportCauchySchwarz s t f ht hz
  rw [norm_div, Complex.norm_natCast, div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)


/-! ## Exact residue completion and discrete variation -/

/-- The residue weight retains the original integer set, including its endpoints. -/
def periodizedWeight {u : ℕ} (S : Finset ℤ) (F : ℤ → ℂ) (x : ZMod u) : ℂ :=
  ∑ n ∈ S, if (n : ZMod u) = x then F n else 0

/-- The normalized additive Fourier coefficient at every residue, including zero. -/
def finiteCompletionCoeff {u : ℕ} [NeZero u] (S : Finset ℤ) (F : ℤ → ℂ) (k : ZMod u) : ℂ :=
  (u : ℂ)⁻¹ * ∑ n ∈ S, ZMod.stdAddChar (-((n : ZMod u) * k)) * F n

theorem finiteCompletionCoeffZero {u : ℕ} [NeZero u] (S : Finset ℤ) (F : ℤ → ℂ) :
    finiteCompletionCoeff S F (0 : ZMod u) = (u : ℂ)⁻¹ * ∑ n ∈ S, F n := by
  simp [finiteCompletionCoeff]

theorem finiteCompletionCoeff_eq_dft {u : ℕ} [NeZero u] (S : Finset ℤ) (F : ℤ → ℂ)
    (k : ZMod u) : finiteCompletionCoeff S F k =
    (u : ℂ)⁻¹ * ZMod.dft (periodizedWeight S F) k := by
  rw [finiteCompletionCoeff, ZMod.dft_apply]
  congr 1
  simp only [smul_eq_mul, periodizedWeight, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [Finset.sum_ite_eq]

theorem finiteCompletionCoeff_inversion {u : ℕ} [NeZero u] (S : Finset ℤ) (F : ℤ → ℂ)
    (x : ZMod u) :
    periodizedWeight S F x = ∑ k : ZMod u, finiteCompletionCoeff S F k * ZMod.stdAddChar (x * k) := by
  have h := congrFun (ZMod.dft.symm_apply_apply (periodizedWeight (u := u) S F)) x
  rw [ZMod.invDFT_apply] at h
  rw [← h]
  simp only [finiteCompletionCoeff_eq_dft, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm k x]
  ring

/-- Completion of a sharp integer sum against any periodic kernel, including a unit-class kernel. -/
theorem sharpFiniteCompletion {u : ℕ} [NeZero u] (S : Finset ℤ) (F : ℤ → ℂ) (K : ZMod u → ℂ) :
    (∑ n ∈ S, F n * K (n : ZMod u)) =
      ∑ k : ZMod u, finiteCompletionCoeff S F k * (∑ x : ZMod u, K x * ZMod.stdAddChar (x * k)) := by
  have hperiod : (∑ x : ZMod u, periodizedWeight S F x * K x) =
      ∑ n ∈ S, F n * K (n : ZMod u) := by
    simp only [periodizedWeight, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [Finset.sum_ite_eq]
  rw [← hperiod]
  simp_rw [finiteCompletionCoeff_inversion, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Discrete summation by parts on a cyclic residue group. -/
theorem cyclicSummationByParts {u : ℕ} [NeZero u] (F : ZMod u → ℂ) (k : ZMod u) :
    ZMod.dft (fun x => F (x + 1) - F x) k =
      (ZMod.stdAddChar k - 1) * ZMod.dft F k := by
  have hphase (x : ZMod u) :
      ZMod.stdAddChar (-(x * k)) * F (x + 1) =
        ZMod.stdAddChar k * (ZMod.stdAddChar (-((x + 1) * k)) * F (x + 1)) := by
    rw [← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  have hshift :
      (∑ x : ZMod u, ZMod.stdAddChar (-((x + 1) * k)) * F (x + 1)) =
        ∑ x : ZMod u, ZMod.stdAddChar (-(x * k)) * F x :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod u)) _ _ (fun _ => rfl)
  simp only [ZMod.dft_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  simp_rw [hphase]
  rw [← Finset.mul_sum, hshift]
  ring

/-- The normalized Fourier coefficient is controlled by the exact cyclic total variation. -/
theorem cyclicSummationByPartsBound {u : ℕ} [NeZero u] (F : ZMod u → ℂ) (k : ZMod u) :
    ‖ZMod.stdAddChar k - 1‖ * ‖(u : ℂ)⁻¹ * ZMod.dft F k‖ ≤
      (u : ℝ)⁻¹ * ∑ x : ZMod u, ‖F (x + 1) - F x‖ := by
  have h : ‖(ZMod.stdAddChar k - 1) * ZMod.dft F k‖ ≤
      ∑ x : ZMod u, ‖F (x + 1) - F x‖ := by
    rw [← cyclicSummationByParts, ZMod.dft_apply]
    calc
      _ ≤ ∑ x : ZMod u, ‖ZMod.stdAddChar (-(x * k)) • (F (x + 1) - F x)‖ :=
        norm_sum_le _ _
      _ = _ := by simp [smul_eq_mul]
  rw [norm_mul] at h
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ = (u : ℝ)⁻¹ * (‖ZMod.stdAddChar k - 1‖ * ‖ZMod.dft F k‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)


/-- The transition width has the scale of the inverse integer cutoff. -/
theorem sharpLogWidth {K : ℕ} (hK : 0 < K) {P : ℝ} (hP : 0 < P) :
    1 / ((K : ℝ) + 1) ≤ Real.log (((K : ℝ) + 1) / P) - Real.log ((K : ℝ) / P) ∧
    Real.log (((K : ℝ) + 1) / P) - Real.log ((K : ℝ) / P) ≤ 1 / (K : ℝ) := by
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hh : Real.log (((K : ℝ) + 1) / P) - Real.log ((K : ℝ) / P) =
      Real.log (1 + 1 / (K : ℝ)) := by
    calc
      _ = Real.log ((K : ℝ) + 1) - Real.log (K : ℝ) := by
        rw [Real.log_div (by positivity : (K : ℝ) + 1 ≠ 0) hP.ne', Real.log_div hk.ne' hP.ne']
        ring
      _ = _ := by
        rw [← Real.log_div (by positivity : (K : ℝ) + 1 ≠ 0) hk.ne']
        congr 1
        field_simp
  rw [hh]
  constructor
  · refine le_trans ?_ (Real.le_log_one_add_of_nonneg (by positivity : 0 ≤ 1 / (K : ℝ)))
    rw [le_div_iff₀ (by positivity)]
    field_simp
    linarith
  · have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (K : ℝ))
    linarith

theorem finiteCompletionZeroBound {u : ℕ} [NeZero u] (S : Finset ℤ) (F : ℤ → ℂ)
    {C : ℝ} (hf : ∀ n ∈ S, ‖F n‖ ≤ C) :
    ‖finiteCompletionCoeff S F (0 : ZMod u)‖ ≤ (S.card : ℝ) * C / u := by
  rw [finiteCompletionCoeffZero, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (u : ℝ)⁻¹ * ∑ n ∈ S, ‖F n‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (u : ℝ)⁻¹ * ∑ _n ∈ S, C := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hf) (by positivity)
    _ = _ := by simp [div_eq_mul_inv, mul_comm, mul_left_comm]

/-- A nonzero finite angular frequency is measured by its distance to the two endpoints. -/
theorem finitePhaseGap {u : ℕ} [NeZero u] (k : ZMod u) :
    4 * ((min k.val (u - k.val) : ℕ) : ℝ) / u ≤ ‖ZMod.stdAddChar k - 1‖ := by
  have hu : (0 : ℝ) < u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne u)
  have hku : k.val < u := ZMod.val_lt k
  let y : ℝ := (k.val : ℝ) / u
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hy' : y ≤ 1 := (div_le_iff₀ hu).2 (by
    rw [one_mul]
    exact_mod_cast hku.le)
  have hM : ((min k.val (u - k.val) : ℕ) : ℝ) / u = min y (1 - y) := by
    rw [Nat.cast_min, Nat.cast_sub hku.le]
    have hh : ((u : ℝ) - k.val) / u = 1 - y := by
      simp [y, sub_div, hu.ne']
    by_cases h : (k.val : ℝ) ≤ (u : ℝ) - k.val
    · rw [min_eq_left h, min_eq_left (((div_le_div_iff_of_pos_right hu).2 h).trans_eq hh)]
    · have h' := le_of_not_ge h
      rw [min_eq_right h', min_eq_right (hh.symm.trans_le ((div_le_div_iff_of_pos_right hu).2 h')), hh]
  have hchar : ZMod.stdAddChar k = Complex.exp (Complex.I * ((2 * Real.pi * y : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    push_cast [y]
    congr 1
    ring
  rw [hchar, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_assoc, hM]
  rw [show 2 * Real.pi * y / 2 = Real.pi * y by ring]
  have hsin : 0 ≤ Real.sin (Real.pi * y) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by simpa using mul_le_mul_of_nonneg_left hy' Real.pi_pos.le)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases hl : y ≤ 1 - y
  · rw [min_eq_left hl]
    have h := Real.mul_le_sin (x := Real.pi * y) (by positivity) (by
      calc
        Real.pi * y ≤ Real.pi * (1 / 2) :=
          mul_le_mul_of_nonneg_left (show y ≤ 1 / 2 by linarith) Real.pi_pos.le
        _ = _ := by ring)
    have hw : 2 / Real.pi * (Real.pi * y) = 2 * y := by field_simp
    rw [hw] at h
    linarith
  · have hr : 1 - y ≤ y := le_of_not_ge hl
    rw [min_eq_right hr]
    have h := Real.mul_le_sin (x := Real.pi * (1 - y))
      (mul_nonneg Real.pi_pos.le (by linarith)) (by
        calc
          Real.pi * (1 - y) ≤ Real.pi * (1 / 2) :=
            mul_le_mul_of_nonneg_left (show 1 - y ≤ 1 / 2 by linarith) Real.pi_pos.le
          _ = _ := by ring)
    have hw : 2 / Real.pi * (Real.pi * (1 - y)) = 2 * (1 - y) := by field_simp
    rw [hw, show Real.pi * (1 - y) = Real.pi - Real.pi * y by ring, Real.sin_pi_sub] at h
    linarith

theorem finiteCompletionVariation {u : ℕ} [NeZero u] (S : Finset ℤ) (F : ℤ → ℂ) (k : ZMod u) :
    4 * ((min k.val (u - k.val) : ℕ) : ℝ) * ‖finiteCompletionCoeff S F k‖ ≤
      ∑ x : ZMod u, ‖periodizedWeight S F (x + 1) - periodizedWeight S F x‖ := by
  have hu : (0 : ℝ) < u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne u)
  have h := cyclicSummationByPartsBound (periodizedWeight S F) k
  rw [← finiteCompletionCoeff_eq_dft] at h
  have h' := (mul_le_mul_of_nonneg_right (finitePhaseGap k) (norm_nonneg _)).trans h
  apply (div_le_div_iff_of_pos_right hu).1
  convert h' using 1 <;> ring


open scoped Classical in
/-- Extend the weight by zero before taking the integer differences at the two endpoints. -/
def sharpIntegerVariation (S : Finset ℤ) (F : ℤ → ℂ) : ℝ :=
  ∑ n ∈ S ∪ S.image (fun n => n - 1),
    ‖(if n + 1 ∈ S then F (n + 1) else 0) - (if n ∈ S then F n else 0)‖

theorem periodizedVariation_le {u : ℕ} [NeZero u] (S : Finset ℤ) (F : ℤ → ℂ) :
    (∑ x : ZMod u, ‖periodizedWeight S F (x + 1) - periodizedWeight S F x‖) ≤
      sharpIntegerVariation S F := by
  classical
  let S' := S.image (fun n : ℤ => n - 1)
  let T := S ∪ S'
  let G : ℤ → ℂ := fun n => if n ∈ S then F n else 0
  have hshift (x : ZMod u) : periodizedWeight S F (x + 1) =
      ∑ n ∈ S', if (n : ZMod u) = x then G (n + 1) else 0 := by
    symm
    dsimp only [S']
    have hinj : Set.InjOn (fun n : ℤ => n - 1) (↑S : Set ℤ) := by
      intro m _ n _ h
      change m - 1 = n - 1 at h
      omega
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp [G, hn, Int.cast_sub, sub_eq_iff_eq_add]
  have hbase (x : ZMod u) : periodizedWeight S F x =
      ∑ n ∈ S, if (n : ZMod u) = x then G n else 0 := by
    exact Finset.sum_congr rfl fun n hn => by simp [G, hn]
  have hT (x : ZMod u) : periodizedWeight S F (x + 1) - periodizedWeight S F x =
      ∑ n ∈ T, if (n : ZMod u) = x then G (n + 1) - G n else 0 := by
    have hshift' := Finset.sum_subset (s₂ := T) (f := fun n : ℤ =>
      if (n : ZMod u) = x then G (n + 1) else 0) (show S' ⊆ T from subset_union_right)
      (fun n _ hn => by
        have h0 : n + 1 ∉ S := by
          intro hmem
          apply hn
          exact mem_image.mpr ⟨n + 1, hmem, by omega⟩
        simp [G, h0])
    have hbase' := Finset.sum_subset (s₂ := T) (f := fun n : ℤ =>
      if (n : ZMod u) = x then G n else 0) (show S ⊆ T from subset_union_left)
      (fun n _ hn => by simp [G, hn])
    rw [hshift, hbase, hshift', hbase', ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by split_ifs <;> simp_all
  calc
    _ ≤ ∑ x : ZMod u, ∑ n ∈ T, if (n : ZMod u) = x then ‖G (n + 1) - G n‖ else 0 := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hT]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ => by split_ifs <;> simp)
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ => by simp [G, Finset.sum_ite_eq]

/-- The nonzero finite Fourier bound with the sharp integer endpoint still present. -/
theorem sharpCompletionNonzeroBound {u : ℕ} [NeZero u] (S : Finset ℤ) (F : ℤ → ℂ)
    {k : ZMod u} (hk : k ≠ 0) :
    ‖finiteCompletionCoeff S F k‖ ≤
      sharpIntegerVariation S F / (4 * ((min k.val (u - k.val) : ℕ) : ℝ)) := by
  have h₁ : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk ((ZMod.val_eq_zero k).mp h))
  have h₂ : 0 < u - k.val := Nat.sub_pos_of_lt (ZMod.val_lt k)
  have hmin : (0 : ℝ) < (min k.val (u - k.val) : ℕ) := by exact_mod_cast lt_min h₁ h₂
  apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hmin)).2
  rw [mul_comm _ (4 * _)]
  exact (finiteCompletionVariation S F k).trans (periodizedVariation_le S F)

end
end FareyGoldbach.TwistedMoment1528

namespace FareyGoldbach.TwistedMoment1528

noncomputable section

private def rawPos (x : ℝ) : ℝ := max x 0

private theorem rawPos_mono {x y : ℝ} (h : x ≤ y) : rawPos x ≤ rawPos y :=
  max_le_max h le_rfl

private theorem rawPos_nonneg (x : ℝ) : 0 ≤ rawPos x := le_max_right _ _

private theorem rawPos_ge (x : ℝ) : x ≤ rawPos x := le_max_left _ _

private theorem rawPos_shift (x y : ℝ) (hy : 0 ≤ y) :
    rawPos (x + y) ≤ rawPos x + y := by
  unfold rawPos
  exact max_le (by linarith [le_max_left x (0 : ℝ)])
    (by linarith [le_max_right x (0 : ℝ)])

private theorem rawPos_add (x y : ℝ) : rawPos (x + y) ≤ rawPos x + rawPos y := by
  unfold rawPos
  exact max_le (by linarith [le_max_left x (0 : ℝ), le_max_left y (0 : ℝ)])
    (by linarith [le_max_right x (0 : ℝ), le_max_right y (0 : ℝ)])

/-- Complete old density row of (S.11), in the four-times-exponent convention. -/
def densityRhs (a b j t : ℝ) : ℝ :=
  3 * j + 3 * t - 2 * a + max (1 / 2 - 2 * t) 0 + (7 / 32) * max (a + b - 1 - j) 0

/-- Discrete common diagonal row of (S.11). -/
def diagonalRhs (a b j t : ℝ) : ℝ :=
  2 * j + 3 * t - a - b + max (1 / 2 - 2 * t) 0 +
    (7 / 32) * max (a + b - 1 - j) 0 + (7 / 32) * max (t - j) 0

/-- Continuous spectrum row of (S.11). -/
def continuousRhs (a b j t : ℝ) : ℝ :=
  2 * j + 3 * t - a - b + max (b - a - t) 0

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
  j_le_t : p.j ≤ p.t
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

private theorem rawFibre_le {p : RawSpectralBox} {χ : ℝ}
    (h : RawSpectralAdmissible p χ) : p.fibre ≤ p.s + p.g := by
  unfold RawSpectralBox.fibre
  exact max_le (by linarith [h.j_le_t]) (by linarith [h.s_nonneg, h.g_nonneg])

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

private theorem rawFibreBreakLe {p : RawSpectralBox} {χ : ℝ}
    (h : RawSpectralAdmissible p χ) :
    p.x0 - (2 * p.j - p.fibre) ≤ rawPos (p.t - p.j) := by
  by_cases hs : 0 ≤ p.j - p.t + p.s + p.g
  · simp only [RawSpectralBox.x0, RawSpectralBox.fibre, max_eq_left hs]
    linarith [rawPos_nonneg (p.t - p.j)]
  · simp only [RawSpectralBox.x0, RawSpectralBox.fibre, max_eq_right (le_of_not_ge hs)]
    linarith [rawPos_ge (p.t - p.j), h.s_nonneg, h.g_nonneg]

private theorem rawFibrePeak {p : RawSpectralBox} {χ : ℝ}
    (h : RawSpectralAdmissible p χ) :
    p.m2 + (7 / 32) * rawPos (p.cStar - p.j + p.x0 - p.xv) ≤
      2 * p.j + p.fibre + (7 / 32) * (rawPos (p.cStar - p.j) + rawPos (p.t - p.j)) := by
  let xStar := 2 * p.j - p.fibre
  have hp := rawPos_add (p.cStar - p.j) (p.x0 - xStar)
  rw [show p.cStar - p.j + (p.x0 - xStar) = p.cStar - p.j + p.x0 - xStar by ring] at hp
  have hs : rawPos (p.x0 - xStar) ≤ rawPos (p.t - p.j) := by
    rw [show rawPos (p.t - p.j) = p.t - p.j by exact max_eq_left (sub_nonneg.mpr h.j_le_t)]
    exact max_le (by simpa only [xStar, rawPos, max_eq_left (sub_nonneg.mpr h.j_le_t)]
      using rawFibreBreakLe h) (sub_nonneg.mpr h.j_le_t)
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
  linarith [h.s_nonneg, h.g_nonneg]

/-- The continuous inequality absorbs frequency padding by at most 2χ. -/
theorem rawContinuousPadded {p : RawSpectralBox} {χ : ℝ} (h : RawSpectralAdmissible p χ) :
    p.continuousRaw ≤ continuousRhs p.a p.b p.j p.t + 2 * χ := by
  have hF := rawFibre_le h
  have hx : rawPos (p.xv - p.q) ≤ p.s := by
    unfold rawPos
    apply max_le _ h.s_nonneg
    have ht := h.xv_le
    simp only [RawSpectralBox.x0, RawSpectralBox.q] at ht ⊢
    linarith [h.j_le_t]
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
  linarith [h.s_nonneg, h.g_nonneg]

/-- The common +2χ ledger, still before the regular spectral and moment factors. -/
theorem rawSpectralPadded {p : RawSpectralBox} {χ : ℝ} (h : RawSpectralAdmissible p χ) :
    p.densityRaw ≤ densityRhs p.a p.b p.j p.t + 2 * χ ∧
    p.diagonalRaw ≤ diagonalRhs p.a p.b p.j p.t + 2 * χ ∧
    p.continuousRaw ≤ continuousRhs p.a p.b p.j p.t + 2 * χ :=
  ⟨rawDensityPadded h,
    le_trans (rawDiagonalPadded h) (by linarith [h.padding_nonneg]),
    rawContinuousPadded h⟩

/-- The three inequalities (S.11) with no padding. -/
theorem rawSpectralExact {p : RawSpectralBox} (h : RawSpectralAdmissible p 0) :
    p.densityRaw ≤ densityRhs p.a p.b p.j p.t ∧
    p.diagonalRaw ≤ diagonalRhs p.a p.b p.j p.t ∧
    p.continuousRaw ≤ continuousRhs p.a p.b p.j p.t := by
  simpa only [mul_zero, add_zero] using rawSpectralPadded h

/-- The exponent for the normalized finite sum, including the regular h/4 term. -/
def spectralFiniteExponent (rhs h : ℝ) : ℝ := rhs / 4 + h / 4

/-- The exponent for the moment block, keeping d⁻¹ external. -/
def spectralMomentExponent (rhs h r : ℝ) : ℝ := rhs / 4 - h / 4 - |r| / 2

theorem spectralExponentNormalization (rhs h r : ℝ) :
    spectralFiniteExponent rhs h + (-h / 2 - |r| / 2) = spectralMomentExponent rhs h r := by
  unfold spectralFiniteExponent spectralMomentExponent
  ring

/-- Padding in the four-times ledger contributes χ/2 to the final moment exponent. -/
theorem spectralMomentPadding (raw rhs h r χ : ℝ) (hp : raw ≤ rhs + 2 * χ) :
    spectralMomentExponent raw h r ≤ spectralMomentExponent rhs h r + χ / 2 := by
  unfold spectralMomentExponent
  linarith


/-- The exact square-root length factor in (S.3) and its external gcd weight. -/
theorem spectralScaleFactor (A B M N d : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hM : 0 < M) (hN : 0 < N) (hd : 0 < d) :
    ((d * M / B) * (A / d) * (B / d)) / Real.sqrt (A * B * M * N) =
      d⁻¹ * Real.sqrt ((A * M) / (B * N)) := by
  have hAM := mul_pos hA hM
  have hBN := mul_pos hB hN
  have hSA := Real.sqrt_pos.2 hAM
  have hSB := Real.sqrt_pos.2 hBN
  calc
    _ = (A * M / d) / Real.sqrt (A * B * M * N) := by
      congr 1
      field_simp [hB.ne', hd.ne']
    _ = (Real.sqrt (A * M) ^ 2 / d) / Real.sqrt (A * B * M * N) := by
      rw [Real.sq_sqrt hAM.le]
    _ = _ := by
      rw [show A * B * M * N = (A * M) * (B * N) by ring,
        Real.sqrt_mul hAM.le, Real.sqrt_div hAM.le]
      field_simp [hd.ne', hSA.ne', hSB.ne']

/-- The full factor (S.3) with the limiting height exponent. -/
theorem spectralScaleMomentNormalization (q A B M N d h r : ℝ)
    (hq : 0 < q) (hA : 0 < A) (hB : 0 < B) (hM : 0 < M)
    (hN : 0 < N) (hd : 0 < d) (hh : B * N / (A * M) = q ^ h) :
    (((d * M / B) * (A / d) * (B / d)) / Real.sqrt (A * B * M * N)) *
      q ^ (-|r| / 2) = d⁻¹ * q ^ (-h / 2 - |r| / 2) := by
  have hr : A * M / (B * N) = (q ^ h)⁻¹ := by rw [← hh, inv_div]
  rw [spectralScaleFactor A B M N d hA hB hM hN hd, hr, ← Real.rpow_neg hq.le,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le, mul_assoc, ← Real.rpow_add hq]
  congr 2
  ring

end

end FareyGoldbach.TwistedMoment1528

namespace FareyGoldbach.TwistedMoment1528

noncomputable section

/-! ## The finite height calculation -/

/-- Elementary fourth-moment envelope before the loss of the box. -/
def heightE (k : ℝ) : ℝ := (17 * k - 9) / 12

/-- The loss from leaving the longest and most balanced scales, as in (4.3). -/
def heightLoss (x y r : ℝ) : ℝ :=
  x / 6 + y + min x y / 4 + |r| / 2 - r / 4

def heightFourthMoment (a b r ρ : ℝ) : ℝ :=
  -(3 / 4) + a / 6 + b + max a b / 4 + r / 4 - |r| / 2 + ρ / 4

def heightAuxBudget (k : ℝ) : Fin 5 → ℝ :=
  ![(13 * k - 7) / 6, k - 1, 11 * k / 2 - 3, 4 * k - 5 / 2, 3 * k / 4 - 1 / 2]

def spectralNu : ℝ := 7 / 64

/-- The surviving dyadic boxes, with real exponents after the first Poisson step. -/
structure ResidualBox where
  k : ℝ
  x : ℝ
  y : ℝ
  r : ℝ
  dg : ℝ
  j : ℝ
  ts : ℝ

namespace ResidualBox

def a (B : ResidualBox) : ℝ := B.k - B.x
def b (B : ResidualBox) : ℝ := B.k - B.y
def a' (B : ResidualBox) : ℝ := B.a - B.dg
def b' (B : ResidualBox) : ℝ := B.b - B.dg
def h (B : ResidualBox) : ℝ := B.x - B.y + B.r
def cstar (B : ResidualBox) : ℝ := B.a' + B.b' - 1
def L (B : ResidualBox) : ℝ := heightLoss B.x B.y B.r
def t0 (B : ResidualBox) : ℝ := min (B.b' / 3) ((1 - 2 * B.a' + B.b') / 3)
def momentExponent (B : ResidualBox) : ℝ := -B.h / 2 - |B.r| / 2

def typeI0 (B : ResidualBox) : ℝ := B.j - B.a' + B.momentExponent
def typeI1 (B : ResidualBox) : ℝ :=
  B.j + B.t0 + B.a' / 2 - B.b' + B.h + B.momentExponent
def typeII0 (B : ResidualBox) : ℝ := (B.j - B.ts) / 2 + B.momentExponent
def typeII1 (B : ResidualBox) : ℝ :=
  B.j - B.ts / 2 - B.b' / 2 + B.momentExponent

/-- Exponent of the finite sum divided by A'B', including the large-Y factor. -/
def spectralFiniteExponent (B : ResidualBox) (rhs : ℝ) : ℝ := rhs / 4 + B.h / 4

def Fdens (B : ResidualBox) : ℝ :=
  B.spectralFiniteExponent (densityRhs B.a' B.b' B.j B.ts) + B.momentExponent

def Fdiag (B : ResidualBox) : ℝ :=
  B.spectralFiniteExponent (diagonalRhs B.a' B.b' B.j B.ts) + B.momentExponent

def Fcont (B : ResidualBox) : ℝ :=
  B.spectralFiniteExponent (continuousRhs B.a' B.b' B.j B.ts) + B.momentExponent

def spectralRow (B : ResidualBox) : Fin 5 → ℝ :=
  ![max B.typeI0 B.typeI1, max B.typeII0 B.typeII1, B.Fdens, B.Fdiag, B.Fcont]

end ResidualBox

/-- At excess loss margin the formulas are the exact envelopes with e replaced by e + margin. -/
def heightSpectralPaddedBudget (k margin : ℝ) : Fin 5 → ℝ :=
  ![(7 * k - 4) / 6 + 4 * (heightE k + margin),
    max ((5 * k / 3 - 1) / 2) ((7 * k - 4) / 6),
    (28 * k - 15) / 8 + 3 * margin / 2,
    (7 * k - 4) / 8 + spectralNu * k / 4 + 3 * (heightE k + margin) / 2,
    (7 * k - 4) / 8 + 3 * (heightE k + margin) / 2]

def heightSpectralBudget (k : ℝ) : Fin 5 → ℝ := heightSpectralPaddedBudget k 0

/-- The hypotheses for the surviving-box geometry, independent of the scale ts. -/
structure ResidualGeometryHyp (B : ResidualBox) (margin : ℝ) : Prop where
  lowerK : 9 / 17 ≤ B.k
  upperK : B.k ≤ 15 / 28
  x_nonneg : 0 ≤ B.x
  y_nonneg : 0 ≤ B.y
  gcd_nonneg : 0 ≤ B.dg
  ordered : 0 ≤ B.h
  loss : B.L ≤ heightE B.k + margin
  frequency_nonneg : 0 ≤ B.j
  frequency_le : B.j ≤ B.cstar + B.h

structure AdmissibleWithMargin (B : ResidualBox) (margin : ℝ) : Prop
    extends ResidualGeometryHyp B margin where
  lowerT : B.t0 ≤ B.ts
  upperT : B.ts ≤ B.b' / 2

abbrev Admissible (B : ResidualBox) : Prop := AdmissibleWithMargin B 0

theorem localThreshold {k a : ℝ} (_hk : 0 < k) (hlim : k < 4 / 7)
    (ha : 1 - k ≤ a) : k / 2 < 2 * a / 3 := by
  linarith

def localVaughanThreshold (a ρ : ℝ) : ℝ := 2 * a / 3 + ρ

theorem localVaughanThresholdBounds {k a ρ : ℝ} (hk : 0 < k) (hlim : k < 4 / 7)
    (ha : 1 - k ≤ a) (hρ : 0 < ρ) :
    k / 2 < localVaughanThreshold a ρ ∧ 2 * a / 3 < localVaughanThreshold a ρ := by
  unfold localVaughanThreshold
  exact ⟨by linarith only [localThreshold hk hlim ha, hρ], by linarith only [hρ]⟩

theorem heightENegIff (k : ℝ) : heightE k < 0 ↔ k < 9 / 17 := by
  unfold heightE
  constructor <;> intro h <;> linarith

theorem heightFourthMomentIdentity (a b k r ρ : ℝ) :
    heightFourthMoment a b r ρ =
      heightE k - heightLoss (k - a) (k - b) r + ρ / 4 := by
  unfold heightFourthMoment heightE heightLoss
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, min_eq_right (sub_le_sub_left hab k)]
    ring
  · rw [max_eq_left hab, min_eq_left (sub_le_sub_left hab k)]
    ring

theorem heightElementaryAux {a b k r ρ : ℝ} (ha : 1 - k ≤ a)
    (ha' : a ≤ k) (hb : b ≤ k) (hρ : 0 ≤ ρ) :
    -1 + a / 2 + 2 * b - (2 * a / 3 + ρ) + (r - |r|) / 2 ≤
      (13 * k - 7) / 6 ∧
    -1 + (a + b) / 2 + (r - |r|) / 2 ≤ k - 1 := by
  have h := le_abs_self r
  constructor <;> linarith

theorem heightLossGeometry {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ≤ 6 * heightLoss x y r ∧ y ≤ heightLoss x y r ∧
    |r| ≤ 4 * heightLoss x y r ∧ x - y + r ≤ 6 * heightLoss x y r := by
  have hmin : 0 ≤ min x y := le_min hx hy
  have hr := le_abs_self r
  have habs := abs_nonneg r
  unfold heightLoss
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem heightLossNonneg {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ heightLoss x y r := hy.trans (heightLossGeometry (r := r) hx hy).2.1

theorem elementaryRange {k : ℝ} (_hk : 0 < k) (hlim : k < 9 / 17) :
    ∃ ρ Δ : ℝ, 0 < ρ ∧ 0 < Δ ∧
      (∀ x y r : ℝ, 0 ≤ x → 0 ≤ y →
        heightFourthMoment (k - x) (k - y) r ρ ≤ -Δ) ∧
      (∀ i : Fin 5, heightAuxBudget k i ≤ -Δ) := by
  have hE := (heightENegIff k).mpr hlim
  let Δ : ℝ := min (-heightE k / 2) (1 / 4000)
  have hΔ : 0 < Δ := lt_min (by linarith) (by norm_num)
  have hΔE : Δ ≤ -heightE k / 2 := min_le_left _ _
  have hΔc : Δ ≤ 1 / 4000 := min_le_right _ _
  refine ⟨-2 * heightE k, Δ, by linarith, hΔ, ?_, ?_⟩
  · intro x y r hx hy
    rw [heightFourthMomentIdentity (k - x) (k - y) k]
    rw [show k - (k - x) = x by ring, show k - (k - y) = y by ring]
    linarith [heightLossNonneg (r := r) hx hy]
  · intro i
    fin_cases i <;> norm_num [heightAuxBudget] <;> linarith

/-- The two affine inequalities in (S.4), before using the loss budget. -/
theorem residualThresholdAffine {B : ResidualBox} (hj : B.j ≤ B.cstar + B.h) :
    min (1 - 5 * B.k / 3 + 5 * (B.y + B.dg) / 3 - B.r)
      ((4 - 7 * B.k) / 3 + 2 * B.x / 3 + 5 * B.y / 3 + 7 * B.dg / 3 - B.r)
      ≤ B.t0 - B.j := by
  apply (le_sub_iff_add_le).2
  unfold ResidualBox.t0
  apply le_min
  · have h := min_le_left (1 - 5 * B.k / 3 + 5 * (B.y + B.dg) / 3 - B.r)
      ((4 - 7 * B.k) / 3 + 2 * B.x / 3 + 5 * B.y / 3 + 7 * B.dg / 3 - B.r)
    dsimp only [ResidualBox.cstar, ResidualBox.a', ResidualBox.b', ResidualBox.a,
      ResidualBox.b, ResidualBox.h] at *
    linarith only [h, hj]
  · have h := min_le_right (1 - 5 * B.k / 3 + 5 * (B.y + B.dg) / 3 - B.r)
      ((4 - 7 * B.k) / 3 + 2 * B.x / 3 + 5 * B.y / 3 + 7 * B.dg / 3 - B.r)
    dsimp only [ResidualBox.cstar, ResidualBox.a', ResidualBox.b', ResidualBox.a,
      ResidualBox.b, ResidualBox.h] at *
    linarith only [h, hj]

theorem residualGeometryWithMargin {B : ResidualBox} {margin : ℝ}
    (H : ResidualGeometryHyp B margin) (hmargin : margin ≤ 1 / 336) :
    B.x ≤ 6 * B.L ∧ B.y ≤ B.L ∧ |B.r| ≤ 4 * B.L ∧ B.h ≤ 6 * B.L ∧
    1 / 2 ≤ B.b ∧ max (1 / 2 - B.b') 0 ≤ B.dg ∧
    1 / 7 - 6 * margin ≤ B.a' - B.b' / 2 ∧ 1 / 21 - 4 * margin ≤ B.t0 - B.j := by
  have ⟨hx, hy, hr, hh⟩ := heightLossGeometry (r := B.r) H.x_nonneg H.y_nonneg
  change B.x ≤ 6 * B.L at hx
  change B.y ≤ B.L at hy
  change |B.r| ≤ 4 * B.L at hr
  change B.h ≤ 6 * B.L at hh
  have hbx : 1 / 2 ≤ B.b := by
    unfold ResidualBox.b
    linarith only [hy, H.loss, H.upperK, hmargin, show heightE B.k = (17 * B.k - 9) / 12 from rfl]
  have hpos : max (1 / 2 - B.b') 0 ≤ B.dg := by
    apply max_le _ H.gcd_nonneg
    unfold ResidualBox.b'
    linarith only [hbx]
  have hbr : B.b' ≤ B.k := by
    unfold ResidualBox.b' ResidualBox.b
    linarith only [H.y_nonneg, H.gcd_nonneg]
  have ha : 1 / 7 - 6 * margin ≤ B.a' - B.b' / 2 := by
    have hfj := H.frequency_le
    unfold ResidualBox.cstar at hfj
    linarith only [H.frequency_nonneg, hfj, hbr, hh, H.loss, H.upperK,
      show heightE B.k = (17 * B.k - 9) / 12 from rfl]
  have ht : 1 / 21 - 4 * margin ≤ B.t0 - B.j := by
    have hr' := le_abs_self B.r
    apply le_trans _ (residualThresholdAffine H.frequency_le)
    apply le_min <;>
      linarith only [hr', hr, H.loss, H.upperK, H.x_nonneg, H.y_nonneg, H.gcd_nonneg,
        show heightE B.k = (17 * B.k - 9) / 12 from rfl]
  exact ⟨hx, hy, hr, hh, hbx, hpos, ha, ht⟩

theorem residualGeometry {B : ResidualBox} (H : ResidualGeometryHyp B 0) :
    B.x ≤ 6 * B.L ∧ B.y ≤ B.L ∧ |B.r| ≤ 4 * B.L ∧ B.h ≤ 6 * B.L ∧
    1 / 2 ≤ B.b ∧ max (1 / 2 - B.b') 0 ≤ B.dg ∧
    1 / 7 ≤ B.a' - B.b' / 2 ∧ 1 / 21 ≤ B.t0 - B.j := by
  simpa using residualGeometryWithMargin H (by norm_num)

theorem residualGapMargin :
    (1 / 21 : ℝ) - 5 / 112 = 1 / 336 ∧ (5 / 112 : ℝ) < 1 / 21 := by
  norm_num

theorem residualClearance {B : ResidualBox} (H : ResidualGeometryHyp B 0) :
    (5 / 112 : ℝ) < B.t0 - B.j :=
  residualGapMargin.2.trans_le (residualGeometry H).2.2.2.2.2.2.2

/-- Restoring S.3 leaves d⁻¹ outside the q-exponent. -/
theorem spectralMomentNormalization (B : ResidualBox) (rhs : ℝ) :
    B.spectralFiniteExponent rhs + B.momentExponent = rhs / 4 - B.h / 4 - |B.r| / 2 := by
  unfold ResidualBox.spectralFiniteExponent ResidualBox.momentExponent
  ring

theorem spectralMomentFactor (q d rhs h r : ℝ) (hq : 0 < q) :
    q ^ (rhs / 4 + h / 4) * (d⁻¹ * q ^ (-h / 2 - |r| / 2)) =
      d⁻¹ * q ^ (rhs / 4 - h / 4 - |r| / 2) := by
  rw [← mul_left_comm, ← Real.rpow_add hq]
  congr 2
  ring


private theorem frequencyPositivePart {B : ResidualBox} {margin : ℝ}
    (H : ResidualGeometryHyp B margin) :
    max (B.cstar - B.j) 0 ≤ B.cstar + B.h - B.j := by
  apply max_le
  · linarith only [H.ordered]
  · linarith only [H.frequency_le]

private theorem shortPositivePart {B : ResidualBox} {margin : ℝ}
    (H : AdmissibleWithMargin B margin) :
    max (1 / 2 - 2 * B.ts) 0 ≤ max (1 / 2 - B.b') 0 + B.b' - 2 * B.ts := by
  apply max_le
  · linarith only [le_max_left (1 / 2 - B.b') (0 : ℝ)]
  · linarith only [H.upperT, le_max_right (1 / 2 - B.b') (0 : ℝ)]

/-- Keep the endpoint deficits in both j and ts. They control equality in (S.13). -/
theorem densityEndpointDeficit {B : ResidualBox} {margin : ℝ}
    (H : AdmissibleWithMargin B margin) (hmargin : margin ≤ 1 / 336) :
    B.Fdens + (89 / 128) * (B.cstar + B.h - B.j) + (B.b' / 2 - B.ts) / 4 ≤
      (11 * B.k - 6) / 8 + B.x / 4 - 13 * B.y / 8 +
        (B.r - |B.r|) / 2 - 9 * B.dg / 8 := by
  have hpartG := (residualGeometryWithMargin H.toResidualGeometryHyp hmargin).2.2.2.2.2.1
  have hpartJ := frequencyPositivePart H.toResidualGeometryHyp
  have hpartT := shortPositivePart H
  unfold ResidualBox.Fdens ResidualBox.spectralFiniteExponent ResidualBox.momentExponent
    densityRhs
  dsimp only [ResidualBox.cstar, ResidualBox.a', ResidualBox.b', ResidualBox.a,
    ResidualBox.b, ResidualBox.h] at *
  linarith only [hpartG, hpartJ, hpartT]

/-- Direct substitution of h = x - y + r gives stronger bounds for these two rows. -/
theorem tighterSpectralRows {B : ResidualBox} {margin : ℝ}
    (H : AdmissibleWithMargin B margin) (hmargin : margin ≤ 1 / 336) :
    B.Fdiag ≤ (7 * B.k - 4) / 8 + spectralNu * B.k / 4 ∧
    B.Fcont ≤ (7 * B.k - 4) / 8 := by
  obtain ⟨_, _, _, _, _, hpartG, hab, ht⟩ :=
    residualGeometryWithMargin H.toResidualGeometryHyp hmargin
  have hpartJ := frequencyPositivePart H.toResidualGeometryHyp
  have hpartT := shortPositivePart H
  have hj := H.frequency_le
  have hj0 := H.frequency_nonneg
  have hts := H.upperT
  have hy := H.y_nonneg
  have hdg := H.gcd_nonneg
  have hr := le_abs_self B.r
  have hr0 := abs_nonneg B.r
  have hb : 0 ≤ B.b' / 2 := by linarith only [hj0, hts, H.lowerT, ht, hmargin]
  constructor
  · have he : max (B.ts - B.j) 0 ≤ B.b' / 2 :=
      max_le (by linarith only [hts, hj0]) hb
    unfold ResidualBox.Fdiag ResidualBox.spectralFiniteExponent ResidualBox.momentExponent
      diagonalRhs spectralNu
    dsimp only [ResidualBox.cstar, ResidualBox.a', ResidualBox.b', ResidualBox.a,
      ResidualBox.b, ResidualBox.h] at *
    linarith only [hpartG, hpartJ, hpartT, hj, hts, he, hy, hdg, hr, hr0]
  · have he : max (B.b' - B.a' - B.ts) 0 ≤ B.b' / 2 - B.ts :=
      max_le (by linarith only [hab, hmargin]) (by linarith only [hts])
    unfold ResidualBox.Fcont ResidualBox.spectralFiniteExponent ResidualBox.momentExponent
      continuousRhs
    dsimp only [ResidualBox.cstar, ResidualBox.a', ResidualBox.b', ResidualBox.a,
      ResidualBox.b, ResidualBox.h] at *
    linarith only [hj, hts, he, hy, hdg, hr, hr0]

theorem typeIRowBound {B : ResidualBox} {margin : ℝ} (H : ResidualGeometryHyp B margin) :
    max B.typeI0 B.typeI1 ≤ (7 * B.k - 4) / 6 + 4 * (heightE B.k + margin) := by
  have hG := heightLossGeometry (r := B.r) H.x_nonneg H.y_nonneg
  have hH : B.h ≤ 6 * B.L := hG.2.2.2
  have hJ := H.frequency_le
  have hT : B.t0 ≤ (1 - 2 * B.a' + B.b') / 3 := min_le_right _ _
  have hy := H.y_nonneg
  have hD := H.gcd_nonneg
  have hO := H.ordered
  have hK := H.lowerK
  have hL := H.loss
  have hr := le_abs_self B.r
  have hr0 := abs_nonneg B.r
  have hnonneg : 0 ≤ heightE B.k + margin :=
    (heightLossNonneg (r := B.r) H.x_nonneg H.y_nonneg).trans hL
  have hcomb : 2 * B.x / 3 + (3 * B.r - |B.r|) / 2 ≤ 4 * B.L := by
    have hmin : 0 ≤ min B.x B.y := le_min H.x_nonneg hy
    unfold ResidualBox.L heightLoss
    linarith only [hmin, hr, hy]
  apply max_le
  · unfold ResidualBox.typeI0 ResidualBox.momentExponent
    dsimp only [ResidualBox.cstar, ResidualBox.a', ResidualBox.b', ResidualBox.a,
      ResidualBox.b] at *
    linarith only [hH, hL, hJ, hD, hy, hr0, hK, hnonneg]
  · unfold ResidualBox.typeI1 ResidualBox.momentExponent
    dsimp only [ResidualBox.cstar, ResidualBox.a', ResidualBox.b', ResidualBox.a,
      ResidualBox.b, ResidualBox.h] at *
    linarith only [hJ, hT, hy, hD, hL, hcomb]

theorem typeIIRowBound {B : ResidualBox} {margin : ℝ}
    (H : AdmissibleWithMargin B margin) (hmargin : margin ≤ 1 / 336) :
    max B.typeII0 B.typeII1 ≤ max ((5 * B.k / 3 - 1) / 2) ((7 * B.k - 4) / 6) := by
  have hH : B.h ≤ 6 * B.L :=
    (heightLossGeometry (r := B.r) H.x_nonneg H.y_nonneg).2.2.2
  have ha : B.a' ≤ B.k := by
    unfold ResidualBox.a' ResidualBox.a
    linarith only [H.x_nonneg, H.gcd_nonneg]
  have hb : B.b' ≤ B.k := by
    unfold ResidualBox.b' ResidualBox.b
    linarith only [H.y_nonneg, H.gcd_nonneg]
  have hh : B.a' + B.h ≤ 1 := by
    linarith only [ha, hH, H.loss, H.upperK, hmargin,
      show heightE B.k = (17 * B.k - 9) / 12 from rfl]
  have hτ : (B.cstar - B.t0) / 2 ≤
      max ((5 * B.k / 3 - 1) / 2) ((7 * B.k - 4) / 6) := by
    unfold ResidualBox.t0 ResidualBox.cstar
    rcases le_total (B.b' / 3) ((1 - 2 * B.a' + B.b') / 3) with h | h
    · rw [min_eq_left h]
      linarith only [ha, hb, le_max_left ((5 * B.k / 3 - 1) / 2) ((7 * B.k - 4) / 6)]
    · rw [min_eq_right h]
      linarith only [ha, hb, le_max_right ((5 * B.k / 3 - 1) / 2) ((7 * B.k - 4) / 6)]
  have hJ := H.frequency_le
  have hT := H.lowerT
  have hR := abs_nonneg B.r
  apply max_le
  · unfold ResidualBox.typeII0 ResidualBox.momentExponent
    linarith only [hτ, hJ, hT, hR]
  · unfold ResidualBox.typeII1 ResidualBox.momentExponent
    unfold ResidualBox.cstar at hτ hJ
    linarith only [hτ, hJ, hT, hR, hh]

/-- The five moment-normalized rows, with the separate residual-box loss margin. -/
theorem spectralRowBoundsWithMargin {B : ResidualBox} {margin : ℝ}
    (hmargin0 : 0 ≤ margin) (hmargin : margin ≤ 1 / 336) (H : AdmissibleWithMargin B margin) :
    ∀ i : Fin 5, B.spectralRow i ≤ heightSpectralPaddedBudget B.k margin i := by
  have hI := typeIRowBound H.toResidualGeometryHyp
  have hII := typeIIRowBound H hmargin
  have hD := densityEndpointDeficit H hmargin
  have ⟨hDiag, hCont⟩ := tighterSpectralRows H hmargin
  have hX : B.x ≤ 6 * B.L := (heightLossGeometry (r := B.r) H.x_nonneg H.y_nonneg).1
  have he : 0 ≤ heightE B.k := by unfold heightE; linarith only [H.lowerK]
  have hd : 0 ≤ B.dg := H.gcd_nonneg
  have hj := H.frequency_le
  have ht := H.upperT
  have hy := H.y_nonneg
  have hr := le_abs_self B.r
  have hL := H.loss
  intro i
  fin_cases i
  · exact hI
  · exact hII
  · change B.Fdens ≤ (28 * B.k - 15) / 8 + 3 * margin / 2
    linarith only [hD, hX, hL, hd, hj, ht, hy, hr,
      show heightE B.k = (17 * B.k - 9) / 12 from rfl]
  · change B.Fdiag ≤ (7 * B.k - 4) / 8 + spectralNu * B.k / 4 +
        3 * (heightE B.k + margin) / 2
    linarith only [hDiag, he, hmargin0]
  · change B.Fcont ≤ (7 * B.k - 4) / 8 + 3 * (heightE B.k + margin) / 2
    linarith only [hCont, he, hmargin0]

theorem spectralRowBounds {B : ResidualBox} (H : Admissible B) :
    ∀ i : Fin 5, B.spectralRow i ≤ heightSpectralBudget B.k i :=
  spectralRowBoundsWithMargin (by norm_num) (by norm_num) H

theorem marginStability {B : ResidualBox} {margin : ℝ}
    (hmargin0 : 0 ≤ margin) (hmargin : margin ≤ 1 / 336) (H : AdmissibleWithMargin B margin) :
    1 / 21 - 4 * margin ≤ B.t0 - B.j ∧
    1 / 7 - 6 * margin ≤ B.a' - B.b' / 2 ∧
    (∀ i : Fin 5, B.spectralRow i ≤ heightSpectralPaddedBudget B.k margin i) := by
  obtain ⟨_, _, _, _, _, _, ha, ht⟩ := residualGeometryWithMargin H.toResidualGeometryHyp hmargin
  exact ⟨ht, ha, spectralRowBoundsWithMargin hmargin0 hmargin H⟩

theorem heightEndpoint :
    heightE (15 / 28) = 1 / 112 ∧
    heightSpectralBudget (15 / 28) = ![-1 / 168, -1 / 24, 0, -23 / 7168, -1 / 56] ∧
    (7 * (15 / 28 : ℝ) - 4) / 8 + spectralNu * (15 / 28) / 4 = -119 / 7168 ∧
    (7 * (15 / 28 : ℝ) - 4) / 8 = -1 / 32 ∧
    heightAuxBudget (15 / 28) = ![-1 / 168, -13 / 28, -3 / 56, -5 / 14, -11 / 112] := by
  refine ⟨by norm_num [heightE], ?_, by norm_num [spectralNu], by norm_num, ?_⟩
  · funext i
    fin_cases i <;> norm_num [heightSpectralBudget, heightSpectralPaddedBudget, heightE,
      spectralNu, max_def]
  · funext i
    fin_cases i <;> norm_num [heightAuxBudget]

theorem heightStrictSlack {k : ℝ} (_hlo : 9 / 17 ≤ k) (hhi : k < 15 / 28) :
    ∃ Δ : ℝ, 0 < Δ ∧
      (∀ i : Fin 5, heightSpectralBudget k i ≤ -Δ) ∧
      (∀ i : Fin 5, heightAuxBudget k i ≤ -Δ) := by
  let Δ : ℝ := min (1 / 4000) ((15 / 28 - k) / 2)
  have hΔ : 0 < Δ := lt_min (by norm_num) (by linarith)
  have hΔc : Δ ≤ 1 / 4000 := min_le_left _ _
  have hΔk : Δ ≤ (15 / 28 - k) / 2 := min_le_right _ _
  refine ⟨Δ, hΔ, ?_, ?_⟩
  · intro i
    fin_cases i
    · change (7 * k - 4) / 6 + 4 * (heightE k + 0) ≤ -Δ
      unfold heightE
      linarith only [hhi, hΔc]
    · change max ((5 * k / 3 - 1) / 2) ((7 * k - 4) / 6) ≤ -Δ
      apply max_le <;> linarith only [hhi, hΔc]
    · change (28 * k - 15) / 8 + 3 * 0 / 2 ≤ -Δ
      linarith only [hhi, hΔk]
    · change (7 * k - 4) / 8 + spectralNu * k / 4 +
        3 * (heightE k + 0) / 2 ≤ -Δ
      unfold spectralNu heightE
      linarith only [hhi, hΔc]
    · change (7 * k - 4) / 8 + 3 * (heightE k + 0) / 2 ≤ -Δ
      unfold heightE
      linarith only [hhi, hΔc]
  · intro i
    fin_cases i <;> norm_num [heightAuxBudget] <;> linarith

theorem heightSpectralPaddingCost {k margin : ℝ} (hmargin : 0 ≤ margin) :
    ∀ i : Fin 5, heightSpectralPaddedBudget k margin i ≤ heightSpectralBudget k i + 4 * margin := by
  intro i
  fin_cases i <;> norm_num [heightSpectralBudget, heightSpectralPaddedBudget] <;> linarith

theorem heightStableSlack {k : ℝ} (hlo : 9 / 17 ≤ k) (hhi : k < 15 / 28) :
    ∃ margin₀ Δ : ℝ, 0 < margin₀ ∧ margin₀ ≤ 1 / 336 ∧ 0 < Δ ∧
      (∀ margin : ℝ, 0 ≤ margin → margin ≤ margin₀ →
        ∀ i : Fin 5, heightSpectralPaddedBudget k margin i ≤ -Δ) ∧
      (∀ i : Fin 5, heightAuxBudget k i ≤ -Δ) := by
  obtain ⟨δ, hδ, hS, hA⟩ := heightStrictSlack hlo hhi
  let margin₀ : ℝ := min (1 / 336) (δ / 8)
  have hmargin₀ : 0 < margin₀ := lt_min (by norm_num) (by linarith)
  have hmargin₁ : margin₀ ≤ 1 / 336 := min_le_left _ _
  have hmargin₂ : margin₀ ≤ δ / 8 := min_le_right _ _
  refine ⟨margin₀, δ / 2, hmargin₀, hmargin₁, by linarith, ?_, ?_⟩
  · intro margin hmargin hl i
    linarith only [heightSpectralPaddingCost (k := k) hmargin i, hS i, hl, hmargin₂]
  · intro i
    linarith only [hA i, hδ]

/-- A padding penalty of 2χ on four times the spectral exponent consumes χ/2 of the saving. -/
theorem heightStableSlackWithFrequencyPadding {k : ℝ} (hlo : 9 / 17 ≤ k)
    (hhi : k < 15 / 28) :
    ∃ margin₀ χ₀ Δ : ℝ, 0 < margin₀ ∧ margin₀ ≤ 1 / 336 ∧ 0 < χ₀ ∧ 0 < Δ ∧
      (∀ margin χ : ℝ, 0 ≤ margin → margin ≤ margin₀ → 0 ≤ χ → χ ≤ χ₀ →
        ∀ i : Fin 5, heightSpectralPaddedBudget k margin i + χ / 2 ≤ -Δ) ∧
      (∀ i : Fin 5, heightAuxBudget k i ≤ -Δ) := by
  obtain ⟨margin₀, δ, hm, hml, hδ, hS, hA⟩ := heightStableSlack hlo hhi
  refine ⟨margin₀, δ, δ / 2, hm, hml, hδ, by linarith, ?_, ?_⟩
  · intro margin χ hm' hml' _ hχ i
    linarith only [hS margin hm' hml' i, hχ]
  · intro i
    linarith only [hA i, hδ]

theorem criticalBlockCoordinates {B : ResidualBox} (H : Admissible B)
    (hk : B.k = 15 / 28) :
    B.Fdens = 0 ↔
      B.x = 3 / 56 ∧ B.y = 0 ∧ B.r = 0 ∧ B.dg = 0 ∧ B.j = 1 / 14 ∧ B.ts = 15 / 56 := by
  constructor
  · intro hF
    have he : heightE B.k = 1 / 112 := by rw [hk]; norm_num [heightE]
    have hD := densityEndpointDeficit H (by norm_num)
    have hX := (residualGeometry H.toResidualGeometryHyp).1
    have hL := H.loss
    have hr := le_abs_self B.r
    have hnr := neg_le_abs B.r
    have hy := H.y_nonneg
    have hg := H.gcd_nonneg
    have hJ := H.frequency_le
    have hT := H.upperT
    have hx' : B.x ≤ 3 / 56 := by linarith only [hX, hL, he]
    have hx : B.x = 3 / 56 := by
      linarith only [hD, hk, hF, hx', hr, hy, hg, hJ, hT]
    have hy' : B.y = 0 := by linarith only [hD, hk, hF, hx, hr, hy, hg, hJ, hT]
    have hg' : B.dg = 0 := by linarith only [hD, hk, hF, hx, hr, hy, hg, hJ, hT]
    have hmin : 0 ≤ min B.x B.y := le_min H.x_nonneg hy
    have hR : B.r = 0 := by
      unfold ResidualBox.L heightLoss at hL
      linarith only [hL, he, hx, hy', hmin, hr, hnr]
    have hJe : B.j = B.cstar + B.h := by
      linarith only [hD, hk, hF, hx, hr, hy, hg, hJ, hT]
    have hTe : B.ts = B.b' / 2 := by
      linarith only [hD, hk, hF, hx, hr, hy, hg, hJ, hT]
    have hj' : B.j = 1 / 14 := by
      rw [hJe]
      norm_num [ResidualBox.cstar, ResidualBox.a', ResidualBox.b', ResidualBox.a,
        ResidualBox.b, ResidualBox.h, hk, hx, hy', hg', hR]
    have ht' : B.ts = 15 / 56 := by
      rw [hTe]
      norm_num [ResidualBox.b', ResidualBox.b, hk, hy', hg']
    exact ⟨hx, hy', hR, hg', hj', ht'⟩
  · rintro ⟨hx, hy, hr, hg, hj, ht⟩
    norm_num [ResidualBox.Fdens, ResidualBox.spectralFiniteExponent, densityRhs,
      ResidualBox.momentExponent, ResidualBox.a', ResidualBox.b', ResidualBox.a, ResidualBox.b,
      ResidualBox.h, hk, hx, hy, hr, hg, hj, ht, max_def]

theorem criticalBlock {B : ResidualBox} (H : Admissible B) (hk : B.k = 15 / 28) :
    B.Fdens = 0 ↔
      B.a = 27 / 56 ∧ B.b = 15 / 28 ∧ B.r = 0 ∧ B.j = 1 / 14 ∧
        B.ts = B.b' / 2 ∧ B.ts = 15 / 56 := by
  rw [criticalBlockCoordinates H hk]
  constructor
  · rintro ⟨hx, hy, hr, hg, hj, ht⟩
    norm_num [ResidualBox.a, ResidualBox.b, ResidualBox.b', hk, hx, hy, hr, hg, hj, ht]
  · rintro ⟨ha, hb, hr, hj, hT, ht⟩
    refine ⟨?_, ?_, hr, ?_, hj, ht⟩
    · unfold ResidualBox.a at ha
      linarith only [hk, ha]
    · unfold ResidualBox.b at hb
      linarith only [hk, hb]
    · unfold ResidualBox.b' at hT
      linarith only [hb, ht, hT]

theorem criticalBlockNativeGap {B : ResidualBox} (H : Admissible B) (hk : B.k = 15 / 28)
    (hF : B.Fdens = 0) :
    B.cstar = 1 / 56 ∧ B.h = 3 / 56 ∧ B.j - B.cstar = 3 / 56 := by
  obtain ⟨hx, hy, hr, hg, hj, _⟩ := (criticalBlockCoordinates H hk).mp hF
  norm_num [ResidualBox.cstar, ResidualBox.h, ResidualBox.a', ResidualBox.b',
    ResidualBox.a, ResidualBox.b, hk, hx, hy, hr, hg, hj]

end
end FareyGoldbach.TwistedMoment1528

namespace FareyGoldbach.TwistedMoment1528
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

end
end Analysis
end FareyGoldbach.TwistedMoment1528

namespace FareyGoldbach.TwistedMoment1528
namespace Analysis

noncomputable section

/-- The lengths and profiles on the two sides may be chosen independently. -/
structure Mollifier where
  cutoff : ℕ → ℝ
  profile : ℝ → ℂ

def Mollifier.Admissible (M : Mollifier) (k : ℝ) : Prop :=
  (∀ᶠ q : ℕ in atTop, 2 ≤ M.cutoff q ∧ M.cutoff q ≤ (q : ℝ)^k) ∧
  ContDiff ℝ ∞ M.profile

def supportAt (M : Mollifier) (q : ℕ) : Finset ℕ := Finset.Icc 1 ⌊M.cutoff q⌋₊

def coefficient (M : Mollifier) (q n : ℕ) : ℂ :=
  if n ∈ supportAt M q then
    (ArithmeticFunction.moebius n : ℂ) *
      M.profile (Real.log (M.cutoff q / n) / Real.log (M.cutoff q))
  else 0

def mollifierValue (M : Mollifier) (q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ supportAt M q, coefficient M q n * χ (n : ZMod q) / (Real.sqrt n : ℂ)

def lValue (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ := by
  by_cases hq : q = 0
  · exact 0
  · letI : NeZero q := ⟨hq⟩
    exact χ.LFunction s

def parityFamily (q : ℕ) (p : Fin 2) : Finset (DirichletCharacter ℂ q) :=
  FareyGoldbach.DirichletRatios.primitiveParity q p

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

def linearMollifier (k : ℝ) : Mollifier :=
  ⟨fun q => (q : ℝ)^k, fun u => (u : ℂ)⟩

end
end Analysis
end FareyGoldbach.TwistedMoment1528

namespace FareyGoldbach.TwistedMoment1528

def rationalCentralExponents (k ρ : ℚ) : Fin 6 → ℚ :=
  ![(29*k-15)/12+ρ/4, (23*k-12)/6-ρ, 3*k-2, 11*k/2-3,
    4*k-5/2, 3*k/4-1/2]

def rationalHeightAux (k : ℚ) : Fin 5 → ℚ :=
  ![(13*k-7)/6, k-1, 11*k/2-3, 4*k-5/2, 3*k/4-1/2]

def rationalHeightSpectral (k : ℚ) : Fin 5 → ℚ :=
  let e := (17*k-9)/12
  ![(7*k-4)/6+4*e, max ((5*k/3-1)/2) ((7*k-4)/6), (28*k-15)/8,
    (7*k-4)/8+(7/64)*k/4+3*e/2, (7*k-4)/8+3*e/2]

theorem rationalCentralExponents_cast (k ρ : ℚ) (i : Fin 6) :
    (rationalCentralExponents k ρ i : ℝ) = centralExponents k ρ i := by
  fin_cases i <;> push_cast <;> norm_num [rationalCentralExponents, centralExponents]

theorem rationalHeightAux_cast (k : ℚ) (i : Fin 5) :
    (rationalHeightAux k i : ℝ) = heightAuxBudget k i := by
  fin_cases i <;> norm_num [rationalHeightAux, heightAuxBudget]

theorem rationalHeightSpectral_cast (k : ℚ) (i : Fin 5) :
    (rationalHeightSpectral k i : ℝ) = heightSpectralBudget k i := by
  fin_cases i <;>
    norm_num [rationalHeightSpectral, heightSpectralBudget, heightSpectralPaddedBudget, heightE,
      spectralNu]

end FareyGoldbach.TwistedMoment1528

namespace FareyGoldbach.TwistedMoment1528
namespace Analysis

noncomputable section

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

def centralError (p : Fin 2) (M₁ M₂ : Mollifier) (q : ℕ) : ℂ :=
  moment p M₁ M₂ q 0 - combinedMainTerm p M₁ M₂ q 0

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

end
end Analysis
end FareyGoldbach.TwistedMoment1528

namespace FareyGoldbach.TwistedMoment1528
namespace Analysis

noncomputable section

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
  integratedAbsolute : PrimeBound (envelopeMainIntegral p M₁ M₂ K τ)
    (fun q => (ell q)^4)

def EnvelopeIntegrable (p : Fin 2) (M₁ M₂ : Mollifier) (K : ℕ) (τ : ℕ → ℝ) : Prop :=
  ∀ᶠ q in OddPrimeAtTop,
    Integrable (fun t => scaledEnvelope K (τ q) t * ‖moment p M₁ M₂ q t‖)

private theorem envelopeSelfBound {ϑ : ℝ → ℝ} {D K : ℕ} {p : Fin 2} {M : Mollifier} {τ : ℕ → ℝ}
    (ht : WindowTransferSpec ϑ D) (hK : 0 < K) (hτ : ∀ q, 0 < τ q)
    (hm : MainTermKernelSpec p M M K τ) (hi : EnvelopeIntegrable p M M K τ)
    (hPower : PowerSaving (heightError p M M (fun _ u => envelope K u) τ)) :
    PrimeBound (envelopeIntegral p M M K τ) (fun q => (ell q)^4) := by
  rcases powerSaving_logSaving hPower 1 one_pos with ⟨E,hE,herr⟩
  rcases hm.integratedAbsolute with ⟨C,hC,hmain⟩
  refine ⟨E+C, by positivity, ?_⟩
  filter_upwards [herr,hmain,hi,hm.integrableComplex,hm.integrableAbsolute,eventually_ell_one]
    with q herr hmain hi hci hai hlog
  let weight := scaledEnvelope K (τ q)
  let A : ℝ → ℂ := fun t => (weight t : ℂ) * moment p M M q t
  let B : ℝ → ℂ := fun t => (weight t : ℂ) * combinedMainTerm p M M q t
  have nonnegW := scaledEnvelope_nonneg ht hK (hτ q)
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
    rw [scaledEnvelope_eq ht hK]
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
    {τ : ℕ → ℝ} (ht : WindowTransferSpec ϑ D) (hK : 0 < K) (hτ : ∀ q, 0 < τ q)
    (hm₁ : MainTermKernelSpec p M₁ M₁ K τ) (hm₂ : MainTermKernelSpec p M₂ M₂ K τ)
    (hi₁ : EnvelopeIntegrable p M₁ M₁ K τ) (hi₂ : EnvelopeIntegrable p M₂ M₂ K τ)
    (hi₁₂ : EnvelopeIntegrable p M₁ M₂ K τ)
    (he₁ : PowerSaving (heightError p M₁ M₁ (fun _ u => envelope K u) τ))
    (he₂ : PowerSaving (heightError p M₂ M₂ (fun _ u => envelope K u) τ)) :
    PrimeBound (envelopeIntegral p M₁ M₂ K τ) (fun q => (ell q)^4) := by
  rcases envelopeSelfBound ht hK hτ hm₁ hi₁ he₁ with ⟨C₁,hC₁,h₁⟩
  rcases envelopeSelfBound ht hK hτ hm₂ hi₂ he₂ with ⟨C₂,hC₂,h₂⟩
  refine ⟨(C₁+C₂)/2, by positivity, ?_⟩
  filter_upwards [h₁,h₂,hi₁,hi₂,hi₁₂] with q h₁ h₂ hi₁ hi₂ hi₁₂
  have hW := scaledEnvelope_nonneg ht hK (hτ q)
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

end
end Analysis
end FareyGoldbach.TwistedMoment1528

namespace FareyGoldbach.TwistedMoment1528
namespace Analysis

noncomputable section

def mellinWeight (q : ℕ) (p : Fin 2) (z t : ℂ) (η y : ℝ) (reflected : Bool) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    ∫ v : ℝ,
      let s : ℂ := (η : ℂ) + v * Complex.I
      let w := if reflected then -z else z
      let conductor := if reflected then ((q : ℂ) / Real.pi)^(-2*z) else 1
      conductor * Complex.exp (s^2) * (1 - s^2/z^2) *
        Complex.Gamma (gammaDirect p.val 1 w t s) *
        Complex.Gamma (gammaDirect p.val (-1) w t s) /
        (Complex.Gamma (gammaDenominator p.val 1 z t) *
          Complex.Gamma (gammaDenominator p.val (-1) z t)) * (y : ℂ)^(-s) / s

def afeSeries (q : ℕ) (p : Fin 2) (χ : DirichletCharacter ℂ q) (z : ℂ)
    (t η : ℝ) (reflected : Bool) : ℂ :=
  let w := if reflected then -z else z
  ∑' m : ℕ, ∑' n : ℕ,
    χ ((m + 1 : ℕ) : ZMod q) * star (χ ((n + 1 : ℕ) : ZMod q)) *
      mellinWeight q p z t η (Real.pi * (m+1) * (n+1) / q) reflected /
      (((m+1 : ℕ) : ℂ)^(1/2+w+(t : ℂ)*Complex.I) *
        ((n+1 : ℕ) : ℂ)^(1/2+w-(t : ℂ)*Complex.I))

structure ProductAFESpec : Prop where
  identity : ∀ (q : ℕ) (p : Fin 2) (χ : DirichletCharacter ℂ q),
    q.Prime → 5 ≤ q → χ ∈ parityFamily q p → ∀ (z : ℂ) (t η : ℝ),
    ‖z‖ = 1 / ell q → 0 < η → η < 1/8 →
      lValue q χ (1/2+z+t*Complex.I) * lValue q (star χ) (1/2+z-t*Complex.I) =
        afeSeries q p χ z t η false + afeSeries q p χ z t η true
  holomorphic : ∀ (q : ℕ) (p : Fin 2) (z : ℂ) (η y : ℝ) (reflected : Bool),
    q.Prime → 0 < η → η < 1/8 → 2/η ≤ ell q → ‖z‖ = 1/ell q → 0 < y →
      DifferentiableOn ℂ (fun t => mellinWeight q p z t η y reflected)
        {t : ℂ | |t.im| < H η + η/8}
  profileBounds : ∀ (η σ : ℝ) (j : ℕ), 0 < η → η < 1/8 → η ≤ σ →
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℕ, ∀ (q : ℕ) (p : Fin 2) (z t : ℂ)
      (y : ℝ) (reflected : Bool),
      q.Prime → 2/η ≤ ell q → ‖z‖ = 1/ell q → |t.im| ≤ H η → 0 < y →
      y^j * ‖iteratedDeriv j (fun v => mellinWeight q p z t σ v reflected) y‖ ≤
        C * (ell q)^2 * (1+|t.re|)^A * (((1+|t.re|)/y)^σ)
  lGrowth : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ),
    q.Prime → χ.IsPrimitive → 1/4 ≤ s.re → s.re ≤ 3/4 →
      ‖lValue q χ s‖ ≤ C * q * (1+|s.im|)

def poissonCoefficient (F : ℂ → ℝ → ℂ) (t : ℂ) (g : ℤ) : ℂ :=
  ∫ x : ℝ, F t x * Complex.exp (-2 * Real.pi * Complex.I * (g : ℂ) * (x : ℂ))

def poissonZero (F : ℂ → ℝ → ℂ) (t : ℂ) : ℂ := ∫ x : ℝ, F t x

def poissonLine (F : ℂ → ℝ → ℂ) (v : ℝ) (t : ℂ) : ℂ :=
  ∑' n : ℤ, F t ((n : ℝ) + v)

/-- Exact subtraction (4.1), prior to truncation. -/
def poissonRemainder (q ε r v : ℝ) (F : ℂ → ℝ → ℂ) (t : ℂ) : ℂ :=
  heightPhase q ε r t * (poissonLine F v t - poissonZero F t)

theorem poissonRemainder_displaced_norm (q η ε r v u : ℝ) (F : ℂ → ℝ → ℂ)
    (hq : 0 < q) (hs : Orientation ε) :
    let t := displacedHeight η ε r u
    ‖poissonRemainder q ε r v F t‖ =
      q^(-H η * |r|) * ‖poissonLine F v t - poissonZero F t‖ := by
  simp only [poissonRemainder, norm_mul, orientedPhaseDecay q η ε r u hq hs]

structure PoissonRemainderSpec (q η ε r v : ℝ) (F : ℂ → ℝ → ℂ) : Prop where
  orientation : Orientation ε
  poissonIdentity : ∀ t : ℂ, |t.im| ≤ H η →
    poissonLine F v t = ∑' g : ℤ,
      Complex.exp (2 * Real.pi * Complex.I * (g : ℂ) * (v : ℂ)) * poissonCoefficient F t g
  zeroIdentity : ∀ t, poissonCoefficient F t 0 = poissonZero F t
  holomorphic : DifferentiableOn ℂ (poissonRemainder q ε r v F)
    {t : ℂ | |t.im| < H η + η/8}
  contour : ∀ (W : ℂ → ℂ), EntireWindow W → ∀ T : ℝ, 0 < T →
    let R := fun t => W t * poissonRemainder q ε r v F t
    let Y := H η * ε * ratioSign r
    (∫ u in (-T)..T, R (u : ℂ)) =
      (∫ u in (-T)..T, R (displacedHeight η ε r u)) +
      Complex.I * (∫ y in 0..Y, R ((-T : ℝ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in 0..Y, R ((T : ℂ) + (y : ℂ) * Complex.I))
  integrationByParts : ∀ (X C : ℝ) (j : ℕ), 0 < X → 0 ≤ C →
    (∀ t : ℂ, |t.im| ≤ H η → ContDiff ℝ ∞ (F t)) →
    (∀ t : ℂ, |t.im| ≤ H η → ∀ x : ℝ,
      ‖iteratedDeriv j (F t) x‖ ≤ C / X^j) →
    (∀ t : ℂ, |t.im| ≤ H η →
      Function.support (F t) ⊆ Set.Icc 0 X) →
    ∀ t : ℂ, |t.im| ≤ H η → ∀ g : ℤ, g ≠ 0 →
      ‖poissonCoefficient F t g‖ ≤ C * X / (2 * Real.pi * |(g : ℝ)| * X)^j

structure DyadicScales where
  A : ℝ
  B : ℝ
  M : ℝ
  N : ℝ

def DyadicScales.volume (s : DyadicScales) : ℝ := s.A*s.B*s.M*s.N

structure EasyBlocksSpec (S : ℕ → DyadicScales) (block zero : ℕ → ℂ) : Prop where
  small : ∀ δ ε : ℝ, 0 < δ → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop,
      (S q).volume ≤ (q : ℝ)^(2-2*δ) →
      ‖block q‖ ≤ C * (q : ℝ)^(-1+ε) * Real.sqrt (S q).volume
  unbalanced : ∀ δ η ε : ℝ, 0 < δ → 0 < η → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop,
      let d := S q
      (d.B*d.M ≤ (q : ℝ)^(1-6*δ+η) ∧
        d.A ≤ (q : ℝ)^(-2*δ)*d.N ∧ d.M ≤ (q : ℝ)^(-2*δ)*d.B) →
      ‖block q-zero q‖ ≤ C * (q : ℝ)^ε *
        (((q : ℝ)/(d.B*d.M))^(-1/6+ε) + Real.sqrt (d.A/d.N) + Real.sqrt (d.M/d.B))

def logFourier (F : ℝ → ℂ) (v : ℝ) : ℂ :=
  ∫ x : ℝ, F x * Complex.exp (-(2*Real.pi*v*x : ℝ) * Complex.I)

structure BalancedCompletionSpec (S : ℕ → DyadicScales)
    (fourth weil ramanujan : ℕ → ℂ) (raw : ℕ → ℝ → ℝ → ℝ → ℝ → ℂ) (c : ℝ) : Prop where
  sharpInterpolation : ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (P : ℝ), 0 < K → 0 < P →
    ∃ F : ℝ → ℂ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ n : ℕ, 0 < n → Real.log ((n : ℝ)/P) ∈ Set.Icc (-1 : ℝ) 1 →
        F (Real.log ((n : ℝ)/P)) = if n ≤ K then 1 else 0) ∧
      (∀ v : ℝ, v ≠ 0 → ‖logFourier F v‖ ≤
        C * min 1 (min (1/|v|) ((K+1 : ℝ)/v^2))) ∧
      (Integrable (logFourier F) ∧ (∫ v : ℝ, ‖logFourier F v‖) ≤ C * Real.log (2*(K+1)))
  fourthMoment : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop,
    let d := S q
    ‖fourth q‖ ≤ C * (q : ℝ)^(-3/4+ε+c/4) *
      (d.A^(1/4 : ℝ)*d.B + d.B^(5/4 : ℝ)) * (d.N/d.M)^(1/4 : ℝ)
  weilCompletion : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop,
    let d := S q
    ‖weil q‖ ≤ C * (q : ℝ)^(-1+ε-c) * Real.sqrt d.A * d.B^2 * Real.sqrt (d.N/d.M)
  ramanujanCompletion : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop,
    let d := S q
    ‖ramanujan q‖ ≤ C * (q : ℝ)^(-1+ε) * Real.sqrt (d.A*d.B) * Real.sqrt (d.N/d.M)
  rawFourthMoment : ∀ (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ u j s t : ℝ,
      (∀ᶠ q in OddPrimeAtTop, 1 ≤ u → 1 ≤ j → 1 ≤ s → 1 ≤ t →
        ‖raw q u j s t‖ ^ 4 ≤ C * (q : ℝ)^ε *
          (u*j*s)^2 * (u*j*s+j^2*s^2) * (u*t^4+u^2*t^2))

structure RecombinationSpec (p : Fin 2) (M₁ M₂ : Mollifier)
    (error : ℕ → ℂ) (offDiagonal euler lowScale : ℕ → ℂ) (k : ℝ) : Prop where
  continuation : ∀ᶠ q in OddPrimeAtTop, ∀ t : ℝ,
    Tendsto (fun z : ℂ => unmergedMainTerm p M₁ M₂ q
      (z+t*Complex.I) (z-t*Complex.I)) (𝓝[≠] 0)
      (𝓝 (combinedMainTerm p M₁ M₂ q t))
  assembly : ∀ᶠ q in OddPrimeAtTop, error q = offDiagonal q + euler q + lowScale q
  eulerBound : ∀ ε : ℝ, 0 < ε →
    PrimeBound euler (fun q => (q : ℝ)^(4*k-5/2+ε))
  scaleBound : ∀ ε : ℝ, 0 < ε →
    PrimeBound lowScale (fun q => (q : ℝ)^(3*k/4-1/2+ε))

structure FullSpectrumSpec (B : ℕ → ResidualBox)
    (finite : ℕ → Fin 5 → ℂ) (χ : ℝ)
    (regular : ℝ → ℝ → ℂ) (exceptional : ℝ → ℂ) : Prop where
  finiteTerms : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop,
    let b := B q
    let a' := b.a'
    let b' := b.b'
    (‖finite q 0‖ ≤ C * (q : ℝ)^(max (b.j - a') (b.j + b.t0 + a'/2-b'+b.h)+ε+2*χ)) ∧
    (‖finite q 1‖ ≤ C * (q : ℝ)^(max ((b.j-b.ts)/2) (b.j-b.ts/2-b'/2)+ε+2*χ)) ∧
    (‖finite q 2‖ ≤ C * (q : ℝ)^(densityRhs a' b' b.j b.ts/4+b.h/4+ε+χ/2)) ∧
    (‖finite q 3‖ ≤ C * (q : ℝ)^(diagonalRhs a' b' b.j b.ts/4+b.h/4+ε+χ/2)) ∧
    (‖finite q 4‖ ≤ C * (q : ℝ)^(continuousRhs a' b' b.j b.ts/4+b.h/4+ε+χ/2))
  regularKernel : ∀ B : ℕ, B % 2 = 0 → ∃ C : ℝ, 0 < C ∧
    ∀ Y U : ℝ, 0 < Y → 0 ≤ U →
      ‖regular Y U‖ ≤ C * ((1+|Real.log Y|)/(1+Y)) * ((1+Y)/(1+U))^B
  exceptionalFactor : ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 0 < Y →
    ‖exceptional Y‖ ≤ C * (1+|Real.log Y|) * (1+Y^(-7/32 : ℝ))

theorem orientationMeasure (a b dm dn σ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : Orientation σ) (he : a*dm = σ*b*dn) :
    |dm|/b = |dn|/a := by
  have habs : |σ| = 1 := by rcases hs with h | h <;> simp [h]
  have h := congrArg (fun x : ℝ => |x|) he
  simp only [abs_mul, abs_of_pos ha, abs_of_pos hb, habs, one_mul] at h
  exact (div_eq_div_iff hb.ne' ha.ne').mpr (by nlinarith only [h])

end
end Analysis
end FareyGoldbach.TwistedMoment1528

namespace FareyGoldbach.TwistedMoment1528
namespace Analysis

noncomputable section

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

private theorem assembleRecombination {p : Fin 2} {M₁ M₂ : Mollifier} {error od euler low : ℕ → ℂ}
    {k : ℝ} (h : RecombinationSpec p M₁ M₂ error od euler low k)
    (he : 4*k-5/2 < 0) (hl : 3*k/4-1/2 < 0) (ho : PowerSaving od) :
    PowerSaving error :=
  powerSaving_congr h.assembly (powerSaving_add
    (powerSaving_add ho (fixedExponentSaving euler _ he h.eulerBound))
    (fixedExponentSaving low _ hl h.scaleBound))

def centralOffDiagonalRows (k ρ : ℝ) (i : Fin 4) : ℝ :=
  centralExponents k ρ (Fin.castLE (by decide : 4 ≤ 6) i)

structure CentralInputSpec (k : ℝ) (p : Fin 2) (M₁ M₂ : Mollifier) : Prop where
  reduction : ProductAFESpec →
    ∃ od euler low : ℕ → ℂ,
      RecombinationSpec p M₁ M₂ (centralError p M₁ M₂) od euler low k ∧
      ∀ ρ ε : ℝ, 0 < ρ → 0 < ε → RowLedger od (centralOffDiagonalRows k ρ) ε

theorem centralMoment {k : ℝ} (hk : 0 < k) (hlim : k < 15/29) {p : Fin 2}
    {M₁ M₂ : Mollifier} (hAFE : ProductAFESpec) (hInput : CentralInputSpec k p M₁ M₂) :
    PowerSaving (centralError p M₁ M₂) := by
  obtain ⟨od,euler,low,hr,hal⟩ := hInput.reduction hAFE
  obtain ⟨ρ,Δ,hρ,hΔ,hrows⟩ := centralStrictSlack hk hlim
  refine assembleRecombination hr (by linarith) (by linarith) ?_
  have hd : 0 < Δ/2 := by positivity
  apply rowLedgerPowerSaving hd _ (hal ρ (Δ/2) hρ hd)
  intro i
  unfold centralOffDiagonalRows
  linarith [hrows.2.2 (Fin.castLE (by decide : 4 ≤ 6) i)]

def elementaryHeightRows (k ρ : ℝ) : Fin (1+5) → ℝ :=
  Fin.append (fun _ : Fin 1 => heightE k + ρ/4) (heightAuxBudget k)

def spectralHeightRows (k margin : ℝ) : Fin (5+5) → ℝ :=
  Fin.append (heightSpectralPaddedBudget k margin) (heightAuxBudget k)

/-- The local-to-global analytic reduction leaves only the indicated finite rows.
    The saving and the choice of the small parameters are proved below. -/
structure HeightInputSpec (k : ℝ) (p : Fin 2) (M₁ M₂ : Mollifier) (D₀ : ℕ) : Prop where
  reduction : ProductAFESpec → ∀ (W : ℕ → ℂ → ℂ) (τ B : ℕ → ℝ) (D : ℕ),
    D₀ ≤ D → EntireWindowFamily W τ B D →
    ∃ od euler low : ℕ → ℂ,
      RecombinationSpec p M₁ M₂ (heightError p M₁ M₂ (fun q u => W q u) τ) od euler low k ∧
      (k < 9/17 → ∀ ρ ε : ℝ, 0 < ρ → 0 < ε →
        RowLedger od (elementaryHeightRows k ρ) ε) ∧
      (9/17 ≤ k → ∀ margin χ ε : ℝ, 0 < margin → margin ≤ 1/336 →
        0 < χ → 0 < ε → RowLedger od (spectralHeightRows k margin) (2*χ+ε))

theorem entireHeightMoment {k : ℝ} (hk : 0 < k) (hlim : k < 15/28) {p : Fin 2}
    {M₁ M₂ : Mollifier} {D₀ D : ℕ} (hD : D₀ ≤ D) (hAFE : ProductAFESpec)
    (hInput : HeightInputSpec k p M₁ M₂ D₀)
    {W : ℕ → ℂ → ℂ} {τ B : ℕ → ℝ} (hw : EntireWindowFamily W τ B D) :
    PowerSaving (heightError p M₁ M₂ (fun q u => W q u) τ) := by
  obtain ⟨od,euler,low,hr,he,hs⟩ := hInput.reduction hAFE W τ B D hD hw
  refine assembleRecombination hr (by linarith) (by linarith) ?_
  by_cases hsmall : k < 9/17
  · obtain ⟨ρ,Δ,hρ,hΔ,hm,ha⟩ := elementaryRange hk hsmall
    have hM := hm 0 0 0 le_rfl le_rfl
    simp only [sub_zero] at hM
    rw [heightFourthMomentIdentity k k k 0 ρ] at hM
    simp [heightLoss] at hM
    have hδ : 0 < Δ/2 := by positivity
    apply rowLedgerPowerSaving hδ _ (he hsmall ρ (Δ/2) hρ hδ)
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [elementaryHeightRows]
      linarith
    · intro j
      simp [elementaryHeightRows]
      linarith [ha j]
  · have hlo : 9/17 ≤ k := le_of_not_gt hsmall
    obtain ⟨margin₀,Δ,hm,hml,hΔ,hS,hA⟩ := heightStableSlack hlo hlim
    have hχ : 0 < Δ/8 := by positivity
    have hδ : 0 < Δ/4 := by positivity
    refine rowLedgerPowerSaving (show 0 < Δ/2 by positivity) ?_
      (hs hlo margin₀ (Δ/8) (Δ/4) hm hml hχ hδ)
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [spectralHeightRows]
      linarith [hS margin₀ hm.le le_rfl j]
    · intro j
      rw [spectralHeightRows, Fin.append_right]
      linarith [hA j]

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
        (moment p M₁ M₂ q t - combinedMainTerm p M₁ M₂ q t))
  integrableLowPass : ∀ (ϑ w : ℝ → ℝ) (WL : ℝ → ℂ → ℂ) (b : ℝ),
    LowPassCutoff ϑ → CompactWindow w → 0 ≤ b → b < 1 →
    (∀ L, 1 ≤ L → IsLowPass ϑ w L (WL L)) →
    ∀ᶠ q in OddPrimeAtTop,
      Integrable (fun t => scaledWeight (fun u => WL (lowPassLength b q) u) (compactWidth b q) t *
        (moment p M₁ M₂ q t - combinedMainTerm p M₁ M₂ q t))

private theorem logPowerAfterTransfer {b A : ℝ} {J : ℕ} (hJ : A+4 ≤ J*((1-b)/2)) :
    ∀ᶠ q in OddPrimeAtTop, (ell q)^4 / (lowPassLength b q)^J ≤ (ell q)^(-A) := by
  filter_upwards [eventually_ell_one] with q hq
  have hp : 0 < ell q := zero_lt_one.trans_le hq
  simp only [lowPassLength, logScale, max_eq_right hq]
  rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast (ell q) 4, ← Real.rpow_sub hp]
  exact Real.rpow_le_rpow_of_exponent_le hq (by nlinarith only [hJ])

theorem compactHeightMoment {k b : ℝ} (hk : 0 < k) (hlim : k < 15/28)
    (hb : b = 0 ∨ (1/2 < b ∧ b < 1)) {p : Fin 2} {M₁ M₂ : Mollifier}
    {ϑ w : ℝ → ℝ} {D : ℕ} (hw : CompactWindow w) (hAFE : ProductAFESpec)
    (hWindows : WindowTransferSpec ϑ D) (hInt : CompactTransferAnalyticSpec p M₁ M₂)
    (h₁ : HeightInputSpec k p M₁ M₁ D) (h₂ : HeightInputSpec k p M₂ M₂ D)
    (h₁₂ : HeightInputSpec k p M₁ M₂ D) :
    LogSaving (heightError p M₁ M₂ (fun _ u => (w u : ℂ)) (compactWidth b)) := by
  have hb₀ : 0 ≤ b := by
    rcases hb with h | h
    · simp [h]
    · linarith [h.1]
  have hb₁ : b < 1 := by
    rcases hb with h | h
    · norm_num [h]
    · exact h.2
  let K := D+2
  have hK2 : 2 ≤ K := by omega
  have hK : 0 < K := by omega
  have hD : D ≤ 2*K := by omega
  let τ := compactWidth b
  let L := lowPassLength b
  have hE := positiveEnvelopeFamily hWindows hK hb₀ hb₁
  have ep₁ := entireHeightMoment hk hlim hD hAFE h₁ hE
  have ep₂ := entireHeightMoment hk hlim hD hAFE h₂ hE
  have env := envelopeMomentBound hWindows hK (compactWidth_pos b)
    (hInt.kernel₁ K b hK2 hb₀ hb₁) (hInt.kernel₂ K b hK2 hb₀ hb₁)
    (hInt.envelope₁ K b hK2 hb₀ hb₁) (hInt.envelope₂ K b hK2 hb₀ hb₁) (hInt.envelope₁₂ K b hK2 hb₀ hb₁) ep₁ ep₂
  obtain ⟨WL,hWL,hstrip,happrox⟩ := hWindows.lowPass w hw K hK
  have hFamily := lowPassFamily hb₀ hb₁ (fun l hl => (hWL l hl).2) hstrip
  have hlow := powerSaving_logSaving (entireHeightMoment hk hlim le_rfl hAFE h₁₂ hFamily)
  intro A hA
  have hv : 0 < (1-b)/2 := by linarith
  obtain ⟨J,hJ⟩ := exists_nat_ge ((A+4)/((1-b)/2))
  have hJA : A+4 ≤ (J : ℝ)*((1-b)/2) := (div_le_iff₀ hv).mp hJ
  obtain ⟨Cj,hCj,happrox⟩ := happrox J
  obtain ⟨Ce,hCe,henv⟩ := env
  obtain ⟨Cm,hCm,hmain⟩ := (hInt.kernel₁₂ K b hK2 hb₀ hb₁).integratedAbsolute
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
    integral_sub hic hil, integral_const_mul] at hint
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
end FareyGoldbach.TwistedMoment1528

namespace FareyGoldbach.TwistedMoment1528
namespace Analysis

noncomputable section

/-! ## Conditional central nonvanishing -/

/-- The normalized first mollified moment in §3.6. -/
def firstCentralMoment (p : Fin 2) (k : ℝ) (q : ℕ) : ℂ :=
  (∑ χ ∈ parityFamily q p, sample (linearMollifier k) q χ 0) /
    ((parityFamily q p).card : ℂ)

/-- The product weight in the two finite arithmetic sums of (3.19). -/
def centralPairWeight (M : Mollifier) (q n m : ℕ) : ℂ :=
  let d := n.gcd m
  coefficient M q n * star (coefficient M q m) /
    ((d : ℂ) * (n / d : ℕ) * (m / d : ℕ))

def centralS0 (M : Mollifier) (q : ℕ) : ℂ :=
  ∑ n ∈ supportAt M q, ∑ m ∈ supportAt M q, centralPairWeight M q n m

def centralS1 (M : Mollifier) (q : ℕ) : ℂ :=
  ∑ n ∈ supportAt M q, ∑ m ∈ supportAt M q,
    let d := n.gcd m
    centralPairWeight M q n m * (-(Real.log (((n / d : ℕ) : ℝ) * (m / d : ℕ))) : ℂ)

def centralGammaConstant (p : Fin 2) : ℝ :=
  (Complex.digamma (((1 / 2 : ℝ) + p.val) / 2)).re + 2 * Real.eulerMascheroniConstant

/-- Separating the logarithm of the reduced pair gives the finite identity (3.19). -/
theorem centralMainTermSplit (p : Fin 2) (M : Mollifier) (q : ℕ) :
    combinedMainTerm p M M q 0 =
      ((Real.log ((q : ℝ) / Real.pi) + centralGammaConstant p : ℝ) : ℂ) *
        centralS0 M q + centralS1 M q := by
  unfold combinedMainTerm centralS0 centralS1
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  simp only [mainKernel, centralPairWeight, centralGammaConstant, Complex.ofReal_zero,
    zero_mul, Complex.cpow_zero, one_mul, Complex.ofReal_add, Complex.ofReal_sub]
  ring_nf

/-- Formula (3.20) is an analytic input about the actual hard-cutoff finite sums. -/
structure NonvanishingInputSpec (p : Fin 2) : Prop where
  firstMomentLimit : ∀ k : ℝ, 0 < k → k < 15 / 29 →
    Tendsto (firstCentralMoment p k) OddPrimeAtTop (𝓝 1)
  weightedS0Limit : ∀ k : ℝ, 0 < k → k < 15 / 29 →
    Tendsto (fun q => ((k * ell q : ℝ) : ℂ) * centralS0 (linearMollifier k) q)
      OddPrimeAtTop (𝓝 1)
  S1Limit : ∀ k : ℝ, 0 < k → k < 15 / 29 →
    Tendsto (centralS1 (linearMollifier k)) OddPrimeAtTop (𝓝 1)

/-- The odd-prime filter is nontrivial by Euclid's theorem. -/
theorem oddPrimeAtTop_neBot : NeBot OddPrimeAtTop := by
  rw [OddPrimeAtTop, inf_principal_neBot_iff]
  intro U hU
  obtain ⟨N, hN⟩ := eventually_atTop.1 hU
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (max 3 N)
  exact ⟨q, hN q ((le_max_right _ _).trans hq), hp, by omega⟩

theorem linearMollifierAdmissible {k : ℝ} (hk : 0 < k) :
    (linearMollifier k).Admissible k := by
  refine ⟨?_, Complex.ofRealCLM.contDiff⟩
  have h : Tendsto (fun q : ℕ => (q : ℝ)^k) atTop atTop :=
    (tendsto_rpow_atTop hk).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_ge_atTop (2 : ℝ))] with q hq
  exact ⟨hq, le_rfl⟩

theorem linearMollifierLogLength (k : ℝ) {q : ℕ} (hq : 0 < q) :
    Real.log ((linearMollifier k).cutoff q) = k * ell q := by
  rw [linearMollifier, Real.log_rpow (by exact_mod_cast hq), ell, mul_comm]

theorem linearCentralMainTermLimit {p : Fin 2} (input : NonvanishingInputSpec p)
    {k : ℝ} (hk : 0 < k) (hlim : k < 15 / 29) :
    Tendsto (fun q => combinedMainTerm p (linearMollifier k) (linearMollifier k) q 0)
      OddPrimeAtTop (𝓝 (((1 + k⁻¹ : ℝ)) : ℂ)) := by
  let M := linearMollifier k
  have hg : Tendsto (fun q => (ell q : ℂ) * centralS0 M q) OddPrimeAtTop
      (𝓝 ((k⁻¹ : ℝ) : ℂ)) := by
    have h := (tendsto_const_nhds (x := ((k⁻¹ : ℝ) : ℂ))).mul
      (input.weightedS0Limit k hk hlim)
    simp only [mul_one] at h
    refine h.congr' (Eventually.of_forall fun q => ?_)
    simp only [Complex.ofReal_mul, Complex.ofReal_inv]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hk.ne' : (k : ℂ) ≠ 0),
      one_mul]
  have hInv : Tendsto (fun q => ((ell q)⁻¹ : ℂ)) OddPrimeAtTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp
      (tendsto_inv_atTop_zero.comp ell_tendsto)
    simpa only [Function.comp_def, Complex.ofReal_zero, Complex.ofReal_inv] using h
  have hS0 : Tendsto (centralS0 M) OddPrimeAtTop (𝓝 0) := by
    have h := hInv.mul hg
    simp only [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ell_one] with q hq
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast
      (zero_lt_one.trans_le hq).ne' : (ell q : ℂ) ≠ 0), one_mul]
  let C : ℝ := centralGammaConstant p - Real.log Real.pi
  have h := (hg.add ((tendsto_const_nhds (x := (C : ℂ))).mul hS0)).add
    (input.S1Limit k hk hlim)
  rw [mul_zero, add_zero, add_comm ((k⁻¹ : ℝ) : ℂ) 1, ← Complex.ofReal_one,
    ← Complex.ofReal_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_prime] with q hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq.1.pos
  have hlog := Real.log_div hqR.ne' Real.pi_pos.ne'
  rw [centralMainTermSplit, hlog]
  unfold C ell
  push_cast
  ring

/-- This filter tests the actual central L-value, independently of the mollifier. -/
def centralNonvanishingFamily (q : ℕ) (p : Fin 2) : Finset (DirichletCharacter ℂ q) := by
  classical
  exact (parityFamily q p).filter fun χ => lValue q χ (1 / 2) ≠ 0

def centralNonvanishingProportion (p : Fin 2) (q : ℕ) : ℝ :=
  ((centralNonvanishingFamily q p).card : ℝ) / (parityFamily q p).card

theorem firstCentralMomentCauchySchwarz (p : Fin 2) (k : ℝ) (q : ℕ) :
    ‖firstCentralMoment p k q‖ ^ 2 ≤
      centralNonvanishingProportion p q * selfMoment p (linearMollifier k) q 0 := by
  classical
  have h := normalizedNonvanishingBound (parityFamily q p) (centralNonvanishingFamily q p)
    (fun χ => sample (linearMollifier k) q χ 0) (Finset.filter_subset _ _) ?_
  · simpa only [firstCentralMoment, centralNonvanishingProportion, selfMoment,
      div_eq_mul_inv, mul_comm] using h
  · intro χ hχ hm
    have hl : lValue q χ (1 / 2) = 0 := by
      by_contra hh
      exact hm (Finset.mem_filter.mpr ⟨hχ, hh⟩)
    simp only [sample, Complex.ofReal_zero, zero_mul, add_zero, hl]

theorem linearCentralSecondMomentLimit {p : Fin 2} (input : NonvanishingInputSpec p)
    {k : ℝ} (hk : 0 < k) (hlim : k < 15 / 29)
    (central : PowerSaving (centralError p (linearMollifier k) (linearMollifier k))) :
    Tendsto (fun q => selfMoment p (linearMollifier k) q 0) OddPrimeAtTop
      (𝓝 (1 + k⁻¹)) := by
  have h := (powerSaving_tendsto central).add (linearCentralMainTermLimit input hk hlim)
  simp only [centralError, sub_add_cancel, zero_add] at h
  have hreal := (Complex.continuous_re.tendsto (((1 + k⁻¹ : ℝ)) : ℂ)).comp h
  simpa only [Function.comp_def, moment_self, Complex.ofReal_re] using hreal

/-- For each admissible fixed κ, the normalized Cauchy–Schwarz bound tends to κ/(1+κ). -/
theorem singlePieceNonvanishingAtLength {p : Fin 2} (input : NonvanishingInputSpec p)
    {k : ℝ} (hk : 0 < k) (hlim : k < 15 / 29)
    (central : PowerSaving (centralError p (linearMollifier k) (linearMollifier k)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in OddPrimeAtTop, k / (1 + k) - ε ≤ centralNonvanishingProportion p q := by
  have h1 := (input.firstMomentLimit k hk hlim).norm.pow 2
  simp only [norm_one, one_pow] at h1
  have h2 := linearCentralSecondMomentLimit input hk hlim central
  have hpos : 0 < 1 + k⁻¹ := by positivity
  have hratio := h1.div h2 hpos.ne'
  have hlimRatio : 1 / (1 + k⁻¹) = k / (1 + k) := by
    have hkp : 0 < 1 + k := by positivity
    field_simp [hk.ne', hpos.ne', hkp.ne']
    exact add_comm (1 : ℝ) k
  rw [hlimRatio] at hratio
  have happ := hratio.eventually (Ioi_mem_nhds
    (show k / (1 + k) - ε < k / (1 + k) by linarith only [hε]))
  have hself := h2.eventually (Ioi_mem_nhds hpos)
  filter_upwards [happ, hself] with q ha hp
  exact (Set.mem_Ioi.mp ha).le.trans
    ((div_le_iff₀ (Set.mem_Ioi.mp hp)).2 (firstCentralMomentCauchySchwarz p k q))

/-- Corollary 1.1 in each primitive parity family, through odd primes. -/
theorem singlePieceNonvanishing {p : Fin 2} (input : NonvanishingInputSpec p)
    (central : ∀ k : ℝ, 0 < k → k < 15 / 29 →
      PowerSaving (centralError p (linearMollifier k) (linearMollifier k)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in OddPrimeAtTop, 15 / 44 - ε ≤ centralNonvanishingProportion p q := by
  let u : ℝ := 15 / 29
  let d : ℝ := min (u / 2) (ε / 2)
  let k : ℝ := u - d
  have hu : 0 < u := by norm_num [u]
  have hd : 0 < d := lt_min (by linarith only [hu]) (by linarith only [hε])
  have hdu : d ≤ u / 2 := min_le_left _ _
  have hdε : d ≤ ε / 2 := min_le_right _ _
  have hk : 0 < k := sub_pos.mpr (hdu.trans_lt (half_lt_self hu))
  have hku : k < u := sub_lt_self u hd
  have hu1 : 1 ≤ 1 + u := le_add_of_nonneg_right hu.le
  have hk1 : 1 ≤ 1 + k := le_add_of_nonneg_right hk.le
  have hden : 1 ≤ (1 + u) * (1 + k) := by
    simpa using mul_le_mul hu1 hk1 (zero_le_one : (0 : ℝ) ≤ 1) (zero_le_one.trans hu1)
  have hdiff : u / (1 + u) - k / (1 + k) = (u - k) / ((1 + u) * (1 + k)) := by
    field_simp
    ring
  have hgap := div_le_self (sub_nonneg.mpr hku.le) hden
  have hdifference : u - k ≤ ε / 2 := by
    change u - (u - d) ≤ ε / 2
    simpa only [sub_sub_cancel] using hdε
  have hbench : u / (1 + u) = 15 / 44 := by norm_num [u]
  have htarget : 15 / 44 - ε ≤ k / (1 + k) - ε / 2 := by
    linarith only [hdiff, hgap, hdifference, hbench]
  filter_upwards [singlePieceNonvanishingAtLength input hk hku (central k hk hku)
    (show 0 < ε / 2 by linarith only [hε])] with q hq using htarget.trans hq

/-- The finite family used for the limit inferior over all primitive characters. -/
def centralPrimitiveFamily (q : ℕ) : Finset (DirichletCharacter ℂ q) := by
  classical
  exact Finset.univ.filter fun χ => χ.IsPrimitive

def centralPrimitiveNonvanishingFamily (q : ℕ) : Finset (DirichletCharacter ℂ q) := by
  classical
  exact (centralPrimitiveFamily q).filter fun χ => lValue q χ (1 / 2) ≠ 0

def centralPrimitiveNonvanishingProportion (q : ℕ) : ℝ :=
  ((centralPrimitiveNonvanishingFamily q).card : ℝ) / (centralPrimitiveFamily q).card

private theorem memCentralParityFamily {p : Fin 2} {q : ℕ} {χ : DirichletCharacter ℂ q} :
    χ ∈ parityFamily q p ↔ χ.IsPrimitive ∧ χ (-1 : ZMod q) = (-1 : ℂ)^p.val := by
  classical
  simp [parityFamily, FareyGoldbach.DirichletRatios.primitiveParity]

open scoped Classical in
theorem centralPrimitiveFamilyPartition (q : ℕ) :
    centralPrimitiveFamily q = parityFamily q 0 ∪ parityFamily q 1 := by
  classical
  ext χ
  simp only [centralPrimitiveFamily, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, memCentralParityFamily]
  constructor
  · intro h
    rcases χ.even_or_odd with h0 | h1
    · exact Or.inl ⟨h, by simpa [DirichletCharacter.Even] using h0⟩
    · exact Or.inr ⟨h, by simpa [DirichletCharacter.Odd] using h1⟩
  · rintro (h | h) <;> exact h.1

theorem centralParityDisjoint (q : ℕ) : Disjoint (parityFamily q 0) (parityFamily q 1) := by
  classical
  rw [Finset.disjoint_left]
  intro χ h0 h1
  have he : χ.Even := by simpa [DirichletCharacter.Even] using
    (memCentralParityFamily.mp h0).2
  have ho : χ.Odd := by simpa [DirichletCharacter.Odd] using
    (memCentralParityFamily.mp h1).2
  exact χ.not_even_and_odd ⟨he, ho⟩

open scoped Classical in
theorem centralPrimitiveNonvanishingPartition (q : ℕ) :
    centralPrimitiveNonvanishingFamily q =
      centralNonvanishingFamily q 0 ∪ centralNonvanishingFamily q 1 := by
  classical
  unfold centralPrimitiveNonvanishingFamily centralNonvanishingFamily
  rw [centralPrimitiveFamilyPartition, Finset.filter_union]

theorem centralParityBoundsCombine {q : ℕ} {a : ℝ}
    (h0 : a ≤ centralNonvanishingProportion 0 q)
    (h1 : a ≤ centralNonvanishingProportion 1 q) :
    a ≤ centralPrimitiveNonvanishingProportion q := by
  classical
  by_cases ha : a ≤ 0
  · exact ha.trans (by unfold centralPrimitiveNonvanishingProportion; positivity)
  · have hD := centralParityDisjoint q
    have hnD : Disjoint (centralNonvanishingFamily q 0) (centralNonvanishingFamily q 1) :=
      hD.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hP : 0 < ((parityFamily q 0).card : ℝ) := by
      have hn : (parityFamily q 0).card ≠ 0 := by
        intro h
        exact ha (by simpa [centralNonvanishingProportion, h] using h0)
      exact_mod_cast Nat.pos_of_ne_zero hn
    have hsum : 0 < ((parityFamily q 0).card : ℝ) + (parityFamily q 1).card :=
      add_pos_of_pos_of_nonneg hP (by positivity)
    have hweight (p : Fin 2) (hp : a ≤ centralNonvanishingProportion p q) :
        a * ((parityFamily q p).card : ℝ) ≤ (centralNonvanishingFamily q p).card := by
      by_cases h : 0 < ((parityFamily q p).card : ℝ)
      · exact (le_div_iff₀ h).mp hp
      · have hc : ((parityFamily q p).card : ℝ) = 0 :=
          le_antisymm (le_of_not_gt h) (by positivity)
        rw [hc, mul_zero]
        positivity
    rw [centralPrimitiveNonvanishingProportion, centralPrimitiveNonvanishingPartition,
      centralPrimitiveFamilyPartition, Finset.card_union_of_disjoint hD,
      Finset.card_union_of_disjoint hnD, Nat.cast_add, Nat.cast_add]
    apply (le_div_iff₀ hsum).mpr
    rw [mul_add]
    exact add_le_add (hweight 0 h0) (hweight 1 h1)

/-- Corollary 1.1 for all primitive characters, with the parity cardinalities as weights. -/
theorem singlePieceNonvanishingAll (inputs : ∀ p : Fin 2, NonvanishingInputSpec p)
    (central : ∀ (p : Fin 2) (k : ℝ), 0 < k → k < 15 / 29 →
      PowerSaving (centralError p (linearMollifier k) (linearMollifier k)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in OddPrimeAtTop, 15 / 44 - ε ≤ centralPrimitiveNonvanishingProportion q := by
  filter_upwards [singlePieceNonvanishing (inputs 0) (central 0) hε,
    singlePieceNonvanishing (inputs 1) (central 1) hε] with q h0 h1
  exact centralParityBoundsCombine h0 h1

end
end Analysis
end FareyGoldbach.TwistedMoment1528

namespace FareyGoldbach.TwistedMoment1528
namespace Analysis

theorem singlePieceNonvanishingFromCenter {p : Fin 2} (input : NonvanishingInputSpec p)
    (hAFE : ProductAFESpec) (hcentral : ∀ k : ℝ, 0 < k → k < 15/29 →
      CentralInputSpec k p (linearMollifier k) (linearMollifier k))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in OddPrimeAtTop, 15/44-ε ≤ centralNonvanishingProportion p q :=
  singlePieceNonvanishing input (fun k hk hl => centralMoment hk hl hAFE (hcentral k hk hl)) hε

end Analysis
end FareyGoldbach.TwistedMoment1528
