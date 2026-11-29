import FareyGoldbach.Target3BMoebiusSplit

/-!
# Finite certificates for the prime-modulus Möbius twisted moment

This module formalizes the arithmetic identities and the exponent inequalities
in Paper 11. The exponents use the Weil and Ramanujan error estimates.
-/

set_option autoImplicit false

namespace MoebiusTwistedMoment

open ArithmeticFunction

/-! ## Möbius convolution -/

/-- Two factors greater than the cutoff cannot contribute below its square. -/
theorem above_mul_above_eq_zero {Y n : ℕ} (hn : n ≤ Y * Y) :
    (Target3B.moebiusAbove Y * Target3B.moebiusAbove Y) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  by_cases hleft : p.1 ≤ Y
  · simp [Nat.not_lt_of_ge hleft]
  · have hright : p.2 ≤ Y := by
      by_contra h
      have hY₂ : Y < p.2 := Nat.lt_of_not_ge h
      have hprod : Y * Y < p.1 * p.2 :=
        (Nat.mul_le_mul_left Y hY₂.le).trans_lt
          (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge hleft) (Nat.zero_lt_of_lt hY₂))
      exact (not_lt_of_ge hn) ((Nat.mem_divisorsAntidiagonal.mp hp).1 ▸ hprod)
    simp [Nat.not_lt_of_ge hright]

/-- The equal-cutoff Möbius identity holds up to and including the cutoff squared. -/
theorem moebius_truncation {Y n : ℕ} (hn : n ≤ Y * Y) :
    moebius n = 2 * Target3B.moebiusAtMost Y n -
      ((Target3B.moebiusAtMost Y * Target3B.moebiusAtMost Y) *
        (↑zeta : ArithmeticFunction ℤ)) n := by
  have htail :
      ((Target3B.moebiusAbove Y * Target3B.moebiusAbove Y) *
        (↑zeta : ArithmeticFunction ℤ)) n = 0 := by
    rw [coe_mul_zeta_apply]
    refine Finset.sum_eq_zero fun d hd => ?_
    obtain ⟨hdvd, hn0⟩ := Nat.mem_divisors.mp hd
    exact above_mul_above_eq_zero ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd).trans hn)
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) (Target3B.moebius_two_cutoffs Y Y)
  simpa only [add_apply, sub_apply, htail, add_zero, two_mul] using h

/-! ## Gcd splitting and factor sizes -/

/-- Assign the gcd contribution of the first factor before reducing the second. -/
theorem gcd_factor_split
    {a₁ a₂ b : ℕ} (ha₁ : 0 < a₁) (_ha₂ : 0 < a₂) (_hb : 0 < b) :
    let d := Nat.gcd (a₁ * a₂) b
    let d₁ := Nat.gcd a₁ d
    let d₂ := d / d₁
    d₂ ∣ a₂ ∧ Nat.Coprime (a₁ / d₁) d₂ := by
  let d := Nat.gcd (a₁ * a₂) b
  let d₁ := Nat.gcd a₁ d
  let d₂ := d / d₁
  change d₂ ∣ a₂ ∧ Nat.Coprime (a₁ / d₁) d₂
  have hd₁ : 0 < d₁ := Nat.gcd_pos_of_pos_left d ha₁
  have hcop : Nat.Coprime (a₁ / d₁) d₂ := Nat.coprime_div_gcd_div_gcd hd₁
  refine ⟨hcop.symm.dvd_of_dvd_mul_left ?_, hcop⟩
  have hddvd : d ∣ a₁ * a₂ := Nat.gcd_dvd_left _ _
  have hd₁a₁ : d₁ ∣ a₁ := Nat.gcd_dvd_left _ _
  have hd₁d : d₁ ∣ d := Nat.gcd_dvd_right _ _
  have hcancel : d₁ * d₂ ∣ d₁ * ((a₁ / d₁) * a₂) := by
    change d₁ * (d / d₁) ∣ d₁ * ((a₁ / d₁) * a₂)
    rwa [← Nat.mul_assoc, Nat.mul_div_cancel' hd₁d, Nat.mul_div_cancel' hd₁a₁]
  exact Nat.dvd_of_mul_dvd_mul_left hd₁ hcancel

/-- The reduced endpoints cancel the two gcd denominators in the phase scale. -/
theorem cancel_two_gcd_factors
    {d A B M N Q : ℝ}
    (hd : 0 < d) (hA : 0 < A) (hB : 0 < B)
    (hN : 0 < N) (hQ : 0 < Q) :
    (Q * (A * M / (d * Q)) * (A / (d * N))) / ((A / d) * (B / d)) =
      A * M / (B * N) := by
  field_simp [hd.ne', hA.ne', hB.ne', hN.ne', hQ.ne']

/-- The product left after choosing the largest factor is at most the two-thirds power. -/
theorem triple_grouping
    {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxz : x ≤ z) (hyz : y ≤ z) :
    x * y ≤ (x * y * z) ^ (2 / 3 : ℝ) := by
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

/-- Any ordering admits a largest singleton with the stated bound on the complementary pair. -/
theorem triple_grouping_max
    {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let m := max x (max y z)
    let P := x * y * z
    (m = x ∧ y * z ≤ P ^ (2 / 3 : ℝ)) ∨
      (m = y ∧ x * z ≤ P ^ (2 / 3 : ℝ)) ∨
      (m = z ∧ x * y ≤ P ^ (2 / 3 : ℝ)) := by
  dsimp only
  by_cases hxmax : max y z ≤ x
  · refine Or.inl ⟨max_eq_left hxmax, ?_⟩
    rw [show x * y * z = y * z * x by ring]
    exact triple_grouping hy hz hx ((le_max_left y z).trans hxmax)
      ((le_max_right y z).trans hxmax)
  · have hxle : x ≤ max y z := le_of_lt (lt_of_not_ge hxmax)
    rw [max_eq_right hxle]
    rcases le_total y z with hyz | hzy
    · rw [max_eq_right hyz] at hxle ⊢
      exact Or.inr (Or.inr ⟨rfl, triple_grouping hx hy hz hxle hyz⟩)
    · rw [max_eq_left hzy] at hxle ⊢
      refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      rw [show x * y * z = x * z * y by ring]
      exact triple_grouping hx hz hy hxle hzy

/-- Thus the two-thirds bound is attained by three equal factors. -/
theorem triple_grouping_equal {x : ℝ} (hx : 0 < x) :
    x * x = (x * x * x) ^ (2 / 3 : ℝ) := by
  rw [show x * x * x = x ^ (3 : ℕ) by ring, ← Real.rpow_ofNat, ← Real.rpow_mul hx.le,
    show (3 : ℝ) * (2 / 3 : ℝ) = 2 by norm_num, Real.rpow_ofNat, pow_two]

/-! ## Feasibility and the cutoff in equation (4) -/

noncomputable def E₁Real (k : ℝ) : ℝ := -3 + 23 * k / 4

noncomputable def E₂Real (k c : ℝ) : ℝ := -9 / 4 + (17 * k + c) / 4

noncomputable def E₃Real (k c : ℝ) : ℝ := -2 + 9 * k / 2 - c

noncomputable def E₀Real (k : ℝ) : ℝ := 3 * k - 2

noncomputable def cutoff (k : ℝ) : ℝ :=
  2 * k / 3 + min (k / 12) (27 / 53 - k)

/-- The saving for a specified length exponent and cutoff. -/
noncomputable def savingAt (k c : ℝ) : ℝ :=
  (1 / 100) * min (1 / 10)
    (min (-E₁Real k) (min (-E₂Real k c) (min (-E₃Real k c) (-E₀Real k))))

/-- The saving in equation (4), including the normalization of the length exponent. -/
noncomputable def saving (κ : ℝ) : ℝ :=
  let k := max κ (1 / 2)
  savingAt k (cutoff k)

def Feasible (k : ℝ) : Prop :=
  0 < k ∧ ∃ c : ℝ, 2 * k / 3 < c ∧ c < k ∧
    E₁Real k < 0 ∧ E₂Real k c < 0 ∧ E₃Real k c < 0 ∧ E₀Real k < 0

/-- The selected threshold satisfies the four strict error bounds. -/
theorem cutoff_feasible {k : ℝ} (hk : 0 < k) (hkU : k < 27 / 53) :
    2 * k / 3 < cutoff k ∧ cutoff k < k ∧ E₁Real k < 0 ∧
      E₂Real k (cutoff k) < 0 ∧ E₃Real k (cutoff k) < 0 ∧ E₀Real k < 0 := by
  have hρ : 0 < min (k / 12) (27 / 53 - k) := lt_min (by linarith) (by linarith)
  have hρ₁ := min_le_left (k / 12) (27 / 53 - k)
  have hρ₂ := min_le_right (k / 12) (27 / 53 - k)
  have hl : 2 * k / 3 < cutoff k := by
    unfold cutoff
    linarith
  refine ⟨hl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cutoff
    linarith
  · unfold E₁Real
    linarith
  · unfold E₂Real cutoff
    linarith
  · unfold E₃Real
    linarith
  · unfold E₀Real
    linarith

theorem feasible_iff (k : ℝ) : Feasible k ↔ 0 < k ∧ k < 27 / 53 := by
  constructor
  · rintro ⟨hk, c, hc, _, _, h₂, _, _⟩
    unfold E₂Real at h₂
    exact ⟨hk, by linarith⟩
  · rintro ⟨hk, hkU⟩
    exact ⟨hk, cutoff k, cutoff_feasible hk hkU⟩

theorem feasible_isLUB : IsLUB {k : ℝ | Feasible k} (27 / 53) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    exact ((feasible_iff x).mp hx).2.le
  · intro b hb
    by_contra! hlt
    let x : ℝ := (max 0 b + 27 / 53) / 2
    have hmax : max 0 b < (27 / 53 : ℝ) := max_lt (by norm_num) hlt
    have hnonneg : 0 ≤ max 0 b := le_max_left 0 b
    have hx0 : 0 < x := by
      dsimp [x]
      linarith
    have hxU : x < 27 / 53 := by
      dsimp [x]
      linarith
    have hxb : x ≤ b := hb (show x ∈ {k : ℝ | Feasible k} from
      (feasible_iff x).mpr ⟨hx0, hxU⟩)
    have hbm : b ≤ max 0 b := le_max_right 0 b
    dsimp [x] at hxb
    linarith

theorem saving_pos {κ : ℝ} (hκ : 0 < κ) (hκU : κ < 27 / 53) :
    0 < saving κ := by
  let k : ℝ := max κ (1 / 2)
  have hk : 0 < k := hκ.trans_le (le_max_left κ (1 / 2))
  have hkU : k < 27 / 53 := max_lt hκU (by norm_num)
  obtain ⟨_, _, h₁, h₂, h₃, h₀⟩ := cutoff_feasible hk hkU
  change 0 < savingAt k (cutoff k)
  unfold savingAt
  exact mul_pos (by norm_num) (lt_min (by norm_num)
    (lt_min (neg_pos.mpr h₁) (lt_min (neg_pos.mpr h₂) (lt_min (neg_pos.mpr h₃) (neg_pos.mpr h₀)))))

theorem savingAt_le_one_thousandth (k c : ℝ) : savingAt k c ≤ 1 / 1000 := by
  unfold savingAt
  linarith only [min_le_left (1 / 10 : ℝ)
    (min (-E₁Real k) (min (-E₂Real k c) (min (-E₃Real k c) (-E₀Real k))))]

/-! ## Rational benchmark and record increment -/

/-- The four rational error rows, using the notation of Appendix A. -/
def E₁ (k : ℚ) : ℚ := -3 + 23 * k / 4

def E₂ (k c : ℚ) : ℚ := -9 / 4 + (17 * k + c) / 4

def E₃ (k c : ℚ) : ℚ := -2 + 9 * k / 2 - c

def E₀ (k : ℚ) : ℚ := 3 * k - 2

/-- The four margins and the saving with the benchmark's explicit cutoff. -/
theorem benchmark :
    E₁ (127 / 250) = -79 / 1000 ∧
    E₂ (127 / 250) (7 / 20) = -7 / 2000 ∧
    E₃ (127 / 250) (7 / 20) = -16 / 250 ∧
    E₀ (127 / 250) = -119 / 250 ∧
    savingAt (127 / 250) (7 / 20) = 7 / 200000 := by
  norm_num [E₁, E₂, E₃, E₀, savingAt, E₁Real, E₂Real, E₃Real, E₀Real, min_def]

theorem record_increment :
    (51 / 101 : ℚ) < 27 / 53 ∧ (27 / 53 : ℚ) - 51 / 101 = 24 / 5353 := by
  norm_num

/-! ## Hard-block and parity estimates -/

/-- The reverse mixed block stays below the second error row by a fixed margin. -/
theorem reverse_mixed_exponent_lt {k c : ℝ} (hk : k < 27 / 53) (hc : 2 * k / 3 < c) :
    -4 + 17 * k / 2 - c < E₂Real k c - 1 / 106 := by
  unfold E₂Real
  linarith

theorem reverse_ks_over_u_exponent_neg {k : ℝ} (hk : k < 27 / 53) :
    15 * k / 2 - 4 < 0 := by
  linarith

theorem forward_ks_over_u_exponent_neg {k : ℝ} (hk : k < 27 / 53) :
    11 * k / 2 - 3 < 0 := by
  linarith

/-- The fixed boundary losses in the two fourth-moment length tests. -/
theorem ks_over_u_exponents_with_boundary {k δ : ℝ} (hk : k < 27 / 53)
    (hδ : δ ≤ 1 / 1000) :
    15 * k / 2 - 4 + 16 * δ < 0 ∧ 11 * k / 2 - 3 + 14 * δ < 0 := by
  constructor <;> linarith

/-- Each forward row is bounded by the corresponding reverse budget. -/
theorem forward_error_rows_le {k c : ℝ} (hk : 1 / 2 ≤ k) :
    -2 + 15 * k / 4 ≤ E₁Real k ∧ -5 / 4 + (9 * k + c) / 4 ≤ E₂Real k c := by
  unfold E₁Real E₂Real
  constructor <;> linarith

/-- The two uniform strict bounds for the Weil and Ramanujan contributions. -/
theorem smooth_error_rows_lt {k c : ℝ} (hk : k < 27 / 53) (hc : 2 * k / 3 < c) :
    E₃Real k c < -5 / 106 ∧ E₀Real k < -25 / 53 := by
  unfold E₃Real E₀Real
  constructor <;> linarith

noncomputable def oldSpectralExponent (k c : ℝ) : ℝ := 7 / 64 - 2 + 5 * k - 2 * c

/-- The exact condition on the cutoff for the Weil row to improve the spectral row. -/
theorem weil_exponent_lt_iff (k c : ℝ) :
    E₃Real k c < oldSpectralExponent k c ↔ c < k / 2 + 7 / 64 := by
  unfold E₃Real oldSpectralExponent
  constructor <;> intro h <;> linarith

/-- The selected cutoff satisfies the improvement condition on the normalized range. -/
theorem cutoff_weil_exponent_lt {k : ℝ} (hk : 1 / 2 ≤ k) :
    E₃Real k (cutoff k) < oldSpectralExponent k (cutoff k) := by
  rw [weil_exponent_lt_iff]
  unfold cutoff
  have hmin : min (k / 12) (27 / 53 - k) ≤ 27 / 53 - k := min_le_right _ _
  linarith

theorem benchmark_weil_exponent_lt :
    E₃Real (127 / 250) (7 / 20) < oldSpectralExponent (127 / 250) (7 / 20) := by
  rw [weil_exponent_lt_iff]
  norm_num

/-- On the normalized range, the smooth rows cannot lower the power saving. -/
theorem smooth_rows_below_second {k c : ℝ} (hl : 1 / 2 ≤ k) (hu : k < 27 / 53)
    (hc : 2 * k / 3 < c) :
    E₃Real k c < E₂Real k c ∧ E₀Real k < E₂Real k c ∧
    oldSpectralExponent k c < E₂Real k c := by
  unfold E₀Real E₂Real E₃Real oldSpectralExponent
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The forward Weil and Ramanujan rows leave the previous minimum unchanged. -/
theorem savingAt_eq_first_two {k c : ℝ} (hl : 1 / 2 ≤ k) (hu : k < 27 / 53)
    (hc : 2 * k / 3 < c) :
    savingAt k c = (1 / 100) * min (1 / 10) (min (-E₁Real k) (-E₂Real k c)) := by
  obtain ⟨h₃, h₀, _⟩ := smooth_rows_below_second hl hu hc
  have hmin : -E₂Real k c ≤ min (-E₃Real k c) (-E₀Real k) :=
    le_min (neg_le_neg h₃.le) (neg_le_neg h₀.le)
  simp [savingAt, min_eq_left hmin]

/-- The residue coefficient after the two gamma poles and the zeta pole. -/
theorem parity_residue_balance (εp : ℝ) :
    2 * (1 + εp / 2) - 1 = 1 + εp := by
  ring

/-- The four rows and the reverse mixed block retain more than one saving after boundary losses. -/
theorem hard_block_budget {k c : ℝ} (hk : k < 27 / 53) (hc : 2 * k / 3 < c)
    (hδ : 0 < savingAt k c) :
    let δ := savingAt k c
    E₁Real k + 14 * δ < -δ ∧
    E₂Real k c + (21 / 2) * δ < -δ ∧
    E₃Real k c + 7 * δ < -δ ∧
    E₀Real k + 7 * δ < -δ ∧
    -4 + 17 * k / 2 - c + 21 * δ < -δ := by
  let δ := savingAt k c
  change E₁Real k + 14 * δ < -δ ∧
    E₂Real k c + (21 / 2) * δ < -δ ∧
    E₃Real k c + 7 * δ < -δ ∧
    E₀Real k + 7 * δ < -δ ∧
    -4 + 17 * k / 2 - c + 21 * δ < -δ
  have hmin : 100 * δ ≤ min (1 / 10)
      (min (-E₁Real k) (min (-E₂Real k c) (min (-E₃Real k c) (-E₀Real k)))) := by
    dsimp [δ, savingAt]
    linarith
  simp only [le_min_iff] at hmin
  obtain ⟨_, h₁, h₂, h₃, h₀⟩ := hmin
  have hm := reverse_mixed_exponent_lt hk hc
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ## Sharp-cutoff edge width -/

/-- A half-minimum choice fits both strict edge constraints. -/
theorem exists_edge_width {κ Δ : ℝ} (hκ : 0 < κ) (hΔ : 0 < Δ) (J : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ τ < κ / 2 ∧ 8 * ((J : ℝ) + 1) * τ < Δ := by
  have hJ : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
  have hd : 0 < 8 * ((J : ℝ) + 1) := by linarith
  let width := min (κ / 2) (Δ / (8 * ((J : ℝ) + 1)))
  have hw : 0 < width := lt_min (by linarith) (div_pos hΔ hd)
  have hwκ : width ≤ κ / 2 := min_le_left _ _
  have hwΔ : width ≤ Δ / (8 * ((J : ℝ) + 1)) := min_le_right _ _
  refine ⟨width / 2, by linarith, by linarith, ?_⟩
  have hτ : width / 2 < Δ / (8 * ((J : ℝ) + 1)) := by linarith
  simpa only [mul_comm] using (lt_div_iff₀ hd).mp hτ

end MoebiusTwistedMoment
