import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Arithmetic certificate for the spectral four-ninths region

This module certifies the algebra after double Poisson, the exact-scale exponent
reductions, and the real cutoff region in `UNCONDITIONAL_FOUR_NINTHS_DRAFT.md`.
The companion proof supplies the analytic estimates used to obtain the exponent rows.
The earlier five-elevenths certificate uses rational exponents. Here the exponent
comparisons and regions are stated over the reals, including their limiting bounds.
-/

set_option autoImplicit false

namespace SpectralFourNinths

noncomputable section

/-- The positive part, including the value at zero. -/
def positivePart (z : ℝ) : ℝ := max 0 z

def nu : ℝ := 7 / 64

def cap (p a b : ℝ) : ℝ := a + b - p

def cutoffA (p a b : ℝ) : ℝ := (p - 2 * a + b) / 3

def cutoffB (b : ℝ) : ℝ := b / 3

def cutoff (p a b : ℝ) : ℝ := min (cutoffB b) (cutoffA p a b)

def L1 (p a b : ℝ) : ℝ :=
  a / 4 + 5 * b / 8 - p / 2 + positivePart (p / 2 - b) / 4
    + nu / 2 * (p - a - b / 2)

def L2 (p a b : ℝ) : ℝ :=
  a / 4 + 9 * b / 8 - 3 * p / 4 + positivePart (p / 2 - b) / 4

/-- The fourfold normalized old density bound at the corner, equation (17). -/
def oldDensityCorner (p a b : ℝ) : ℝ := (2 * a + 7 * b - 5 * p) / 2

/-- The fourfold normalized new length bound at the corner, equation (19). -/
def newLengthCorner (p a b : ℝ) : ℝ := 4 * a + 5 * b - 5 * p

/-- Common fourfold bound for the high-level old density and gcd rows, equation (20). -/
def Jextra (p a b : ℝ) : ℝ := (2 + 2 * nu) * a + (5 + 3 * nu) * b - (4 + 2 * nu) * p

def typeIZero (a j : ℝ) : ℝ := j - a

def typeIWeil (a b j t : ℝ) : ℝ := j + t + a / 2 - b

def factorDiagonal (j t : ℝ) : ℝ := (j - t) / 2

def factorZero (b j t : ℝ) : ℝ := j - t / 2 - b / 2

/-- The original directed spectral region of Paper 3. -/
def specRegion (a b : ℝ) : Prop :=
  1 < a + b ∧ 5 * a + 2 * b < 4 ∧ 2 * a + 9 * b < 6

/-- The directed branch supplied by the new density and gcd estimates. -/
def improvedRegion (a b : ℝ) : Prop :=
  1 < a + b ∧ 5 * a + 2 * b < 4 ∧ 2 * a + 7 * b < 5 ∧ 4 * a + 5 * b < 5

/-- The larger directed region, including the old branch. -/
def newRegion (a b : ℝ) : Prop := specRegion a b ∨ improvedRegion a b

/-! ## Poisson congruences and translated phase -/

/-- Relabel the original Poisson unit by its negative, as in (9).
The inverse-free form of the first new congruence is `r * (-d₀) ≡ m`. -/
theorem poisson_frequency_relabel (m m' c d₀ j₁ j₂ d₀inv : ℤ)
    (hinv : d₀inv * d₀ ≡ 1 [ZMOD c]) :
    (c * j₁ - m * d₀inv) * (-d₀) ≡ m [ZMOD c] ∧
      m' * d₀ - c * j₂ ≡ -(m' * (-d₀)) [ZMOD c] := by
  have hmul : m * (d₀inv * d₀) ≡ m * 1 [ZMOD c] := hinv.mul_left m
  constructor
  · apply Int.ModEq.trans _ (by simpa using hmul : m * (d₀inv * d₀) ≡ m [ZMOD c])
    exact Int.modEq_iff_dvd.mpr ⟨j₁ * d₀, by ring⟩
  · exact Int.modEq_iff_dvd.mpr ⟨j₂, by ring⟩

/-- Product restriction (10) for the inverse-free Poisson congruences,
including at non-unit values of the two input indices. -/
theorem poisson_product_dvd (m m' c d r s : ℤ)
    (hunit : d.gcd c = 1)
    (hr : r * d ≡ m [ZMOD c]) (hs : s ≡ -(m' * d) [ZMOD c]) :
    c * (Int.gcd (Int.gcd m m' : ℤ) c : ℤ) ∣ r * s + m * m' := by
  let g : ℤ := Int.gcd (Int.gcd m m' : ℤ) c
  change c * g ∣ r * s + m * m'
  have hgPair : g ∣ (Int.gcd m m' : ℤ) := Int.gcd_dvd_left _ _
  have hgC : g ∣ c := Int.gcd_dvd_right _ _
  have hgM : g ∣ m := hgPair.trans (Int.gcd_dvd_left _ _)
  have hgM' : g ∣ m' := hgPair.trans (Int.gcd_dvd_right _ _)
  have hgD : g.gcd d = 1 := by
    apply Nat.dvd_one.mp
    simpa [Int.gcd_comm c d, hunit] using (Int.gcd_dvd_gcd_of_dvd_left d hgC)
  have hgR : g ∣ r := by
    apply Int.dvd_of_dvd_mul_left_of_gcd_one _ hgD
    simpa using Int.dvd_sub hgM (hgC.trans hr.dvd)
  have hs' : c ∣ s + m' * d := by
    convert hs.symm.dvd using 1
    ring
  have h₁ : c * g ∣ r * (s + m' * d) := by
    rw [mul_comm r]
    exact mul_dvd_mul hs' hgR
  have h₂ : c * g ∣ m' * (m - r * d) := by
    rw [mul_comm m']
    exact mul_dvd_mul hr.dvd hgM'
  convert Int.dvd_add h₁ h₂ using 1
  ring

/-- The Poisson product in (10) is nonzero in case B. -/
theorem poisson_frequencies_ne_zero (m m' c d r s : ℤ)
    (hm : 0 < m) (hmc : m < c) (hm' : 0 < m') (hm'c : m' < c)
    (hunit : d.gcd c = 1)
    (hr : r * d ≡ m [ZMOD c]) (hs : s ≡ -(m' * d) [ZMOD c]) :
    r ≠ 0 ∧ s ≠ 0 ∧ r * s ≠ 0 := by
  have hr₀ : r ≠ 0 := by
    intro h
    have hc : c ∣ m := by simpa [h] using hr.dvd
    exact (not_le_of_gt hmc) (Int.le_of_dvd hm hc)
  have hs₀ : s ≠ 0 := by
    intro h
    have hc : c ∣ m' * d := by simpa [h] using hs.dvd
    have hc' : c ∣ m' := Int.dvd_of_dvd_mul_left_of_gcd_one hc (by simpa [Int.gcd_comm] using hunit)
    exact (not_le_of_gt hm'c) (Int.le_of_dvd hm' hc')
  exact ⟨hr₀, hs₀, mul_ne_zero hr₀ hs₀⟩

/-- Completing the square at the translated stationary point in (12). -/
theorem stationary_complete_square (σ w M₁ rShift sShift : ℝ) (hs : sShift ≠ 0)
    (hσ : σ ^ 2 = 1) :
    let w₀ := -σ * M₁ / sShift
    2 * σ * M₁ * w - rShift + sShift * w ^ 2 =
      sShift * (w - w₀) ^ 2 - (rShift * sShift + M₁ ^ 2) / sShift := by
  dsimp only
  field_simp [hs]
  linear_combination -M₁ ^ 2 * hσ

/-- The shifted loss of stationarity expressed through the product frequency. -/
theorem translated_frequency_identity (r s shift c z M₁ : ℝ) (hs : s ≠ 0)
    (hshift : s ≠ shift) (hc : c ≠ 0) (hr : r = (c * z - M₁ ^ 2) / s) :
    (r - shift) * (s - shift) + M₁ ^ 2 =
      c * (s - shift) / s * (z - shift / c * (s - M₁ ^ 2 / (s - shift))) := by
  rw [hr]
  field_simp [hs, sub_ne_zero.mpr hshift, hc]
  ring

/-! ### The ten-variable exponent certificate (§7)

The structure records the exact-scale constraints. The case-dependent bounds on
`Q0` are kept as hypotheses of the applicable density rows.
-/

structure Feasible (p a b : ℝ) where
  S : ℝ
  G : ℝ
  Q0 : ℝ
  U : ℝ
  Vd : ℝ
  RM : ℝ
  x : ℝ
  k : ℝ
  j : ℝ
  t : ℝ
  S_nonneg : 0 ≤ S
  G_nonneg : 0 ≤ G
  Q0_nonneg : 0 ≤ Q0
  U_nonneg : 0 ≤ U
  Vd_nonneg : 0 ≤ Vd
  RM_nonneg : 0 ≤ RM
  RM_le : RM ≤ p - S
  sum_le_t : S + G ≤ t
  x_nonneg : 0 ≤ x
  x_le : x ≤ j + t - S - G
  k_nonneg : 0 ≤ k
  k_le : k ≤ b + t - a - 2 * S - G
  j_nonneg : 0 ≤ j
  j_le : j ≤ cap p a b
  j_le_t : j ≤ t
  cutoff_le : cutoff p a b ≤ t
  t_le : t ≤ b / 2
  levelU_le : Q0 + U ≤ 2 * t - 2 * S - G
  levelV_le : Q0 + Vd ≤ 2 * t - 2 * S - G

namespace Feasible

variable {p a b : ℝ} (v : Feasible p a b)

def Q : ℝ := 2 * v.t - 2 * v.S - v.G

def x0 : ℝ := v.j + v.t - v.S - v.G

def k0 : ℝ := b + v.t - a - 2 * v.S - v.G

def Rf : ℝ := positivePart (v.j - v.t + v.S + v.G)

def m2 : ℝ := min (2 * v.j + v.Rf) (v.x + 2 * v.Rf)

def D1 : ℝ := positivePart ((p - v.S) / 2 - v.Q0)

def besselArgument : ℝ := 2 * (v.Q + b - v.t) - (p - v.S) - v.x - v.k

def B1 : ℝ := positivePart v.besselArgument

def prefactor : ℝ := 2 * (v.t - b - 2 * v.S - v.G)

def F : ℝ :=
  v.prefactor + 2 * (v.Q0 - v.Q) + v.U + v.Vd + v.D1 + 2 * nu * v.B1

def continuousFour : ℝ :=
  v.prefactor + 2 * v.j + v.Rf + v.k + positivePart (v.x - v.Q) + positivePart (v.k - v.Q)

def diagonalFour : ℝ := v.F + v.k - v.Vd + v.m2

def oldDensityFour : ℝ :=
  v.F + v.k - v.Vd + v.m2 + v.x + v.k - v.U - v.Vd - v.RM - v.Q0

def newLengthFour : ℝ :=
  v.F + 4 * v.j + v.k + v.x - v.U - v.Vd - v.RM - v.Q0

def newGcdFour : ℝ := v.F + 4 * v.j + v.G + 2 * v.k - 2 * v.Vd - v.Q0

def optimalX : ℝ := 2 * v.j - v.Rf

end Feasible

def diagonalEnvelope (p a b j t : ℝ) : ℝ :=
  2 * j + 3 * t - a - b + positivePart (p / 2 - 2 * t) +
    2 * nu * positivePart (cap p a b - j) + 2 * nu * positivePart (t - j)

def oldDensityEnvelope (p a b j t : ℝ) : ℝ :=
  3 * j + t - 2 * a + p / 2 + 2 * nu * positivePart (cap p a b - j)

def caseAEnvelope (p a b j t : ℝ) : ℝ :=
  4 * j + 2 * t - 2 * a + 2 * nu * positivePart (cap p a b - j)

def newLengthEnvelope (p a b j t : ℝ) : ℝ :=
  5 * j + 2 * t - a - b + 2 * nu * positivePart (cap p a b - j)

def extraEnvelope (p a b j t : ℝ) : ℝ :=
  4 * j + 2 * t - 2 * a + 2 * nu * positivePart (cap p a b + t)

section RowBounds

variable {p a b : ℝ}

private theorem row_pp_nonneg (x : ℝ) : 0 ≤ positivePart x := le_max_left _ _

private theorem row_le_pp (x : ℝ) : x ≤ positivePart x := le_max_right _ _

private theorem row_pp_mono {x y : ℝ} (h : x ≤ y) : positivePart x ≤ positivePart y :=
  max_le (le_max_left _ _) (h.trans (le_max_right _ _))

private theorem row_pp_le {x y : ℝ} (hx : x ≤ y) (hy : 0 ≤ y) : positivePart x ≤ y :=
  max_le hy hx

private theorem row_pp_displacement {x y d : ℝ} (h : x ≤ y + d) (hd : 0 ≤ d) :
    positivePart x ≤ positivePart y + d :=
  row_pp_le (by linarith [row_le_pp y]) (add_nonneg (row_pp_nonneg y) hd)

private theorem row_Rf_le_sum (v : Feasible p a b) : v.Rf ≤ v.S + v.G := by
  unfold Feasible.Rf
  exact row_pp_le (by linarith [v.j_le_t]) (add_nonneg v.S_nonneg v.G_nonneg)

private theorem row_m2_le (v : Feasible p a b) : v.m2 ≤ 2 * v.j + v.S + v.G := by
  have hm : v.m2 ≤ 2 * v.j + v.Rf := min_le_left _ _
  linarith [row_Rf_le_sum v]

private theorem row_bessel_top (v : Feasible p a b) :
    v.B1 ≤ positivePart (cap p a b - v.j) + ((v.x0 - v.x) + (v.k0 - v.k)) := by
  apply row_pp_displacement
  · unfold Feasible.besselArgument Feasible.Q Feasible.x0 Feasible.k0 cap
    linarith
  · exact add_nonneg (sub_nonneg.mpr v.x_le) (sub_nonneg.mpr v.k_le)

private theorem row_bessel_k (v : Feasible p a b) :
    v.B1 ≤ positivePart (cap p a b - v.j + v.x0 - v.x) + (v.k0 - v.k) := by
  apply row_pp_displacement
  · unfold Feasible.besselArgument Feasible.Q Feasible.x0 Feasible.k0 cap
    linarith
  · exact sub_nonneg.mpr v.k_le

private theorem row_bessel_extra (v : Feasible p a b) :
    v.B1 ≤ positivePart (cap p a b + v.t) + (v.k0 - v.k) := by
  apply row_pp_displacement
  · unfold Feasible.besselArgument Feasible.Q Feasible.k0 cap
    linarith [v.S_nonneg, v.G_nonneg, v.x_nonneg]
  · exact sub_nonneg.mpr v.k_le

/-- The continuous-spectrum row before and after maximizing its two frequencies. -/
theorem continuous_le (v : Feasible p a b) :
    v.continuousFour ≤ 2 * v.j + 3 * v.t - a - b + positivePart (b - a - v.t) := by
  have hx : positivePart (v.x - v.Q) ≤ v.S := by
    apply row_pp_le _ v.S_nonneg
    dsimp only [Feasible.Q]
    linarith [v.x_le, v.j_le_t]
  have hk : positivePart (v.k - v.Q) ≤ positivePart (b - a - v.t) := by
    apply row_pp_mono
    dsimp only [Feasible.Q]
    linarith [v.k_le]
  unfold Feasible.continuousFour Feasible.prefactor
  linarith [v.k_le, row_Rf_le_sum v, v.S_nonneg, v.G_nonneg]

/-- The continuous row is bounded by the first spectral branch. -/
theorem continuous_le_L1 (v : Feasible p a b) (ha : b / 2 < a) :
    v.continuousFour ≤ 4 * L1 p a b := by
  have hpp : positivePart (b - a - v.t) ≤ b / 2 - v.t :=
    row_pp_le (by linarith) (sub_nonneg.mpr v.t_le)
  have hj : v.j ≤ b / 2 := v.j_le_t.trans v.t_le
  have hc := v.j_le
  unfold cap at hc
  unfold L1 nu
  linarith [continuous_le v, v.t_le, row_pp_nonneg (p / 2 - b)]

private theorem row_optimal_gap (v : Feasible p a b) :
    v.x0 - v.optimalX = positivePart (v.t - v.S - v.G - v.j) := by
  unfold Feasible.x0 Feasible.optimalX Feasible.Rf positivePart
  by_cases h : v.t - v.S - v.G - v.j ≤ 0
  · rw [max_eq_left h, max_eq_right (show 0 ≤ v.j - v.t + v.S + v.G by linarith)]
    ring
  · rw [max_eq_right (le_of_lt (lt_of_not_ge h)),
      max_eq_left (show v.j - v.t + v.S + v.G ≤ 0 by linarith)]
    ring

/-- The diagonal-row optimizer lies in the allowed frequency interval. -/
theorem optimalX_mem (v : Feasible p a b) : 0 ≤ v.optimalX ∧ v.optimalX ≤ v.x0 := by
  constructor
  · have h : v.Rf ≤ v.j := by
      unfold Feasible.Rf
      exact row_pp_le (by linarith [v.sum_le_t]) v.j_nonneg
    unfold Feasible.optimalX
    linarith [v.j_nonneg]
  · linarith [row_optimal_gap v, row_pp_nonneg (v.t - v.S - v.G - v.j)]

private theorem row_optimal_value (v : Feasible p a b) :
    v.m2 + 2 * nu * positivePart (cap p a b - v.j + v.x0 - v.x) ≤
      2 * v.j + v.Rf + 2 * nu * positivePart (cap p a b - v.j + v.x0 - v.optimalX) := by
  by_cases h : v.x ≤ v.optimalX
  · have hpp : positivePart (cap p a b - v.j + v.x0 - v.x) ≤
        positivePart (cap p a b - v.j + v.x0 - v.optimalX) + (v.optimalX - v.x) :=
      row_pp_displacement (by linarith) (sub_nonneg.mpr h)
    have hm : v.m2 ≤ v.x + 2 * v.Rf := min_le_right _ _
    simp only [Feasible.optimalX] at hpp h ⊢
    unfold nu
    linarith
  · have hx : v.optimalX ≤ v.x := le_of_lt (lt_of_not_ge h)
    have hpp : positivePart (cap p a b - v.j + v.x0 - v.x) ≤
        positivePart (cap p a b - v.j + v.x0 - v.optimalX) := row_pp_mono (by linarith)
    have hm : v.m2 ≤ 2 * v.j + v.Rf := min_le_left _ _
    unfold nu
    linarith

private theorem row_optimal_bessel (v : Feasible p a b) :
    positivePart (cap p a b - v.j + v.x0 - v.optimalX) ≤
      positivePart (cap p a b - v.j) + positivePart (v.t - v.j) := by
  have hgap := row_optimal_gap v
  have hmono : positivePart (v.t - v.S - v.G - v.j) ≤ positivePart (v.t - v.j) :=
    row_pp_mono (by linarith [v.S_nonneg, v.G_nonneg])
  exact row_pp_displacement (by linarith) (row_pp_nonneg _)

private theorem row_diagonal_level (v : Feasible p a b) :
    2 * (v.Q0 - v.Q) + v.U + v.D1 ≤ positivePart (p / 2 - 2 * v.t) + 3 * v.S / 2 + v.G := by
  have hQ : v.Q0 + v.U ≤ v.Q := v.levelU_le
  have hd : 0 ≤ v.Q - v.Q0 := by linarith [v.U_nonneg]
  have hD : v.D1 ≤ positivePart ((p - v.S) / 2 - v.Q) + (v.Q - v.Q0) :=
    row_pp_displacement (by ring_nf; exact le_rfl) hd
  have hpp : positivePart ((p - v.S) / 2 - v.Q) ≤
      positivePart (p / 2 - 2 * v.t) + (3 * v.S / 2 + v.G) := by
    apply row_pp_displacement
    · unfold Feasible.Q
      linarith
    · linarith [v.S_nonneg, v.G_nonneg]
  linarith

/-- The common diagonal row, equation (16). -/
theorem diag_le (v : Feasible p a b) :
    v.diagonalFour ≤ diagonalEnvelope p a b v.j v.t := by
  have hB := row_bessel_k v
  have hopt := row_optimal_value v
  have hoptB := row_optimal_bessel v
  have hlevel := row_diagonal_level v
  have hRf := row_Rf_le_sum v
  have hk : v.k ≤ v.k0 := v.k_le
  unfold Feasible.diagonalFour Feasible.F Feasible.prefactor diagonalEnvelope
  simp only [Feasible.k0, nu] at hB hopt hk ⊢
  linarith only [hB, hopt, hoptB, hlevel, hRf, hk, v.S_nonneg, v.G_nonneg]

/-- At the corner in the draft the diagonal envelope equals `4 * L1`. -/
theorem diag_at_corner (hcap : cap p a b ≤ b / 2) :
    diagonalEnvelope p a b (cap p a b) (b / 2) = 4 * L1 p a b := by
  have h : 0 ≤ b / 2 - cap p a b := sub_nonneg.mpr hcap
  unfold diagonalEnvelope L1
  rw [sub_self, show p / 2 - 2 * (b / 2) = p / 2 - b by ring]
  rw [show positivePart (0 : ℝ) = 0 by simp [positivePart],
    show positivePart (b / 2 - cap p a b) = b / 2 - cap p a b from max_eq_right h]
  unfold cap
  ring

/-- The retained diagonal row is bounded by the first spectral branch. -/
theorem diag_le_L1 (v : Feasible p a b) : v.diagonalFour ≤ 4 * L1 p a b := by
  have hp : positivePart (p / 2 - 2 * v.t) ≤
      positivePart (p / 2 - b) + (b - 2 * v.t) :=
    row_pp_displacement (by linarith) (by linarith [v.t_le])
  have hc : 0 ≤ cap p a b - v.j := sub_nonneg.mpr v.j_le
  have ht : 0 ≤ v.t - v.j := sub_nonneg.mpr v.j_le_t
  have h := diag_le v
  unfold diagonalEnvelope at h
  rw [show positivePart (cap p a b - v.j) = cap p a b - v.j from max_eq_right hc,
    show positivePart (v.t - v.j) = v.t - v.j from max_eq_right ht] at h
  simp only [cap] at hc h
  unfold L1 nu at *
  linarith only [hp, hc, h, v.t_le]

/-- The lower-level old density row and its corner, equation (17). -/
theorem old_density_low (v : Feasible p a b) (hq : v.Q0 ≤ (p - v.S) / 2) :
    v.oldDensityFour ≤ oldDensityEnvelope p a b v.j v.t ∧
      oldDensityEnvelope p a b v.j v.t ≤ oldDensityCorner p a b := by
  have hD : v.D1 = (p - v.S) / 2 - v.Q0 := max_eq_right (sub_nonneg.mpr hq)
  have hB := row_bessel_top v
  have hm := row_m2_le v
  have hx := v.x_le
  have hk := v.k_le
  constructor
  · unfold Feasible.oldDensityFour Feasible.F Feasible.prefactor Feasible.Q oldDensityEnvelope
    rw [hD]
    simp only [Feasible.x0, Feasible.k0, nu] at hB ⊢
    linarith only [hB, hm, hx, hk, v.S_nonneg, v.G_nonneg, v.Vd_nonneg, v.RM_nonneg]
  · have hj : 0 ≤ cap p a b - v.j := sub_nonneg.mpr v.j_le
    unfold oldDensityEnvelope oldDensityCorner
    rw [show positivePart (cap p a b - v.j) = cap p a b - v.j from max_eq_right hj]
    simp only [cap, nu] at hj ⊢
    linarith only [hj, v.t_le]

/-- The higher-level old density row in Case A, equation (18). -/
theorem old_density_high_A (v : Feasible p a b) (hq : (p - v.S) / 2 < v.Q0)
    (hA : v.Q0 ≤ v.x - v.U - v.RM) :
    v.oldDensityFour ≤ caseAEnvelope p a b v.j v.t := by
  have hD : v.D1 = 0 := max_eq_left (sub_nonpos.mpr hq.le)
  have hB := row_bessel_top v
  have hm := row_m2_le v
  have hx := v.x_le
  have hk := v.k_le
  unfold Feasible.oldDensityFour Feasible.F Feasible.prefactor Feasible.Q caseAEnvelope
  rw [hD]
  simp only [Feasible.x0, Feasible.k0, nu] at hB ⊢
  linarith only [hB, hm, hx, hk, hA, v.S_nonneg, v.G_nonneg, v.U_nonneg,
    v.Vd_nonneg, v.RM_nonneg]

/-- The new length row and its corner in Case B, equation (19). -/
theorem new_length (v : Feasible p a b) (hq : (p - v.S) / 2 < v.Q0) :
    v.newLengthFour ≤ newLengthEnvelope p a b v.j v.t ∧
      newLengthEnvelope p a b v.j v.t ≤ newLengthCorner p a b := by
  have hD : v.D1 = 0 := max_eq_left (sub_nonpos.mpr hq.le)
  have hB := row_bessel_top v
  have hx := v.x_le
  have hk := v.k_le
  have hQ : v.Q0 ≤ v.Q := by
    unfold Feasible.Q
    linarith [v.levelU_le, v.U_nonneg]
  constructor
  · unfold Feasible.newLengthFour Feasible.F Feasible.prefactor newLengthEnvelope
    rw [hD]
    simp only [Feasible.Q, Feasible.x0, Feasible.k0, nu] at hB hQ ⊢
    linarith only [hB, hx, hk, hQ, v.S_nonneg, v.G_nonneg, v.RM_nonneg]
  · have hj : 0 ≤ cap p a b - v.j := sub_nonneg.mpr v.j_le
    unfold newLengthEnvelope newLengthCorner
    rw [show positivePart (cap p a b - v.j) = cap p a b - v.j from max_eq_right hj]
    simp only [cap, nu] at hj ⊢
    linarith only [hj, v.t_le]

/-- The new gcd row is bounded by the common envelope for (20). -/
theorem new_gcd_le (v : Feasible p a b) (hq : (p - v.S) / 2 < v.Q0) :
    v.newGcdFour ≤ extraEnvelope p a b v.j v.t := by
  have hD : v.D1 = 0 := max_eq_left (sub_nonpos.mpr hq.le)
  have hB := row_bessel_extra v
  have hk := v.k_le
  unfold Feasible.newGcdFour Feasible.F Feasible.prefactor extraEnvelope
  rw [hD]
  simp only [Feasible.Q, Feasible.k0, nu] at hB ⊢
  linarith only [hB, hk, v.levelU_le, v.S_nonneg, v.G_nonneg, v.Vd_nonneg]

/-- The Case A envelope is also bounded by the common envelope for (20). -/
theorem old_density_high_A_le_extra (v : Feasible p a b) (hq : (p - v.S) / 2 < v.Q0)
    (hA : v.Q0 ≤ v.x - v.U - v.RM) :
    v.oldDensityFour ≤ extraEnvelope p a b v.j v.t := by
  have hpp : positivePart (cap p a b - v.j) ≤ positivePart (cap p a b + v.t) :=
    row_pp_mono (by linarith [v.j_nonneg, v.j_le_t])
  have h := old_density_high_A v hq hA
  unfold caseAEnvelope at h
  unfold extraEnvelope nu at *
  linarith only [hpp, h]

/-- The corner identity in (20), under the stated nonnegativity condition. -/
theorem extra_at_corner (hcap : 0 ≤ cap p a b + b / 2) :
    extraEnvelope p a b (cap p a b) (b / 2) = Jextra p a b := by
  unfold extraEnvelope Jextra
  rw [show positivePart (cap p a b + b / 2) = cap p a b + b / 2 from max_eq_right hcap]
  unfold cap
  ring

/-- Monotonicity reduces the common envelope to the corner in (20). -/
theorem extra_le_Jextra (v : Feasible p a b) (hcap : 0 ≤ cap p a b + b / 2) :
    extraEnvelope p a b v.j v.t ≤ Jextra p a b := by
  rw [← extra_at_corner hcap]
  have hpp : positivePart (cap p a b + v.t) ≤ positivePart (cap p a b + b / 2) :=
    row_pp_mono (by linarith [v.t_le])
  unfold extraEnvelope nu
  linarith only [hpp, v.j_le, v.t_le]

end RowBounds

/-! ## Parent margins and contraction under sub-blocks -/

/-- The positive linear combination for the extra discrete row, equation (20). -/
theorem Jextra_positive_decomposition (p a b : ℝ) :
    Jextra p a b + (4 + 2 * nu) * p =
      ((2 + 4 * nu) / 9) * (4 * a + 5 * b) +
        ((5 + nu) / 9) * (2 * a + 7 * b) := by
  unfold Jextra
  ring

theorem Jextra_parent_margin (a b : ℝ)
    (hLength : 4 * a + 5 * b ≤ 5) (hDensity : 2 * a + 7 * b ≤ 5) :
    Jextra 1 a b ≤ -(5 / 192) ∧ Jextra 1 a b < 0 := by
  have h := Jextra_positive_decomposition 1 a b
  norm_num [nu] at h
  constructor <;> linarith

theorem L1_parent_high_formula (a b : ℝ) (hb : 1 / 2 ≤ b) :
    256 * L1 1 a b = 50 * a + 153 * b - 114 := by
  have h : (1 : ℝ) / 2 - b ≤ 0 := by linarith
  unfold L1 positivePart nu
  rw [max_eq_left h]
  ring

theorem L1_high_positive_decomposition (a b : ℝ) :
    50 * a + 153 * b =
      (22 / 9) * (4 * a + 5 * b) + (181 / 9) * (2 * a + 7 * b) := by
  ring

theorem L1_parent_high_margin (a b : ℝ) (hb : 1 / 2 ≤ b)
    (hLength : 4 * a + 5 * b ≤ 5) (hDensity : 2 * a + 7 * b ≤ 5) :
    L1 1 a b ≤ -(11 / 2304) := by
  linarith [L1_parent_high_formula a b hb, L1_high_positive_decomposition a b]

theorem low_density_parent_margins (a b : ℝ) (hb : b ≤ 1 / 2)
    (hShort : 5 * a + 2 * b ≤ 4) :
    L1 1 a b ≤ -(15 / 512) ∧ L2 1 a b ≤ -(3 / 80) := by
  have h : 0 ≤ (1 : ℝ) / 2 - b := by linarith
  unfold L1 L2 positivePart nu
  rw [max_eq_right h]
  constructor <;> linarith

theorem cutoff_parent_clearance (a b : ℝ) (h : newRegion a b) :
    0 < cutoffA 1 a b - cap 1 a b ∧
      0 < cutoffB b - cap 1 a b ∧
      0 < cutoff 1 a b - cap 1 a b := by
  have hParent : 1 < a + b ∧ 5 * a + 2 * b < 4 ∧ b < 3 / 5 := by
    rcases h with hOld | hNew
    · obtain ⟨hSum, hShort, hSpectral⟩ := hOld
      exact ⟨hSum, hShort, by linarith⟩
    · obtain ⟨hSum, hShort, hDensity, _⟩ := hNew
      exact ⟨hSum, hShort, by linarith⟩
  obtain ⟨_, hShort, hb⟩ := hParent
  have hA : 0 < cutoffA 1 a b - cap 1 a b := by
    unfold cutoffA cap
    linarith
  have hB : 0 < cutoffB b - cap 1 a b := by
    unfold cutoffB cap
    by_cases ha : 1 / 2 ≤ a
    · linarith
    · linarith [lt_of_not_ge ha]
  refine ⟨hA, hB, ?_⟩
  unfold cutoff
  apply sub_pos.mpr
  exact lt_min (sub_pos.mp hB) (sub_pos.mp hA)

theorem improved_parent_row_margins (a b : ℝ) (h : improvedRegion a b) :
    oldDensityCorner 1 a b < 0 ∧ newLengthCorner 1 a b < 0 ∧
      Jextra 1 a b ≤ -(5 / 192) ∧ L1 1 a b < 0 := by
  obtain ⟨_, hShort, hDensity, hLength⟩ := h
  refine ⟨?_, ?_, (Jextra_parent_margin a b hLength.le hDensity.le).1, ?_⟩
  · unfold oldDensityCorner
    linarith
  · unfold newLengthCorner
    linarith
  · by_cases hb : 1 / 2 ≤ b
    · linarith [L1_parent_high_margin a b hb hLength.le hDensity.le]
    · exact lt_of_le_of_lt (low_density_parent_margins a b (le_of_not_ge hb) hShort.le).1
        (by norm_num)

theorem spectral_parent_row_margins (a b : ℝ) (h : specRegion a b) :
    L1 1 a b ≤ -(27 / 2624) ∧ L2 1 a b < 0 := by
  obtain ⟨_, hShort, hSpectral⟩ := h
  by_cases hb : 1 / 2 ≤ b
  · constructor
    · linarith [L1_parent_high_formula a b hb]
    · have h : (1 : ℝ) / 2 - b ≤ 0 := by linarith
      unfold L2 positivePart
      rw [max_eq_left h]
      linarith
  · obtain ⟨hL1, hL2⟩ := low_density_parent_margins a b (le_of_not_ge hb) hShort.le
    constructor <;> linarith

theorem cutoffA_subblock_identity (a b ell mu delta : ℝ) :
    cutoffA (1 - delta) (a - ell - delta) (b - mu - delta) -
        cap (1 - delta) (a - ell - delta) (b - mu - delta) =
      cutoffA 1 a b - cap 1 a b + (5 * ell / 3 + 2 * mu / 3 + delta) := by
  unfold cutoffA cap
  ring

theorem cutoffB_subblock_identity (a b ell mu delta : ℝ) :
    cutoffB (b - mu - delta) - cap (1 - delta) (a - ell - delta) (b - mu - delta) =
      cutoffB b - cap 1 a b + (ell + 2 * mu / 3 + 2 * delta / 3) := by
  unfold cutoffB cap
  ring

theorem cutoff_clearance_subblock (a b ell mu delta : ℝ)
    (hEll : 0 ≤ ell) (hMu : 0 ≤ mu) (hDelta : 0 ≤ delta) :
    cutoff 1 a b - cap 1 a b ≤
      cutoff (1 - delta) (a - ell - delta) (b - mu - delta) -
        cap (1 - delta) (a - ell - delta) (b - mu - delta) := by
  let parentClearance := cutoff 1 a b - cap 1 a b
  have hA : parentClearance ≤ cutoffA 1 a b - cap 1 a b := by
    unfold parentClearance cutoff
    exact sub_le_sub_right (min_le_right _ _) _
  have hB : parentClearance ≤ cutoffB b - cap 1 a b := by
    unfold parentClearance cutoff
    exact sub_le_sub_right (min_le_left _ _) _
  change parentClearance ≤ _
  unfold cutoff
  rw [le_sub_iff_add_le]
  apply le_min
  · linarith [cutoffB_subblock_identity a b ell mu delta]
  · linarith [cutoffA_subblock_identity a b ell mu delta]

private theorem margin_positivePart_add_le (x y : ℝ) (hy : 0 ≤ y) :
    positivePart (x + y) ≤ positivePart x + y := by
  have h0 : 0 ≤ positivePart x := le_max_left _ _
  have hx : x ≤ positivePart x := le_max_right _ _
  change max 0 (x + y) ≤ positivePart x + y
  exact max_le (by linarith) (by linarith)

theorem spectral_branches_subblock (a b ell mu delta : ℝ)
    (_hEll : 0 ≤ ell) (hMu : 0 ≤ mu) (hDelta : 0 ≤ delta) :
    L1 (1 - delta) (a - ell - delta) (b - mu - delta) ≤
        L1 1 a b - 25 * ell / 128 - 89 * mu / 256 - 57 * delta / 256 ∧
      L2 (1 - delta) (a - ell - delta) (b - mu - delta) ≤
        L2 1 a b - ell / 4 - 7 * mu / 8 - delta / 2 := by
  have hDensity := margin_positivePart_add_le (1 / 2 - b) (mu + delta / 2) (by linarith)
  have hArg : (1 - delta) / 2 - (b - mu - delta) = 1 / 2 - b + (mu + delta / 2) := by
    ring
  unfold L1 L2 nu
  rw [hArg]
  constructor <;> linarith

theorem spectral_branches_subblock_mono (a b ell mu delta : ℝ)
    (hEll : 0 ≤ ell) (hMu : 0 ≤ mu) (hDelta : 0 ≤ delta) :
    L1 (1 - delta) (a - ell - delta) (b - mu - delta) ≤ L1 1 a b ∧
      L2 (1 - delta) (a - ell - delta) (b - mu - delta) ≤ L2 1 a b := by
  obtain ⟨hL1, hL2⟩ := spectral_branches_subblock a b ell mu delta hEll hMu hDelta
  constructor <;> linarith

theorem affine_rows_subblock_identities (a b ell mu delta : ℝ) :
    oldDensityCorner (1 - delta) (a - ell - delta) (b - mu - delta) =
        oldDensityCorner 1 a b - ell - 7 * mu / 2 - 2 * delta ∧
      newLengthCorner (1 - delta) (a - ell - delta) (b - mu - delta) =
        newLengthCorner 1 a b - 4 * ell - 5 * mu - 4 * delta ∧
      Jextra (1 - delta) (a - ell - delta) (b - mu - delta) =
        Jextra 1 a b - (2 + 2 * nu) * ell - (5 + 3 * nu) * mu - (3 + 3 * nu) * delta := by
  unfold oldDensityCorner newLengthCorner Jextra
  exact ⟨by ring, by ring, by ring⟩

theorem affine_rows_subblock (a b ell mu delta : ℝ)
    (hEll : 0 ≤ ell) (hMu : 0 ≤ mu) (hDelta : 0 ≤ delta) :
    oldDensityCorner (1 - delta) (a - ell - delta) (b - mu - delta) ≤
        oldDensityCorner 1 a b ∧
      newLengthCorner (1 - delta) (a - ell - delta) (b - mu - delta) ≤
        newLengthCorner 1 a b ∧
      Jextra (1 - delta) (a - ell - delta) (b - mu - delta) ≤ Jextra 1 a b := by
  obtain ⟨hOld, hLen, hExtra⟩ := affine_rows_subblock_identities a b ell mu delta
  norm_num [nu] at hExtra
  exact ⟨by linarith, by linarith, by linarith⟩

theorem improved_subblock_row_margins (a b ell mu delta : ℝ)
    (hParent : improvedRegion a b) (hEll : 0 ≤ ell) (hMu : 0 ≤ mu) (hDelta : 0 ≤ delta) :
    let p := 1 - delta
    let a' := a - ell - delta
    let b' := b - mu - delta
    0 < cutoff p a' b' - cap p a' b' ∧ L1 p a' b' < 0 ∧
      oldDensityCorner p a' b' < 0 ∧ newLengthCorner p a' b' < 0 ∧
      Jextra p a' b' ≤ -(5 / 192) := by
  obtain ⟨hOld, hLen, hExtra, hL1⟩ := improved_parent_row_margins a b hParent
  obtain ⟨hOldSub, hLenSub, hExtraSub⟩ := affine_rows_subblock a b ell mu delta hEll hMu hDelta
  exact ⟨lt_of_lt_of_le (cutoff_parent_clearance a b (Or.inr hParent)).2.2
      (cutoff_clearance_subblock a b ell mu delta hEll hMu hDelta),
    lt_of_le_of_lt (spectral_branches_subblock_mono a b ell mu delta hEll hMu hDelta).1 hL1,
    lt_of_le_of_lt hOldSub hOld, lt_of_le_of_lt hLenSub hLen, le_trans hExtraSub hExtra⟩

/-! ## Balanced saving and the boundary (a+b=1) -/

theorem balanced_spectral_corner_values (eta : ℝ) (hEta : eta ≤ 1 / 18) :
    let a : ℝ := 5 / 9 - eta
    oldDensityCorner 1 a a / 4 = -(9 * eta / 8) ∧
      newLengthCorner 1 a a / 4 = -(9 * eta / 4) ∧
      L1 1 a a = -(11 / 2304) - 203 * eta / 256 ∧
      Jextra 1 a a / 4 = -(5 / 768) - (7 + 5 * nu) * eta / 4 ∧
      typeIWeil a a (cap 1 a a) (cutoff 1 a a) = -(1 / 54) - 7 * eta / 6 ∧
      factorDiagonal (cap 1 a a) (cutoff 1 a a) = -(1 / 54) - 7 * eta / 6 := by
  dsimp
  have hb : (1 : ℝ) / 2 ≤ 5 / 9 - eta := by linarith
  have hL1 := L1_parent_high_formula (5 / 9 - eta) (5 / 9 - eta) hb
  have hCut : cutoffA 1 (5 / 9 - eta) (5 / 9 - eta) ≤ cutoffB (5 / 9 - eta) := by
    unfold cutoffA cutoffB
    linarith
  unfold oldDensityCorner newLengthCorner Jextra typeIWeil factorDiagonal cap cutoff
  rw [min_eq_right hCut]
  unfold cutoffA
  refine ⟨by ring, by ring, by linarith, ?_, by ring, by ring⟩
  unfold nu
  ring

theorem balanced_nine_eighths_saving (eta : ℝ) (hEta : 0 < eta) (hRange : eta ≤ 1 / 99) :
    let a : ℝ := 5 / 9 - eta
    oldDensityCorner 1 a a / 4 = -(9 * eta / 8) ∧
      newLengthCorner 1 a a / 4 = -(9 * eta / 4) ∧
      newLengthCorner 1 a a / 4 < -(9 * eta / 8) ∧
      -(9 * eta / 8) - L1 1 a a ≥ 1 / 704 ∧
      L1 1 a a < -(9 * eta / 8) ∧
      Jextra 1 a a / 4 < -(9 * eta / 8) ∧
      typeIWeil a a (cap 1 a a) (cutoff 1 a a) < -(9 * eta / 8) ∧
      factorDiagonal (cap 1 a a) (cutoff 1 a a) < -(9 * eta / 8) := by
  obtain ⟨hOld, hLen, hL1, hExtra, hType, hDiag⟩ :=
    balanced_spectral_corner_values eta (by linarith)
  dsimp
  norm_num [nu] at hExtra
  exact ⟨hOld, hLen, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩

theorem balanced_half_corner (eta : ℝ) (hEta : eta = 1 / 18) :
    let a : ℝ := 5 / 9 - eta
    a = 1 / 2 ∧ cap 1 a a = 0 ∧ cutoff 1 a a = 1 / 6 ∧
      typeIZero a (cap 1 a a) = -(1 / 2) ∧
      typeIWeil a a (cap 1 a a) (cutoff 1 a a) = -(1 / 12) ∧
      factorDiagonal (cap 1 a a) (cutoff 1 a a) = -(1 / 12) ∧
      factorZero a (cap 1 a a) (cutoff 1 a a) = -(1 / 3) ∧
      L1 1 a a = -(25 / 512) ∧ L2 1 a a = -(1 / 16) := by
  subst eta
  norm_num [cap, cutoff, cutoffA, cutoffB, typeIZero, typeIWeil, factorDiagonal, factorZero,
    L1, L2, positivePart, nu, min_def, max_def]

theorem balanced_subcritical_exponent (eta : ℝ) (hLower : 1 / 18 < eta)
    (hUpper : eta < 5 / 9) :
    0 < (5 / 9 - eta) ∧
      2 * (5 / 9 - eta) - 1 = 1 / 9 - 2 * eta ∧ 1 / 9 - 2 * eta < 0 := by
  exact ⟨by linarith, by ring, by linarith⟩

/-! ### The directed boundary and the effect of interchanging the cutoffs -/

/-- The upper envelope of the original and improved directed branches. -/
def directedUpper (a : ℝ) : ℝ :=
  min ((4 - 5 * a) / 2) (max ((6 - 2 * a) / 9) (min ((5 - 2 * a) / 7) ((5 - 4 * a) / 5)))

/-- The four affine pieces in §8, in increasing order of the outer exponent. -/
def piecewiseUpper (a : ℝ) : ℝ :=
  if a ≤ 5 / 9 then (5 - 2 * a) / 7
  else if a ≤ 15 / 26 then (5 - 4 * a) / 5
  else if a ≤ 24 / 41 then (6 - 2 * a) / 9
  else (4 - 5 * a) / 2

theorem spec_region_subset_new {a b : ℝ} (h : specRegion a b) : newRegion a b := Or.inl h

theorem new_region_iff_directed_upper (a b : ℝ) :
    newRegion a b ↔ 1 - a < b ∧ b < directedUpper a := by
  simp only [newRegion, specRegion, improvedRegion, directedUpper, lt_min_iff, lt_max_iff]
  constructor
  · rintro (⟨hsum, ha, hold⟩ | ⟨hsum, ha, hnew₁, hnew₂⟩)
    · exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
    · exact ⟨by linarith, by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨hsum, ha, hold | ⟨hnew₁, hnew₂⟩⟩
    · exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem directed_upper_eq_piecewise (a : ℝ) : directedUpper a = piecewiseUpper a := by
  unfold directedUpper piecewiseUpper
  split_ifs with h₁ h₂ h₃
  · rw [min_eq_left (show (5 - 2 * a) / 7 ≤ (5 - 4 * a) / 5 by linarith),
      max_eq_right (show (6 - 2 * a) / 9 ≤ (5 - 2 * a) / 7 by linarith),
      min_eq_right (show (5 - 2 * a) / 7 ≤ (4 - 5 * a) / 2 by linarith)]
  · rw [min_eq_right (show (5 - 4 * a) / 5 ≤ (5 - 2 * a) / 7 by linarith),
      max_eq_right (show (6 - 2 * a) / 9 ≤ (5 - 4 * a) / 5 by linarith),
      min_eq_right (show (5 - 4 * a) / 5 ≤ (4 - 5 * a) / 2 by linarith)]
  · rw [min_eq_right (show (5 - 4 * a) / 5 ≤ (5 - 2 * a) / 7 by linarith),
      max_eq_left (show (5 - 4 * a) / 5 ≤ (6 - 2 * a) / 9 by linarith),
      min_eq_right (show (6 - 2 * a) / 9 ≤ (4 - 5 * a) / 2 by linarith)]
  · rw [min_eq_right (show (5 - 4 * a) / 5 ≤ (5 - 2 * a) / 7 by linarith),
      max_eq_left (show (5 - 4 * a) / 5 ≤ (6 - 2 * a) / 9 by linarith),
      min_eq_left (show (4 - 5 * a) / 2 ≤ (6 - 2 * a) / 9 by linarith)]

theorem new_region_iff_four_pieces (a b : ℝ) :
    newRegion a b ↔ 2 / 5 < a ∧ a < 2 / 3 ∧ 1 - a < b ∧ b < piecewiseUpper a := by
  constructor
  · intro h
    have hUpper := (new_region_iff_directed_upper a b).mp h
    rw [directed_upper_eq_piecewise] at hUpper
    rcases h with ⟨hsum, hA, hO⟩ | ⟨hsum, hA, hI, _⟩
    · exact ⟨by linarith, by linarith, hUpper⟩
    · exact ⟨by linarith, by linarith, hUpper⟩
  · rintro ⟨_, _, hsum, hUpper⟩
    rw [← directed_upper_eq_piecewise] at hUpper
    exact (new_region_iff_directed_upper a b).mpr ⟨hsum, hUpper⟩

/-- A region with both orientations of the divisor cutoffs allowed. -/
def symmetricRegion (region : ℝ → ℝ → Prop) (a b : ℝ) : Prop := region a b ∨ region b a

/-- Points gained after symmetrizing both the new and the old regions. -/
def addedRegion (a b : ℝ) : Prop :=
  symmetricRegion newRegion a b ∧ ¬symmetricRegion specRegion a b

/-- The added region on the side where the outer exponent is at least the inner one. -/
def rightAdded (a b : ℝ) : Prop :=
  6 / 11 ≤ a ∧ a < 15 / 26 ∧ (6 - 2 * a) / 9 ≤ b ∧ b < (5 - 4 * a) / 5 ∧ b ≤ a

private theorem spec_swap_of_ordered {a b : ℝ} (hOrder : b ≤ a) (h : specRegion b a) :
    specRegion a b := by
  rcases h with ⟨hSum, _, hOld⟩
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem new_swap_of_ordered {a b : ℝ} (hOrder : b ≤ a) (h : newRegion b a) :
    newRegion a b := by
  rcases h with h | ⟨hSum, _, hNew₁, hNew₂⟩
  · exact Or.inl (spec_swap_of_ordered hOrder h)
  · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem added_swap {a b : ℝ} : addedRegion a b → addedRegion b a := by
  rintro ⟨hNew, hOld⟩
  exact ⟨hNew.symm, fun h => hOld h.symm⟩

theorem added_of_ordered_iff {a b : ℝ} (hOrder : b ≤ a) :
    addedRegion a b ↔ rightAdded a b := by
  constructor
  · rintro ⟨hNew, hOld⟩
    have hDirect := hNew.elim id (new_swap_of_ordered hOrder)
    rcases hDirect with h | ⟨hSum, hA, _, hTop⟩
    · exact (hOld (Or.inl h)).elim
    have hBottom : 6 ≤ 2 * a + 9 * b := by
      by_contra! h
      exact hOld (Or.inl ⟨hSum, hA, h⟩)
    exact ⟨by linarith, by linarith, by linarith, by linarith, hOrder⟩
  · rintro ⟨hStart, hEnd, hBottom, hTop, _⟩
    have hNew₁ : 2 * a + 7 * b < 5 := by
      rcases lt_or_ge a (5 / 9 : ℝ) with h | h
      · linarith
      · linarith
    have hNew : improvedRegion a b :=
      ⟨by linarith, by linarith, hNew₁, by linarith⟩
    refine ⟨Or.inl (Or.inr hNew), ?_⟩
    intro hOld
    have hDirect := hOld.elim id (spec_swap_of_ordered hOrder)
    linarith [hDirect.2.2]

theorem symmetric_difference_iff (a b : ℝ) :
    addedRegion a b ↔ rightAdded a b ∨ rightAdded b a := by
  constructor
  · intro h
    rcases le_total b a with hOrder | hOrder
    · exact Or.inl ((added_of_ordered_iff hOrder).mp h)
    · exact Or.inr ((added_of_ordered_iff hOrder).mp (added_swap h))
  · rintro (h | h)
    · exact (added_of_ordered_iff h.2.2.2.2).mpr h
    · exact added_swap ((added_of_ordered_iff h.2.2.2.2).mpr h)

theorem old_balanced_boundary_is_added : addedRegion (6 / 11) (6 / 11) := by
  apply (symmetric_difference_iff _ _).mpr
  exact Or.inl (by norm_num [rightAdded])

theorem spec_region_proper_subset :
    {ab : ℝ × ℝ | specRegion ab.1 ab.2} ⊂ {ab : ℝ × ℝ | newRegion ab.1 ab.2} := by
  have hSubset : {ab : ℝ × ℝ | specRegion ab.1 ab.2} ⊆ {ab : ℝ × ℝ | newRegion ab.1 ab.2} :=
    fun _ h => spec_region_subset_new h
  apply (Set.ssubset_iff_of_subset hSubset).mpr
  exact ⟨(6 / 11, 6 / 11), old_balanced_boundary_is_added.1.elim id id,
    fun h => old_balanced_boundary_is_added.2 (Or.inl h)⟩

theorem symmetric_balanced_iff (a : ℝ) :
    symmetricRegion newRegion a a ↔ 1 / 2 < a ∧ a < 5 / 9 := by
  simp only [symmetricRegion, or_self, newRegion, specRegion, improvedRegion]
  constructor
  · rintro (⟨hSum, _, hOld⟩ | ⟨hSum, _, _, hNew⟩)
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  · rintro ⟨hLow, hHigh⟩
    exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem balanced_in_new_region {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 18) :
    newRegion (5 / 9 - η) (5 / 9 - η) := by
  have h := (symmetric_balanced_iff (5 / 9 - η)).mpr ⟨by linarith, by linarith⟩
  exact h.elim id id

theorem balanced_endpoint_excluded : ¬symmetricRegion newRegion (5 / 9) (5 / 9) := by
  intro h
  exact (lt_irrefl _) ((symmetric_balanced_iff _).mp h).2

theorem balanced_supremum : IsLUB {a : ℝ | symmetricRegion newRegion a a} (5 / 9) := by
  have hSet : {a : ℝ | symmetricRegion newRegion a a} = Set.Ioo (1 / 2) (5 / 9) := by
    ext a
    exact symmetric_balanced_iff a
  rw [hSet]
  exact isLUB_Ioo (by norm_num)

theorem balanced_complementary_infimum :
    IsGLB {θ : ℝ | symmetricRegion newRegion (1 - θ) (1 - θ)} (4 / 9) := by
  have hSet : {θ : ℝ | symmetricRegion newRegion (1 - θ) (1 - θ)} = Set.Ioo (4 / 9) (1 / 2) := by
    ext θ
    change symmetricRegion newRegion (1 - θ) (1 - θ) ↔ 4 / 9 < θ ∧ θ < 1 / 2
    rw [symmetric_balanced_iff]
    constructor
    · rintro ⟨hLow, hHigh⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hLow, hHigh⟩
      exact ⟨by linarith, by linarith⟩
  rw [hSet]
  exact isGLB_Ioo (by norm_num)

/-! ### Applying the exact exponent rows to retained subblocks -/

private theorem subblock_spectral_geometry {a b ell mu delta : ℝ}
    (hParent : improvedRegion a b) (hEll : 0 ≤ ell) (hMu : 0 ≤ mu) (hDelta : 0 ≤ delta)
    (v : Feasible (1 - delta) (a - ell - delta) (b - mu - delta)) :
    (b - mu - delta) / 2 < a - ell - delta ∧
      0 ≤ cap (1 - delta) (a - ell - delta) (b - mu - delta) + (b - mu - delta) / 2 := by
  obtain ⟨hSum, hShort, hDensity, _⟩ := hParent
  have hc : 0 ≤ cap (1 - delta) (a - ell - delta) (b - mu - delta) :=
    v.j_nonneg.trans v.j_le
  unfold cap at hc ⊢
  constructor <;> linarith

/-- All applicable spectral rows are negative on the exact retained subblocks
of the improved branch. The last two rows use the estimate from Case B. -/
theorem improved_subblock_spectral_bounds {a b ell mu delta : ℝ}
    (hParent : improvedRegion a b) (hEll : 0 ≤ ell) (hMu : 0 ≤ mu) (hDelta : 0 ≤ delta)
    (v : Feasible (1 - delta) (a - ell - delta) (b - mu - delta)) :
    v.continuousFour < 0 ∧ v.diagonalFour < 0 ∧
      (v.Q0 ≤ ((1 - delta) - v.S) / 2 → v.oldDensityFour < 0) ∧
      (((1 - delta) - v.S) / 2 < v.Q0 →
        (v.Q0 ≤ v.x - v.U - v.RM → v.oldDensityFour < 0) ∧
        v.newLengthFour < 0 ∧ v.newGcdFour < 0) := by
  obtain ⟨ha, hcap⟩ := subblock_spectral_geometry hParent hEll hMu hDelta v
  obtain ⟨_, hL1, hOld, hLength, hExtra⟩ :=
    improved_subblock_row_margins a b ell mu delta hParent hEll hMu hDelta
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [continuous_le_L1 v ha, hL1]
  · linarith only [diag_le_L1 v, hL1]
  · intro hq
    obtain ⟨hRow, hCorner⟩ := old_density_low v hq
    exact lt_of_le_of_lt (hRow.trans hCorner) hOld
  · intro hq
    have hCommon := extra_le_Jextra v hcap
    refine ⟨?_, ?_, ?_⟩
    · intro hA
      linarith only [old_density_high_A_le_extra v hq hA, hCommon, hExtra]
    · obtain ⟨hRow, hCorner⟩ := new_length v hq
      exact lt_of_le_of_lt (hRow.trans hCorner) hLength
    · linarith only [new_gcd_le v hq, hCommon, hExtra]

/-- The saving survives all exact-scale subblock contractions of the balanced
parent. Only the low-level old density row can attain the target exponent. -/
theorem balanced_subblock_spectral_saving {eta ell mu delta : ℝ}
    (hEta : 0 < eta) (hRange : eta ≤ 1 / 99)
    (hEll : 0 ≤ ell) (hMu : 0 ≤ mu) (hDelta : 0 ≤ delta)
    (v : Feasible (1 - delta) (5 / 9 - eta - ell - delta) (5 / 9 - eta - mu - delta)) :
    v.continuousFour < -(9 * eta / 2) ∧ v.diagonalFour < -(9 * eta / 2) ∧
      (v.Q0 ≤ ((1 - delta) - v.S) / 2 → v.oldDensityFour ≤ -(9 * eta / 2)) ∧
      (((1 - delta) - v.S) / 2 < v.Q0 →
        (v.Q0 ≤ v.x - v.U - v.RM → v.oldDensityFour < -(9 * eta / 2)) ∧
        v.newLengthFour < -(9 * eta / 2) ∧ v.newGcdFour < -(9 * eta / 2)) := by
  have hParent : improvedRegion (5 / 9 - eta) (5 / 9 - eta) :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨ha, hcap⟩ := subblock_spectral_geometry hParent hEll hMu hDelta v
  obtain ⟨hOld, _, hLength, _, hL1, hExtra, _, _⟩ := balanced_nine_eighths_saving eta hEta hRange
  have hL1Sub := (spectral_branches_subblock_mono (5 / 9 - eta) (5 / 9 - eta)
    ell mu delta hEll hMu hDelta).1
  obtain ⟨hOldSub, hLengthSub, hExtraSub⟩ :=
    affine_rows_subblock (5 / 9 - eta) (5 / 9 - eta) ell mu delta hEll hMu hDelta
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [continuous_le_L1 v ha, hL1Sub, hL1]
  · linarith only [diag_le_L1 v, hL1Sub, hL1]
  · intro hq
    obtain ⟨hRow, hCorner⟩ := old_density_low v hq
    linarith only [hRow, hCorner, hOldSub, hOld]
  · intro hq
    have hCommon := extra_le_Jextra v hcap
    refine ⟨?_, ?_, ?_⟩
    · intro hA
      linarith only [old_density_high_A_le_extra v hq hA, hCommon, hExtraSub, hExtra]
    · obtain ⟨hRow, hCorner⟩ := new_length v hq
      linarith only [hRow, hCorner, hLengthSub, hLength]
    · linarith only [new_gcd_le v hq, hCommon, hExtraSub, hExtra]

end

end SpectralFourNinths
