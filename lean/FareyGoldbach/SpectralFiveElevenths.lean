import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arithmetic certificate for the five-elevenths estimate

The exponent functions and their comparisons are stated over `ℚ`. The oldform
inequality is proved in an arbitrary linearly ordered field. The integer
theorems verify the gcd reduction. The analytic estimates entering the
exponent functions are the inputs documented in the companion proof.
-/

namespace SpectralFiveElevenths

def positivePart (z : ℚ) : ℚ := max 0 z

def ramanujan : ℚ := 7 / 64

/-- All exponents are to base the original (N). The phase multiplier has
exponent `p`, and the completed variable and modulus have exponents `a, b`.
The positive parts allow enlarged dyadic frequency cutoffs. -/
def spectral (p a b j t : ℚ) : ℚ :=
  j / 2 + (3 * t - a - b) / 4 + positivePart (p / 2 - 2 * t) / 4
    + (ramanujan / 2) * positivePart (a + b - p - j)
    + max ((ramanujan / 2) * positivePart (t - j)) ((j + b - a) / 4)

def endpoint (p a b : ℚ) : ℚ :=
  a / 4 + 5 * b / 8 - p / 2 + positivePart (p / 2 - b) / 4
    + max ((ramanujan / 2) * (p - a - b / 2)) ((2 * b - p) / 4)

def cutoff (p a : ℚ) : ℚ := (p - a) / 3

def saving (θ : ℚ) : ℚ := (11 * θ - 5) / 8

def typeIZero (a j : ℚ) : ℚ := j - a

def typeIWeil (a b j t : ℚ) : ℚ := j + t + a / 2 - b

def factorDiagonal (j t : ℚ) : ℚ := (j - t) / 2

def factorZero (b j t : ℚ) : ℚ := j - t / 2 - b / 2

def fourth (a b j t : ℚ) : ℚ :=
  (3 * j + a - b - t + max 0 (b - t + j - a) + max 0 (2 * t - a)) / 4

private theorem pp_mono {x y : ℚ} (h : x ≤ y) :
    positivePart x ≤ positivePart y := max_le_max le_rfl h

private theorem pp_increase {x y d : ℚ} (hd : 0 ≤ d) (h : x ≤ y + d) :
    positivePart x ≤ positivePart y + d := by
  unfold positivePart
  apply max_le
  · exact add_nonneg (le_max_left 0 y) hd
  · exact h.trans (add_le_add_left (le_max_right 0 y) d)

private theorem max_increase {x y x' y' d : ℚ}
    (hx : x ≤ x' + d) (hy : y ≤ y' + d) :
    max x y ≤ max x' y' + d :=
  max_le (hx.trans (add_le_add_left (le_max_left x' y') d))
    (hy.trans (add_le_add_left (le_max_right x' y') d))

theorem spectral_mono_j (p a b t : ℚ) {j₁ j₂ : ℚ} (hj : j₁ ≤ j₂) :
    spectral p a b j₁ t ≤ spectral p a b j₂ t := by
  have hp := pp_increase (x := a + b - p - j₁) (y := a + b - p - j₂)
    (d := j₂ - j₁) (sub_nonneg.mpr hj) (by ring_nf; exact le_rfl)
  have ht := pp_increase (x := t - j₁) (y := t - j₂)
    (d := j₂ - j₁) (sub_nonneg.mpr hj) (by ring_nf; exact le_rfl)
  have hm := max_increase
    (x := (ramanujan / 2) * positivePart (t - j₁))
    (y := (j₁ + b - a) / 4)
    (x' := (ramanujan / 2) * positivePart (t - j₂))
    (y' := (j₂ + b - a) / 4)
    (d := (ramanujan / 2) * (j₂ - j₁))
    (by unfold ramanujan at *; linarith)
    (by unfold ramanujan; linarith)
  unfold spectral ramanujan at *
  linarith

theorem spectral_mono_t (p a b j : ℚ) {t₁ t₂ : ℚ} (ht : t₁ ≤ t₂) :
    spectral p a b j t₁ ≤ spectral p a b j t₂ := by
  have hd := pp_increase (x := p / 2 - 2 * t₁) (y := p / 2 - 2 * t₂)
    (d := 2 * (t₂ - t₁)) (by linarith) (by ring_nf; exact le_rfl)
  have hm := max_le_max
    (mul_le_mul_of_nonneg_left
      (pp_mono (show t₁ - j ≤ t₂ - j by linarith))
      (show 0 ≤ ramanujan / 2 by norm_num [ramanujan]))
    (show (j + b - a) / 4 ≤ (j + b - a) / 4 from le_rfl)
  unfold spectral
  linarith

theorem spectral_frequency_padding (p a b t j h : ℚ) (hh : 0 ≤ h) :
    spectral p a b (j + h) t ≤ spectral p a b j t + 3 * h / 4 := by
  have hp := pp_mono (show a + b - p - (j + h) ≤ a + b - p - j by linarith)
  have ht := pp_mono (show t - (j + h) ≤ t - j by linarith)
  have hm := max_increase
    (x := (ramanujan / 2) * positivePart (t - (j + h)))
    (y := (j + h + b - a) / 4)
    (x' := (ramanujan / 2) * positivePart (t - j))
    (y' := (j + b - a) / 4)
    (d := h / 4)
    (by unfold ramanujan at *; linarith)
    (by ring_nf; exact le_rfl)
  unfold spectral ramanujan at *
  linarith

theorem endpoint_identity (p a b : ℚ) (h : a + b - p ≤ b / 2) :
    spectral p a b (a + b - p) (b / 2) = endpoint p a b := by
  have h₁ : a + b - p - (a + b - p) = 0 := by ring
  have h₂ : positivePart (b / 2 - (a + b - p)) = p - a - b / 2 := by
    unfold positivePart
    rw [max_eq_right (by linarith)]
    ring
  have h₃ : p / 2 - 2 * (b / 2) = p / 2 - b := by ring
  have h₄ : (a + b - p + b - a) / 4 = (2 * b - p) / 4 := by ring
  unfold spectral endpoint
  rw [h₁, h₂, h₃, h₄]
  simp [positivePart]
  ring

theorem balanced_endpoint (θ : ℚ) (hhi : θ ≤ 6 / 13) :
    endpoint 1 (1 - θ) (1 - θ) = -saving θ := by
  have hf : positivePart (1 / 2 - (1 - θ)) = 0 :=
    max_eq_left (by linarith)
  unfold endpoint
  rw [hf, max_eq_right (by unfold ramanujan; linarith)]
  unfold saving
  ring

theorem saving_positive (θ : ℚ) : 0 < saving θ ↔ 5 / 11 < θ := by
  unfold saving
  constructor <;> intro h <;> linarith

/-- Uniform gain at the endpoint under three independent rectangle shrinkages.
The density positive part is allowed to cross its breakpoint. -/
theorem rectangle_endpoint_shrink (x ell η δ : ℚ)
    (hell : 0 ≤ ell) (hη : 0 ≤ η) (hδ : 0 ≤ δ) :
    endpoint (1 - δ) (x - ell - δ) (x - η - δ)
      ≤ endpoint 1 x x - 25 * ell / 128 - 89 * η / 256 - 57 * δ / 256 := by
  have hd := pp_increase (x := (1 - δ) / 2 - (x - η - δ)) (y := 1 / 2 - x)
    (d := η + δ / 2) (by linarith) (by ring_nf; exact le_rfl)
  have hm := max_increase
    (x := (ramanujan / 2) * ((1 - δ) - (x - ell - δ) - (x - η - δ) / 2))
    (y := (2 * (x - η - δ) - (1 - δ)) / 4)
    (x' := (ramanujan / 2) * (1 - x - x / 2))
    (y' := (2 * x - 1) / 4)
    (d := 7 * ell / 128 + 7 * η / 256 + 7 * δ / 256)
    (by unfold ramanujan; ring_nf; exact le_rfl)
    (by linarith)
  unfold endpoint
  linarith

/-- Uniform spectral closure including an enlarged frequency cap. -/
theorem rectangle_spectral (θ ell η δ j t h : ℚ)
    (hlo : 5 / 11 ≤ θ) (hhi : θ ≤ 6 / 13)
    (hell : 0 ≤ ell) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hh : 0 ≤ h)
    (hj : j ≤ (1 - θ - ell - δ) + (1 - θ - η - δ) - (1 - δ) + h)
    (ht : t ≤ (1 - θ - η - δ) / 2) :
    spectral (1 - δ) (1 - θ - ell - δ) (1 - θ - η - δ) j t
      ≤ -saving θ - 25 * ell / 128 - 89 * η / 256 - 57 * δ / 256 + 3 * h / 4 := by
  let p := 1 - δ
  let a := 1 - θ - ell - δ
  let b := 1 - θ - η - δ
  let c := a + b - p
  have hcap : c ≤ b / 2 := by
    dsimp [c, a, b, p]
    linarith
  change j ≤ c + h at hj
  change t ≤ b / 2 at ht
  change spectral p a b j t ≤ _
  calc
    spectral p a b j t
      ≤ spectral p a b (c + h) t := spectral_mono_j p a b t hj
    _ ≤ spectral p a b c t + 3 * h / 4 := spectral_frequency_padding p a b t c h hh
    _ ≤ spectral p a b c (b / 2) + 3 * h / 4 :=
      add_le_add_left (spectral_mono_t p a b c ht) _
    _ = endpoint p a b + 3 * h / 4 := by rw [endpoint_identity p a b hcap]
    _ ≤ -saving θ - 25 * ell / 128 - 89 * η / 256 - 57 * δ / 256 + 3 * h / 4 := by
      have he := rectangle_endpoint_shrink (1 - θ) ell η δ hell hη hδ
      rw [balanced_endpoint θ hhi] at he
      exact add_le_add_left he _

theorem rectangle_cutoff (θ ell η δ : ℚ)
    (hlo : 5 / 11 ≤ θ)
    (hell : 0 ≤ ell) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hc : 0 ≤ (1 - θ - ell - δ) + (1 - θ - η - δ) - (1 - δ)) :
    let a := 1 - θ - ell - δ
    let b := 1 - θ - η - δ
    let p := 1 - δ
    let c := a + b - p
    0 < cutoff p a ∧ c < cutoff p a ∧ cutoff p a ≤ b / 3 := by
  dsimp [cutoff]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem rectangle_elementary (θ ell η δ j t : ℚ)
    (hlo : 5 / 11 ≤ θ) (hhi : θ ≤ 6 / 13)
    (hell : 0 ≤ ell) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hj : j ≤ (1 - θ - ell - δ) + (1 - θ - η - δ) - (1 - δ))
    (ht : cutoff (1 - δ) (1 - θ - ell - δ) ≤ t) :
    let a := 1 - θ - ell - δ
    let b := 1 - θ - η - δ
    let p := 1 - δ
    typeIZero a j ≤ -saving θ ∧
      typeIWeil a b j (cutoff p a) ≤ -saving θ ∧
      factorDiagonal j t ≤ -saving θ ∧
      factorZero b j t ≤ -saving θ := by
  unfold cutoff at ht
  dsimp [typeIZero, typeIWeil, cutoff, factorDiagonal, factorZero, saving]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Enlarging the frequency range also admits a cubic cutoff when the
unpadded cap is slightly negative. -/
theorem padded_cutoff (p a b j h : ℚ) (hh₀ : 0 ≤ h) (hj₀ : 0 ≤ j)
    (hj : j ≤ a + b - p + h) :
    cutoff p a - h / 3 ≤ min (cutoff p a) (b / 3) ∧
      min (cutoff p a) (b / 3) ≤ b / 3 := by
  have hc : 0 ≤ a + b - p + h := hj₀.trans hj
  have hh : cutoff p a - h / 3 ≤ b / 3 := by unfold cutoff; linarith
  exact ⟨le_min (by linarith) hh, min_le_right _ _⟩

theorem rectangle_elementary_padding (θ ell η δ j t h : ℚ)
    (hlo : 5 / 11 ≤ θ) (hhi : θ ≤ 6 / 13)
    (hell : 0 ≤ ell) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hj₀ : 0 ≤ j)
    (hj : j ≤ (1 - θ - ell - δ) + (1 - θ - η - δ) - (1 - δ) + h)
    (ht : min (cutoff (1 - δ) (1 - θ - ell - δ)) ((1 - θ - η - δ) / 3) ≤ t) :
    let a := 1 - θ - ell - δ
    let b := 1 - θ - η - δ
    let p := 1 - δ
    let r := min (cutoff p a) (b / 3)
    typeIZero a j ≤ -saving θ + h ∧
      typeIWeil a b j r ≤ -saving θ + h ∧
      factorDiagonal j t ≤ -saving θ + 2 * h / 3 ∧
      factorZero b j t ≤ -saving θ + 7 * h / 6 := by
  let p := 1 - δ
  let a := 1 - θ - ell - δ
  let b := 1 - θ - η - δ
  let r := min (cutoff p a) (b / 3)
  have hr₀ := (padded_cutoff p a b j h hh hj₀ hj).1
  have hr₁ : r ≤ cutoff p a := min_le_left _ _
  change r ≤ t at ht
  change cutoff p a - h / 3 ≤ r at hr₀
  dsimp [cutoff, p, a] at hr₀ hr₁
  change typeIZero a j ≤ _ ∧ typeIWeil a b j r ≤ _ ∧
    factorDiagonal j t ≤ _ ∧ factorZero b j t ≤ _
  dsimp [a, b, typeIZero, typeIWeil, factorDiagonal, factorZero, saving]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem balanced_all_rows (θ j t : ℚ)
    (hlo : 5 / 11 ≤ θ) (hhi : θ ≤ 6 / 13)
    (hj : j ≤ 1 - 2 * θ)
    (ht₀ : θ / 3 ≤ t) (ht₁ : t ≤ (1 - θ) / 2) :
    let x := 1 - θ
    typeIZero x j ≤ -saving θ ∧
      typeIWeil x x j (θ / 3) ≤ -saving θ ∧
      factorDiagonal j t ≤ -saving θ ∧
      factorZero x j t ≤ -saving θ ∧
      spectral 1 x x j t ≤ -saving θ := by
  have he := rectangle_elementary θ 0 0 0 j t hlo hhi
    (by norm_num) (by norm_num) (by norm_num) (by linarith)
    (by unfold cutoff; linarith)
  have hs := rectangle_spectral θ 0 0 0 j t 0 hlo hhi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
  have hr : cutoff 1 (1 - θ) = θ / 3 := by unfold cutoff; ring
  simpa [hr, and_assoc] using And.intro he hs

theorem balanced_cutoff (θ : ℚ) (hlo : 5 / 11 ≤ θ) (hhi : θ ≤ 6 / 13) :
    let x := 1 - θ
    let c := 1 - 2 * θ
    let r := (x - c) / 3
    r = θ / 3 ∧ c < r ∧ r ≤ x / 3 ∧ spectral 1 x x c r ≤ -saving θ := by
  dsimp
  have hr : (1 - θ - (1 - 2 * θ)) / 3 = θ / 3 := by ring
  rw [hr]
  exact ⟨rfl, by linarith, by linarith,
    (balanced_all_rows θ (1 - 2 * θ) (θ / 3) hlo hhi le_rfl le_rfl
      (by linarith)).2.2.2.2⟩

theorem rectangle_strict (θ ell η δ j t h : ℚ)
    (hlo : 5 / 11 < θ) (hhi : θ ≤ 6 / 13)
    (hell : 0 ≤ ell) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hh : 0 ≤ h)
    (hbudget : 3 * h / 4 < saving θ)
    (hj : j ≤ (1 - θ - ell - δ) + (1 - θ - η - δ) - (1 - δ) + h)
    (ht : t ≤ (1 - θ - η - δ) / 2) :
    spectral (1 - δ) (1 - θ - ell - δ) (1 - θ - η - δ) j t < 0 := by
  have hs := rectangle_spectral θ ell η δ j t h hlo.le hhi hell hη hδ hh hj ht
  linarith

theorem six_thirteenths_old_block :
    spectral 1 (7 / 13) (7 / 13) (1 / 13) (3 / 13) = -(3 / 104) := by
  norm_num [spectral, positivePart, ramanujan, max_def]

theorem five_elevenths_boundary :
    spectral 1 (6 / 11) (6 / 11) (1 / 11) (3 / 11) = 0 := by
  norm_num [spectral, positivePart, ramanujan, max_def]

theorem four_ninths_gap :
    spectral 1 (5 / 9) (5 / 9) (1 / 9) (5 / 18) = 1 / 72 ∧
      fourth (5 / 9) (5 / 9) (1 / 9) (5 / 18) = 1 / 72 := by
  norm_num [spectral, positivePart, ramanujan, fourth, max_def]

/-- Numerical oldform comparison. For the analytic application `u,v` are
divisors of `q/q₀`. The inequality holds on the whole ordered-field domain
listed here, and only the upper bound for `q₀u` is required. -/
theorem oldform_inequality {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (q q₀ u v P M : F)
    (hq₀ : 0 < q₀) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hqu : q₀ * u ≤ q) (hP : 0 ≤ P) (hM : 0 ≤ M) :
    (q₀ ^ 2 * u / q ^ 2) * (1 + P / q₀) * (1 + M / (u * v * q₀))
      ≤ (1 + P / q) * (1 + M / q) := by
  have hu₀ : q₀ ≤ q₀ * u := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hu hq₀.le
  have h₀q : q₀ ≤ q := hu₀.trans hqu
  have hq : 0 < q := hq₀.trans_le h₀q
  have hup : 0 < u := zero_lt_one.trans_le hu
  have hvp : 0 < v := zero_lt_one.trans_le hv
  have h₁ : q₀ ^ 2 * u ≤ q ^ 2 := calc
    q₀ ^ 2 * u = q₀ * (q₀ * u) := by ring
    _ ≤ q₀ * q := mul_le_mul_of_nonneg_left hqu hq₀.le
    _ ≤ q ^ 2 := by simpa [pow_two] using mul_le_mul_of_nonneg_right h₀q hq.le
  have h₂ : P * (q₀ * u) ≤ P * q := mul_le_mul_of_nonneg_left hqu hP
  have shrink (f : F) (hf : 0 ≤ f) : f / v ≤ f := by
    apply (div_le_iff₀ hvp).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hv hf
  have h₃ : M * q₀ / v ≤ M * q := calc
    M * q₀ / v ≤ M * q₀ := shrink _ (mul_nonneg hM hq₀.le)
    _ ≤ M * q := mul_le_mul_of_nonneg_left h₀q hM
  have h₄ : P * M / v ≤ P * M := shrink _ (mul_nonneg hP hM)
  calc
    (q₀ ^ 2 * u / q ^ 2) * (1 + P / q₀) * (1 + M / (u * v * q₀))
      = (q₀ ^ 2 * u + P * (q₀ * u) + M * q₀ / v + P * M / v) / q ^ 2 := by
        field_simp [hq.ne', hq₀.ne', hup.ne', hvp.ne']
        ring
    _ ≤ (q ^ 2 + P * q + M * q + P * M) / q ^ 2 :=
      div_le_div_of_nonneg_right (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄)
        (sq_nonneg q)
    _ = (1 + P / q) * (1 + M / q) := by
      field_simp [hq.ne']
      ring

/-- A shared gcd class gives an unramified multiplier at the lcm level. -/
theorem unramified_lcm (N d₁ d₂ s : ℕ)
    (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (hs₁ : d₁.gcd N = s) (hs₂ : d₂.gcd N = s) :
    (N / s).Coprime ((d₁ / s).lcm (d₂ / s)) := by
  have hc₁ : (d₁ / s).gcd (N / s) = 1 := by
    rw [← hs₁]
    exact Nat.gcd_div_gcd_div_gcd_of_pos_left h₁
  have hc₂ : (d₂ / s).gcd (N / s) = 1 := by
    rw [← hs₂]
    exact Nat.gcd_div_gcd_div_gcd_of_pos_left h₂
  have hd : (N / s).gcd ((d₁ / s) * (d₂ / s)) = 1 := by
    rw [Nat.gcd_mul_right_right_of_gcd_eq_one (by rw [Nat.gcd_comm]; exact hc₁)]
    rw [Nat.gcd_comm]
    exact hc₂
  change (N / s).gcd ((d₁ / s).lcm (d₂ / s)) = 1
  exact Nat.gcd_eq_one_iff.mpr fun v hvN hvq =>
    Nat.gcd_eq_one_iff.mp hd v hvN (hvq.trans (Nat.lcm_dvd_mul _ _))

theorem common_completion_modulus (d₁ d₂ m : ℕ) :
    (d₁ * m).lcm (d₂ * m) = d₁.lcm d₂ * m :=
  Nat.lcm_mul_right _ _ _

theorem zero_frequency_gcd (P q n : ℕ) (h : P.Coprime q) :
    q.gcd (P * n) = q.gcd n :=
  Nat.gcd_mul_right_right_of_gcd_eq_one h.symm

theorem screen_product (a b d₀ : ℕ) :
    (a * b).Coprime d₀ ↔ a.Coprime d₀ ∧ b.Coprime d₀ :=
  Nat.coprime_mul_iff_left


end SpectralFiveElevenths
