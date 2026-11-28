import FareyGoldbach.SpectralFiveElevenths
import FareyGoldbach.ElementarySixThirteenths
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
/-!
# Arithmetic certificate for asymmetric sharp truncation

The exponent rows and the elementary coverage boundary come from the audited
project modules. Exponent comparisons are formalized over the rationals.
The companion proof supplies the real-variable statements and the analytic
inputs for Fourier and zero-frequency estimates.
-/
namespace UnconditionalAsymmetricGoldbach

open SpectralFiveElevenths (positivePart ramanujan endpoint spectral typeIZero typeIWeil
  factorDiagonal factorZero spectral_mono_j spectral_mono_t spectral_frequency_padding
  endpoint_identity)

def cap (p a b : ℚ) : ℚ := a + b - p

def cutoff (p a b : ℚ) : ℚ := min (b / 3) ((p - 2 * a + b) / 3)

def clearance (p a b : ℚ) : ℚ := cutoff p a b - cap p a b

def branchOne (p a b : ℚ) : ℚ :=
  a / 4 + 5 * b / 8 - p / 2 + positivePart (p / 2 - b) / 4
    + ramanujan / 2 * (p - a - b / 2)

def branchTwo (p a b : ℚ) : ℚ :=
  a / 4 + 9 * b / 8 - 3 * p / 4 + positivePart (p / 2 - b) / 4

theorem cutoff_branches (p a b : ℚ) :
    (a ≤ p / 2 → cutoff p a b = b / 3) ∧
    (p / 2 ≤ a → cutoff p a b = (p - 2 * a + b) / 3) := by
  unfold cutoff
  exact ⟨fun h => min_eq_left (by linarith), fun h => min_eq_right (by linarith)⟩

theorem cutoff_minimax (p a b R : ℚ) (hR : R ≤ b / 3) :
    max (typeIWeil a b (cap p a b) (cutoff p a b)) (factorDiagonal (cap p a b) (cutoff p a b)) ≤
      max (typeIWeil a b (cap p a b) R) (factorDiagonal (cap p a b) R) := by
  have hr : cutoff p a b ≤ (p - 2 * a + b) / 3 := min_le_right _ _
  have hmax : typeIWeil a b (cap p a b) (cutoff p a b) ≤
      factorDiagonal (cap p a b) (cutoff p a b) := by
    unfold typeIWeil factorDiagonal cap
    linarith
  rw [max_eq_right hmax]
  by_cases h : R ≤ cutoff p a b
  · refine le_trans ?_ (le_max_right _ _)
    unfold factorDiagonal
    linarith
  · have ha : p / 2 ≤ a := by
      by_contra hb
      have heq := (cutoff_branches p a b).1 (show a ≤ p / 2 by linarith)
      exact h (by simpa only [heq] using hR)
    have heq := (cutoff_branches p a b).2 ha
    refine le_trans ?_ (le_max_left _ _)
    unfold factorDiagonal typeIWeil cap
    linarith


theorem cutoff_clearance_iff (p a b κ : ℚ) :
    κ < clearance p a b ↔
      3 * a + 2 * b + 3 * κ < 3 * p ∧ 5 * a + 2 * b + 3 * κ < 4 * p := by
  unfold clearance cutoff cap
  constructor
  · intro h
    have hh : a + b - p + κ < min (b / 3) ((p - 2 * a + b) / 3) := by linarith
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hh
    exact ⟨by linarith only [h₁], by linarith only [h₂]⟩
  · rintro ⟨h₁, h₂⟩
    have hh : a + b - p + κ < min (b / 3) ((p - 2 * a + b) / 3) :=
      lt_min (by linarith only [h₁]) (by linarith only [h₂])
    linarith


theorem cutoff_legal {p a b j κ : ℚ} (hκ : 0 ≤ κ) (hj : 0 ≤ j) (hcap : j ≤ cap p a b + κ)
    (hgap : κ < clearance p a b) :
    0 < cutoff p a b ∧ cap p a b < cutoff p a b ∧ cutoff p a b ≤ b / 3 ∧
      clearance p a b - κ ≤ cutoff p a b - j ∧ 0 < cutoff p a b - j := by
  have hr : cutoff p a b ≤ b / 3 := min_le_left _ _
  have hd : clearance p a b - κ ≤ cutoff p a b - j := by
    unfold clearance
    linarith
  have hpositive : 0 < cutoff p a b - j := by linarith
  exact ⟨by linarith, by unfold clearance at hgap; linarith, hr, hd, hpositive⟩

theorem endpoint_eq_max_branches (p a b : ℚ) :
    endpoint p a b = max (branchOne p a b) (branchTwo p a b) := by
  unfold endpoint branchOne branchTwo
  rcases le_total (ramanujan / 2 * (p - a - b / 2)) ((2 * b - p) / 4) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_left (by linarith)]

theorem subblock_contraction (a b ell η δ : ℚ)
    (hell : 0 ≤ ell) (hη : 0 ≤ η) (hδ : 0 ≤ δ) :
    let p' := 1 - δ
    let a' := a - ell - δ
    let b' := b - η - δ
    clearance 1 a b ≤ clearance p' a' b' ∧
      typeIZero a' (cap p' a' b') = typeIZero a (cap 1 a b) - η ∧
      typeIWeil a' b' (cap p' a' b') (cutoff p' a' b') ≤
        typeIWeil a b (cap 1 a b) (cutoff 1 a b) ∧
      factorDiagonal (cap p' a' b') (cutoff p' a' b') ≤
        factorDiagonal (cap 1 a b) (cutoff 1 a b) ∧
      factorZero b' (cap p' a' b') (cutoff p' a' b') ≤
        factorZero b (cap 1 a b) (cutoff 1 a b) ∧
      branchOne p' a' b' ≤ branchOne 1 a b - 25 * ell / 128 - 89 * η / 256 - 57 * δ / 256 ∧
      branchTwo p' a' b' ≤ branchTwo 1 a b - ell / 4 - 7 * η / 8 - δ / 2 := by
  dsimp only
  have hbaseB := min_le_left (b / 3) ((1 - 2 * a + b) / 3)
  have hbaseA := min_le_right (b / 3) ((1 - 2 * a + b) / 3)
  have hsubB := min_le_left ((b - η - δ) / 3) ((1 - δ - 2 * (a - ell - δ) + (b - η - δ)) / 3)
  have hsubA := min_le_right ((b - η - δ) / 3) ((1 - δ - 2 * (a - ell - δ) + (b - η - δ)) / 3)
  have hgap : clearance 1 a b ≤ clearance (1 - δ) (a - ell - δ) (b - η - δ) := by
    unfold clearance cutoff cap
    apply le_sub_iff_add_le.mpr
    exact le_min (by linarith) (by linarith)
  have hI : typeIWeil (a - ell - δ) (b - η - δ)
      (cap (1 - δ) (a - ell - δ) (b - η - δ)) (cutoff (1 - δ) (a - ell - δ) (b - η - δ))
      ≤ typeIWeil a b (cap 1 a b) (cutoff 1 a b) := by
    unfold typeIWeil cap cutoff
    rcases le_total (b / 3) ((1 - 2 * a + b) / 3) with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith
  have hF : factorZero (b - η - δ) (cap (1 - δ) (a - ell - δ) (b - η - δ))
      (cutoff (1 - δ) (a - ell - δ) (b - η - δ)) ≤ factorZero b (cap 1 a b) (cutoff 1 a b) := by
    unfold factorZero cap cutoff
    rcases le_total ((b - η - δ) / 3) ((1 - δ - 2 * (a - ell - δ) + (b - η - δ)) / 3) with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith
  have hd : positivePart ((1 - δ) / 2 - (b - η - δ)) ≤ positivePart (1 / 2 - b) + η + δ / 2 := by
    unfold positivePart
    apply max_le
    · have h := le_max_left (0 : ℚ) (1 / 2 - b)
      linarith
    · have h := le_max_right (0 : ℚ) (1 / 2 - b)
      linarith
  refine ⟨hgap, by unfold typeIZero cap; ring, hI, ?_, hF, ?_, ?_⟩
  · unfold factorDiagonal
    unfold clearance at hgap
    linarith
  · unfold branchOne ramanujan
    linarith
  · unfold branchTwo
    linarith

theorem subblock_strict_rows (a b ell η δ j t κ s : ℚ)
    (hell : 0 ≤ ell) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hκ : 0 ≤ κ)
    (hs : 0 < s) (hpadding : 2 * κ ≤ s) (hgap : 2 * s ≤ clearance 1 a b)
    (hI₀ : typeIZero a (cap 1 a b) ≤ -s)
    (hI₁ : typeIWeil a b (cap 1 a b) (cutoff 1 a b) ≤ -s)
    (hFd : factorDiagonal (cap 1 a b) (cutoff 1 a b) ≤ -s)
    (hF₀ : factorZero b (cap 1 a b) (cutoff 1 a b) ≤ -s)
    (hL₁ : branchOne 1 a b ≤ -s) (hL₂ : branchTwo 1 a b ≤ -s)
    (hj₀ : 0 ≤ j) (hj : j ≤ cap (1 - δ) (a - ell - δ) (b - η - δ) + κ)
    (ht₀ : cutoff (1 - δ) (a - ell - δ) (b - η - δ) ≤ t)
    (ht₁ : t ≤ (b - η - δ) / 2) :
    let p' := 1 - δ
    let a' := a - ell - δ
    let b' := b - η - δ
    0 < cutoff p' a' b' ∧ cap p' a' b' < cutoff p' a' b' ∧ cutoff p' a' b' ≤ b' / 3 ∧
      s ≤ cutoff p' a' b' - j ∧
      typeIZero a' j ≤ -s / 2 ∧ typeIWeil a' b' j (cutoff p' a' b') ≤ -s / 2 ∧
      factorDiagonal j t ≤ -s / 2 ∧ factorZero b' j t ≤ -s / 2 ∧
      spectral p' a' b' j t ≤ -s / 2 := by
  let p' := 1 - δ
  let a' := a - ell - δ
  let b' := b - η - δ
  let c' := cap p' a' b'
  let r' := cutoff p' a' b'
  change j ≤ c' + κ at hj
  change r' ≤ t at ht₀
  change t ≤ b' / 2 at ht₁
  change 0 < r' ∧ c' < r' ∧ r' ≤ b' / 3 ∧ s ≤ r' - j ∧
    typeIZero a' j ≤ -s / 2 ∧ typeIWeil a' b' j r' ≤ -s / 2 ∧
    factorDiagonal j t ≤ -s / 2 ∧ factorZero b' j t ≤ -s / 2 ∧
    spectral p' a' b' j t ≤ -s / 2
  have hmono := subblock_contraction a b ell η δ hell hη hδ
  change clearance 1 a b ≤ clearance p' a' b' ∧
    typeIZero a' c' = typeIZero a (cap 1 a b) - η ∧
    typeIWeil a' b' c' r' ≤ typeIWeil a b (cap 1 a b) (cutoff 1 a b) ∧
    factorDiagonal c' r' ≤ factorDiagonal (cap 1 a b) (cutoff 1 a b) ∧
    factorZero b' c' r' ≤ factorZero b (cap 1 a b) (cutoff 1 a b) ∧
    branchOne p' a' b' ≤ branchOne 1 a b - 25 * ell / 128 - 89 * η / 256 - 57 * δ / 256 ∧
    branchTwo p' a' b' ≤ branchTwo 1 a b - ell / 4 - 7 * η / 8 - δ / 2 at hmono
  rcases hmono with ⟨hg, hI₀', hI₁', hFd', hF₀', hL₁', hL₂'⟩
  have hlegal := cutoff_legal (p := p') (a := a') (b := b') hκ hj₀ hj (show κ < clearance p' a' b' by
    linarith only [hg, hgap, hpadding, hs])
  rcases hlegal with ⟨hr, hcr, hrb, hgap', _⟩
  have hb' : 0 < b' := by linarith only [hr, hrb]
  have hhalf : a' + b' - p' ≤ b' / 2 := by
    change c' ≤ b' / 2
    linarith only [hcr, hrb, hb']
  refine ⟨hr, hcr, hrb, by linarith only [hgap', hg, hgap, hpadding, hs], ?_, ?_, ?_, ?_, ?_⟩
  · unfold typeIZero at hI₀ hI₀' ⊢
    linarith only [hI₀, hI₀', hj, hη, hpadding]
  · unfold typeIWeil at hI₁ hI₁' ⊢
    linarith only [hI₁, hI₁', hj, hpadding]
  · unfold factorDiagonal at hFd hFd' ⊢
    linarith only [hFd, hFd', hj, ht₀, hpadding, hκ]
  · unfold factorZero at hF₀ hF₀' ⊢
    linarith only [hF₀, hF₀', hj, ht₀, hpadding]
  calc
    spectral p' a' b' j t ≤ spectral p' a' b' (c' + κ) t := spectral_mono_j p' a' b' t hj
    _ ≤ spectral p' a' b' c' t + 3 * κ / 4 := spectral_frequency_padding p' a' b' t c' κ hκ
    _ ≤ spectral p' a' b' c' (b' / 2) + 3 * κ / 4 :=
      add_le_add_left (spectral_mono_t p' a' b' c' ht₁) (3 * κ / 4)
    _ = endpoint p' a' b' + 3 * κ / 4 := by rw [show c' = a' + b' - p' from rfl, endpoint_identity p' a' b' hhalf]
    _ ≤ -s / 2 := by
      rw [endpoint_eq_max_branches]
      have hmax : max (branchOne p' a' b') (branchTwo p' a' b') ≤ -s :=
        max_le (by linarith only [hL₁, hL₁', hell, hη, hδ]) (by linarith only [hL₂, hL₂', hell, hη, hδ])
      linarith only [hmax, hpadding, hκ]

theorem subblock_scale_and_diagonal (a b ell η δ ζ χ t : ℚ)
    (hell : 0 ≤ ell) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hsize : ell + η + δ ≤ a + b - 1 + ζ) (ht : t ≤ (b - η - δ) / 2)
    (hdiag : ζ + χ < 2 - 3 * b) :
    let p' := 1 - δ
    let a' := a - ell - δ
    let b' := b - η - δ
    1 - b - ζ ≤ a' ∧ 1 - a - ζ ≤ b' ∧ 2 - a - b - ζ ≤ p' ∧
      0 < p' + a' - b' - 2 * t - χ := by
  dsimp only
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩


/-- The oriented region for positive excess \(a+b-1\). -/
def specRegion (a b : ℚ) : Prop :=
  1 < a + b ∧ 5 * a + 2 * b < 4 ∧ 2 * a + 9 * b < 6

/-- Includes the short-factor interval and uses the original five rows. -/
def fiveRows (a b : ℚ) : Prop :=
  0 < cutoff 1 a b ∧ cutoff 1 a b ≤ b / 3 ∧ cap 1 a b ≤ cutoff 1 a b ∧
    ∀ j t : ℚ, 0 ≤ j → j ≤ cap 1 a b →
      cutoff 1 a b ≤ t → t ≤ b / 2 →
      SpectralFiveElevenths.typeIZero a j < 0 ∧
      SpectralFiveElevenths.typeIWeil a b j (cutoff 1 a b) < 0 ∧
      SpectralFiveElevenths.factorDiagonal j t < 0 ∧
      SpectralFiveElevenths.factorZero b j t < 0 ∧
      SpectralFiveElevenths.spectral 1 a b j t < 0

theorem branch_order (p a b : ℚ) :
    branchOne p a b < branchTwo p a b ↔ 78 * p < 14 * a + 135 * b := by
  unfold branchOne branchTwo SpectralFiveElevenths.ramanujan
  constructor <;> intro h <;> linarith

theorem branch_formulas_high (a b : ℚ) (hb : 1 / 2 ≤ b) :
    branchOne 1 a b = (50 * a + 153 * b - 114) / 256 ∧
    branchTwo 1 a b = (2 * a + 9 * b - 6) / 8 := by
  unfold branchOne branchTwo SpectralFiveElevenths.positivePart SpectralFiveElevenths.ramanujan
  rw [max_eq_left (show 1 / 2 - b ≤ 0 by linarith)]
  constructor <;> ring

theorem branch_formulas_low (a b : ℚ) (hb : b ≤ 1 / 2) :
    branchOne 1 a b = (50 * a + 89 * b - 82) / 256 ∧
    branchTwo 1 a b = (2 * a + 7 * b - 5) / 8 := by
  unfold branchOne branchTwo SpectralFiveElevenths.positivePart SpectralFiveElevenths.ramanujan
  rw [max_eq_right (show 0 ≤ 1 / 2 - b by linarith)]
  constructor <;> ring

theorem branch_one_negative_closure (a b : ℚ)
    (hA : 5 * a + 2 * b ≤ 4) (hB : 2 * a + 9 * b ≤ 6) :
    branchOne 1 a b ≤ -(27 / 2624) := by
  by_cases hb : 1 / 2 ≤ b
  · rw [(branch_formulas_high a b hb).1]
    linarith only [hA, hB]
  · unfold branchOne SpectralFiveElevenths.positivePart SpectralFiveElevenths.ramanujan
    rw [max_eq_right (show 0 ≤ 1 / 2 - b by linarith)]
    linarith only [hA, hb]

theorem branch_two_never_binds_low (a b : ℚ)
    (hb : b ≤ 1 / 2) (hA : 5 * a + 2 * b ≤ 4) :
    branchTwo 1 a b < branchOne 1 a b ∧ branchTwo 1 a b < 0 := by
  unfold branchOne branchTwo SpectralFiveElevenths.positivePart SpectralFiveElevenths.ramanujan
  rw [max_eq_right (show 0 ≤ 1 / 2 - b by linarith)]
  constructor <;> linarith only [hb, hA]

private theorem branchMax_eq (p a b : ℚ) (hc : cap p a b ≤ b / 2) :
    SpectralFiveElevenths.spectral p a b (cap p a b) (b / 2) =
      max (branchOne p a b) (branchTwo p a b) := by
  unfold cap at *
  rw [SpectralFiveElevenths.endpoint_identity p a b hc, endpoint_eq_max_branches]

theorem five_rows_iff_spec (a b : ℚ) (hc : 1 < a + b) :
    fiveRows a b ↔ specRegion a b := by
  constructor
  · rintro ⟨hr, hrb, hcr, hall⟩
    have hb : 0 < b := by linarith
    have hhalf : cutoff 1 a b ≤ b / 2 := by linarith
    have hc0 : 0 ≤ cap 1 a b := by unfold cap; linarith
    obtain ⟨_, _, hd, _, _⟩ := hall (cap 1 a b) (cutoff 1 a b) hc0 le_rfl le_rfl hhalf
    have hmargin : cap 1 a b < cutoff 1 a b := by
      unfold SpectralFiveElevenths.factorDiagonal at hd
      linarith
    have hright : cutoff 1 a b ≤ (1 - 2 * a + b) / 3 := min_le_right _ _
    have hA : 5 * a + 2 * b < 4 := by unfold cap at hmargin; linarith
    obtain ⟨_, _, _, _, hE⟩ := hall (cap 1 a b) (b / 2) hc0 le_rfl hhalf le_rfl
    rw [branchMax_eq 1 a b (hcr.trans hhalf)] at hE
    have hL2 := (le_max_right (branchOne 1 a b) (branchTwo 1 a b)).trans_lt hE
    have hp : 0 ≤ SpectralFiveElevenths.positivePart (1 / 2 - b) := le_max_left _ _
    unfold branchTwo at hL2
    exact ⟨hc, hA, by linarith⟩
  · rintro ⟨_, hA, hB⟩
    have ha : a < 2 / 3 := by linarith
    have hb : b < 4 / 7 := by linarith
    have hb0 : 0 < b := by linarith
    have hc0 : 0 < cap 1 a b := by unfold cap; linarith
    have hlow : cap 1 a b < b / 3 := by
      unfold cap
      by_cases h : a ≤ 1 / 2
      · linarith only [h, hb]
      · linarith only [h, hA]
    have hmargin : cap 1 a b < cutoff 1 a b := by
      exact lt_min hlow (by unfold cap; linarith)
    have hleft : cutoff 1 a b ≤ b / 3 := min_le_left _ _
    have hright : cutoff 1 a b ≤ (1 - 2 * a + b) / 3 := min_le_right _ _
    have hhalf : cap 1 a b ≤ b / 2 := by linarith
    have hL1 := branch_one_negative_closure a b hA.le hB.le
    have hL2 : branchTwo 1 a b < 0 := by
      by_cases h : 1 / 2 ≤ b
      · rw [(branch_formulas_high a b h).2]
        linarith
      · exact (branch_two_never_binds_low a b (le_of_not_ge h) hA.le).2
    refine ⟨hc0.trans hmargin, hleft, hmargin.le, ?_⟩
    intro j t _ hj ht ht'
    have hE := calc
      SpectralFiveElevenths.spectral 1 a b j t ≤
          SpectralFiveElevenths.spectral 1 a b (cap 1 a b) t :=
        SpectralFiveElevenths.spectral_mono_j 1 a b t hj
      _ ≤ SpectralFiveElevenths.spectral 1 a b (cap 1 a b) (b / 2) :=
        SpectralFiveElevenths.spectral_mono_t 1 a b _ ht'
      _ = max (branchOne 1 a b) (branchTwo 1 a b) := branchMax_eq 1 a b hhalf
      _ < 0 := max_lt (by linarith) hL2
    unfold cap at hj hmargin
    refine ⟨?_, ?_, ?_, ?_, hE⟩
    · unfold SpectralFiveElevenths.typeIZero; linarith
    · unfold SpectralFiveElevenths.typeIWeil; linarith
    · unfold SpectralFiveElevenths.factorDiagonal; linarith
    · unfold SpectralFiveElevenths.factorZero; linarith

theorem five_rows_high (a b : ℚ) (hs : 1 < a + b) (_hb : 1 / 2 ≤ b) :
    fiveRows a b ↔ 5 * a + 2 * b < 4 ∧ 2 * a + 9 * b < 6 := by
  rw [five_rows_iff_spec a b hs]
  simp [specRegion, hs]

theorem five_rows_low (a b : ℚ) (hs : 1 < a + b) (hb : b < 1 / 2) :
    fiveRows a b ↔ 5 * a + 2 * b < 4 := by
  rw [five_rows_iff_spec a b hs]
  constructor
  · exact fun h => h.2.1
  · intro h
    exact ⟨hs, h, by linarith⟩





/-- The parent margin used for the five rows in the proof. -/
def specMargin (a b : ℚ) : ℚ :=
  min (clearance 1 a b / 2) (min (1 - b) (-max (branchOne 1 a b) (branchTwo 1 a b)))

theorem spec_margin_positive (a b : ℚ) (h : specRegion a b) :
    0 < specMargin a b := by
  obtain ⟨hS, hA, hB⟩ := h
  have hb : b < 4 / 7 := by linarith only [hS, hB]
  obtain ⟨hr, hrb, hcr, hall⟩ :=
    (five_rows_iff_spec a b hS).mpr ⟨hS, hA, hB⟩
  have hc0 : 0 ≤ cap 1 a b := by unfold cap; linarith
  have hrh : cutoff 1 a b ≤ b / 2 := by linarith only [hr, hrb]
  obtain ⟨_, _, hd, _, _⟩ := hall (cap 1 a b) (cutoff 1 a b) hc0 le_rfl le_rfl hrh
  obtain ⟨_, _, _, _, hE⟩ := hall (cap 1 a b) (b / 2) hc0 le_rfl hrh le_rfl
  rw [branchMax_eq 1 a b (hcr.trans hrh)] at hE
  unfold specMargin clearance
  apply lt_min _ (lt_min _ _)
  · unfold factorDiagonal at hd
    linarith only [hd]
  · linarith only [hb]
  · linarith only [hE]

theorem uniform_spec_subblocks (a b ell η δ j t κ : ℚ)
    (h : specRegion a b) (hell : 0 ≤ ell) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hκ : 0 ≤ κ) (hpadding : 2 * κ ≤ specMargin a b)
    (hj₀ : 0 ≤ j) (hj : j ≤ cap (1 - δ) (a - ell - δ) (b - η - δ) + κ)
    (ht₀ : cutoff (1 - δ) (a - ell - δ) (b - η - δ) ≤ t)
    (ht₁ : t ≤ (b - η - δ) / 2) :
    let p' := 1 - δ
    let a' := a - ell - δ
    let b' := b - η - δ
    let s := specMargin a b
    0 < cutoff p' a' b' ∧ cap p' a' b' < cutoff p' a' b' ∧ cutoff p' a' b' ≤ b' / 3 ∧
      s ≤ cutoff p' a' b' - j ∧
      typeIZero a' j ≤ -s / 2 ∧ typeIWeil a' b' j (cutoff p' a' b') ≤ -s / 2 ∧
      factorDiagonal j t ≤ -s / 2 ∧ factorZero b' j t ≤ -s / 2 ∧
      spectral p' a' b' j t ≤ -s / 2 := by
  let s := specMargin a b
  have hs : 0 < s := spec_margin_positive a b h
  have hr : s ≤ clearance 1 a b / 2 := min_le_left _ _
  have hb : s ≤ 1 - b := (min_le_right _ _).trans (min_le_left _ _)
  have hL : s ≤ -max (branchOne 1 a b) (branchTwo 1 a b) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hL₁ := le_max_left (branchOne 1 a b) (branchTwo 1 a b)
  have hL₂ := le_max_right (branchOne 1 a b) (branchTwo 1 a b)
  have hR : cutoff 1 a b ≤ (1 - 2 * a + b) / 3 := min_le_right _ _
  have ha : a < 2 / 3 := by linarith only [h.1, h.2.1]
  apply subblock_strict_rows a b ell η δ j t κ s hell hη hδ hκ hs hpadding
    (by linarith only [hr]) _ _ _ _ _ _ hj₀ hj ht₀ ht₁
  · unfold typeIZero cap; linarith only [hb]
  · unfold clearance cap at hr
    unfold typeIWeil cap
    linarith only [hR, hr]
  · unfold clearance cap at hr
    unfold factorDiagonal cap
    linarith only [hr]
  · unfold clearance cap at hr
    unfold factorZero cap
    linarith only [ha, hr]
  · linarith only [hL, hL₁]
  · linarith only [hL, hL₂]

theorem spec_subblock_scale_and_diagonal (a b ell η δ ζ χ t : ℚ)
    (h : specRegion a b) (hell : 0 ≤ ell) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hsize : ell + η + δ ≤ a + b - 1 + ζ) (ht : t ≤ (b - η - δ) / 2)
    (hpadding : ζ + χ < 2 / 7) :
    let p' := 1 - δ
    let a' := a - ell - δ
    let b' := b - η - δ
    1 - b - ζ ≤ a' ∧ 1 - a - ζ ≤ b' ∧ 2 - a - b - ζ ≤ p' ∧
      0 < p' + a' - b' - 2 * t - χ := by
  have hb : b < 4 / 7 := by linarith only [h.1, h.2.2]
  exact subblock_scale_and_diagonal a b ell η δ ζ χ t hell hη hδ hsize ht
    (by linarith only [hb, hpadding])



/-- The oriented spectral bounds written as an upper graph in the second scale. -/
def spectralUpper (a : ℚ) : ℚ := min ((4 - 5 * a) / 2) ((6 - 2 * a) / 9)

def spectralUpperSwapped (a : ℚ) : ℚ := min ((4 - 2 * a) / 5) ((6 - 9 * a) / 2)

def elementaryUpper (a : ℚ) : ℚ :=
  1 - MobiusKloosterman.unbalancedBoundary (1 - a)

theorem spectral_upper_iff (a b : ℚ) :
    b < spectralUpper a ↔ 5 * a + 2 * b < 4 ∧ 2 * a + 9 * b < 6 := by
  rw [spectralUpper, lt_min_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩

theorem spectral_upper_swap_iff (a b : ℚ) :
    b < spectralUpperSwapped a ↔ a < spectralUpper b := by
  rw [spectralUpperSwapped, lt_min_iff, spectral_upper_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩

theorem spectral_upper_pieces (a : ℚ) :
    spectralUpper a = if a ≤ 24 / 41 then (6 - 2 * a) / 9 else (4 - 5 * a) / 2 := by
  unfold spectralUpper
  split
  · exact min_eq_right (by linarith)
  · exact min_eq_left (by linarith)

theorem spectral_upper_swap_pieces (a : ℚ) :
    spectralUpperSwapped a =
      if a ≤ 22 / 41 then (4 - 2 * a) / 5 else (6 - 9 * a) / 2 := by
  unfold spectralUpperSwapped
  split
  · exact min_eq_left (by linarith)
  · exact min_eq_right (by linarith)

theorem spectral_union_upper_pieces (a : ℚ) :
    max (spectralUpper a) (spectralUpperSwapped a) =
      if a ≤ 22 / 41 then (4 - 2 * a) / 5
      else if a ≤ 6 / 11 then (6 - 9 * a) / 2
      else if a ≤ 24 / 41 then (6 - 2 * a) / 9
      else (4 - 5 * a) / 2 := by
  rw [spectral_upper_pieces, spectral_upper_swap_pieces]
  by_cases h₁ : a ≤ 22 / 41
  · rw [ite_eq_left h₁, ite_eq_left h₁, ite_eq_left (by linarith : a ≤ 24 / 41)]
    exact max_eq_right (by linarith)
  · rw [ite_eq_right h₁, ite_eq_right h₁]
    by_cases h₂ : a ≤ 6 / 11
    · rw [ite_eq_left h₂, ite_eq_left (by linarith : a ≤ 24 / 41)]
      exact max_eq_right (by linarith)
    · rw [ite_eq_right h₂]
      split
      · exact max_eq_left (by linarith)
      · exact max_eq_left (by linarith)

theorem elementary_upper_interface (a b : ℚ)
    (ha : 1 / 2 ≤ a) (ha' : a ≤ 1) (hb : 1 / 2 ≤ b) (hb' : b ≤ 1) :
    MobiusKloosterman.unbalancedRegion (1 - a) (1 - b) ↔
      a < 3 / 5 ∧ b < elementaryUpper a := by
  rw [MobiusKloosterman.unbalanced_boundary_iff (1 - a) (1 - b)
    (by linarith) (by linarith) (by linarith) (by linarith)]
  unfold elementaryUpper
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩

theorem elementary_upper_pieces (a : ℚ) :
    elementaryUpper a =
      if 28 / 47 ≤ a then (4 - 5 * a) / 2
      else if 21 / 38 ≤ a then (8 - 4 * a) / 11
      else if 14 / 27 ≤ a then (7 - 6 * a) / 7
      else (9 - 12 * a) / 5 := by
  unfold elementaryUpper MobiusKloosterman.unbalancedBoundary
  by_cases h₁ : 28 / 47 ≤ a
  · rw [ite_eq_left h₁, ite_eq_left (by linarith : 1 - a ≤ 19 / 47)]
    ring
  · rw [ite_eq_right h₁, ite_eq_right (by linarith : ¬ 1 - a ≤ 19 / 47)]
    by_cases h₂ : 21 / 38 ≤ a
    · rw [ite_eq_left h₂, ite_eq_left (by linarith : 1 - a ≤ 17 / 38)]
      ring
    · rw [ite_eq_right h₂, ite_eq_right (by linarith : ¬ 1 - a ≤ 17 / 38)]
      by_cases h₃ : 14 / 27 ≤ a
      · rw [ite_eq_left h₃, ite_eq_left (by linarith : 1 - a ≤ 13 / 27)]
        ring
      · rw [ite_eq_right h₃, ite_eq_right (by linarith : ¬ 1 - a ≤ 13 / 27)]
        ring

/-- Differences of the two oriented frontiers, with the spectral breakpoint split. -/
theorem oriented_upper_comparison (a : ℚ) :
    (28 / 47 ≤ a → spectralUpper a = elementaryUpper a) ∧
    (21 / 38 ≤ a → a < 28 / 47 →
      spectralUpper a - elementaryUpper a =
        min ((28 - 47 * a) / 22) ((14 * a - 6) / 99) ∧
        elementaryUpper a < spectralUpper a) ∧
    (14 / 27 ≤ a → a < 21 / 38 →
      spectralUpper a - elementaryUpper a = (40 * a - 21) / 63) ∧
    (a < 14 / 27 →
      spectralUpper a - elementaryUpper a = (98 * a - 51) / 45 ∧
        spectralUpper a < elementaryUpper a) := by
  rw [elementary_upper_pieces, spectral_upper_pieces]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ha
    rw [ite_eq_left ha, ite_eq_right (by linarith : ¬ a ≤ 24 / 41)]
  · intro hlo hhi
    rw [ite_eq_right (not_le.mpr hhi), ite_eq_left hlo]
    by_cases hp : a ≤ 24 / 41
    · rw [ite_eq_left hp, min_eq_right (by linarith)]
      exact ⟨by ring, by linarith⟩
    · rw [ite_eq_right hp, min_eq_left (by linarith)]
      exact ⟨by ring, by linarith⟩
  · intro hlo hhi
    rw [ite_eq_right (by linarith : ¬ 28 / 47 ≤ a), ite_eq_right (not_le.mpr hhi), ite_eq_left hlo,
      ite_eq_left (by linarith : a ≤ 24 / 41)]
    ring
  · intro hhi
    rw [ite_eq_right (by linarith : ¬ 28 / 47 ≤ a), ite_eq_right (by linarith : ¬ 21 / 38 ≤ a),
      ite_eq_right (not_le.mpr hhi), ite_eq_left (by linarith : a ≤ 24 / 41)]
    exact ⟨by ring, by linarith⟩

theorem elementary_inside_spectral_union (a b : ℚ)
    (ha : 1 / 2 ≤ a) (ha' : a ≤ 1) (hb : 1 / 2 ≤ b) (hb' : b ≤ 1)
    (he : MobiusKloosterman.unbalancedRegion (1 - a) (1 - b)) :
    b < spectralUpper a ∨ a < spectralUpper b := by
  have he' := ((elementary_upper_interface a b ha ha' hb hb').mp he).2
  by_cases h₁ : a < 21 / 40
  · right
    rw [← spectral_upper_swap_iff, spectral_upper_swap_pieces,
      ite_eq_left (by linarith : a ≤ 22 / 41)]
    rw [elementary_upper_pieces, ite_eq_right (by linarith : ¬ 28 / 47 ≤ a),
      ite_eq_right (by linarith : ¬ 21 / 38 ≤ a)] at he'
    split at he' <;> linarith
  · left
    have h := oriented_upper_comparison a
    by_cases h₂ : 28 / 47 ≤ a
    · rw [h.1 h₂]
      exact he'
    · by_cases h₃ : 21 / 38 ≤ a
      · exact he'.trans (h.2.1 h₃ (lt_of_not_ge h₂)).2
      · have hd := h.2.2.1 (by linarith) (lt_of_not_ge h₃)
        linarith

theorem spectral_product_bound (a b : ℚ) (h₁ : 5 * a + 2 * b ≤ 4)
    (h₂ : 2 * a + 9 * b ≤ 6) :
    a + b ≤ 46 / 41 ∧ (a + b = 46 / 41 ↔ a = 24 / 41 ∧ b = 22 / 41) := by
  refine ⟨by linarith [h₁, h₂], ?_⟩
  constructor
  · intro h
    have hh₁ : 5 * a + 2 * b = 4 := le_antisymm h₁ (by linarith)
    have hh₂ : 2 * a + 9 * b = 6 := le_antisymm h₂ (by linarith)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

theorem elementary_product_bound (a b : ℚ)
    (ha : 1 / 2 ≤ a) (ha' : a ≤ 1) (hb : 1 / 2 ≤ b) (hb' : b ≤ 1)
    (he : MobiusKloosterman.unbalancedRegion (1 - a) (1 - b)) :
    a + b < 52 / 47 := by
  have he' := ((elementary_upper_interface a b ha ha' hb hb').mp he).2
  rw [elementary_upper_pieces] at he'
  split at he'
  · linarith
  · split at he'
    · linarith
    · split at he' <;> linarith

theorem spectral_peak_elementary_gap :
    (24 / 41 : ℚ) + 22 / 41 = 46 / 41 ∧
      22 / 41 - elementaryUpper (24 / 41) = 10 / 451 ∧
      24 / 41 - elementaryUpper (22 / 41) = 13 / 287 ∧
      ¬ MobiusKloosterman.unbalancedRegion (1 - 24 / 41) (1 - 22 / 41) ∧
      ¬ MobiusKloosterman.unbalancedRegion (1 - 22 / 41) (1 - 24 / 41) := by
  have hgap₁ : 22 / 41 - elementaryUpper (24 / 41) = 10 / 451 := by
    norm_num [elementary_upper_pieces]
  have hgap₂ : 24 / 41 - elementaryUpper (22 / 41) = 13 / 287 := by
    norm_num [elementary_upper_pieces]
  refine ⟨by norm_num, hgap₁, hgap₂, ?_, ?_⟩
  · rw [elementary_upper_interface _ _ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    intro h
    linarith [h.2]
  · rw [elementary_upper_interface _ _ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    intro h
    linarith [h.2]

theorem spectral_corner_peak :
    spectralUpper (24 / 41) = 22 / 41 ∧
    cap 1 (24 / 41) (22 / 41) = 5 / 41 ∧
    cutoff 1 (24 / 41) (22 / 41) = 5 / 41 ∧
    branchOne 1 (24 / 41) (22 / 41) = -(27 / 2624) ∧
    branchTwo 1 (24 / 41) (22 / 41) = 0 := by
  norm_num [spectral_upper_pieces, cap, cutoff, branchOne, branchTwo,
    SpectralFiveElevenths.positivePart, SpectralFiveElevenths.ramanujan, max_def, min_def]

theorem spectral_corner_symmetric :
    spectralUpper (6 / 11) = 6 / 11 ∧
    cap 1 (6 / 11) (6 / 11) = 1 / 11 ∧
    cutoff 1 (6 / 11) (6 / 11) = 5 / 33 ∧
    branchOne 1 (6 / 11) (6 / 11) = -(9 / 704) ∧
    branchTwo 1 (6 / 11) (6 / 11) = 0 := by
  norm_num [spectral_upper_pieces, cap, cutoff, branchOne, branchTwo,
    SpectralFiveElevenths.positivePart, SpectralFiveElevenths.ramanujan, max_def, min_def]

theorem spectral_corner_half_bottom :
    spectralUpper (3 / 5) = 1 / 2 ∧
    cap 1 (3 / 5) (1 / 2) = 1 / 10 ∧
    cutoff 1 (3 / 5) (1 / 2) = 1 / 10 ∧
    branchOne 1 (3 / 5) (1 / 2) = -(15 / 512) ∧
    branchTwo 1 (3 / 5) (1 / 2) = -(3 / 80) := by
  norm_num [spectral_upper_pieces, cap, cutoff, branchOne, branchTwo,
    SpectralFiveElevenths.positivePart, SpectralFiveElevenths.ramanujan, max_def, min_def]

theorem spectral_corner_half_left :
    spectralUpper (1 / 2) = 5 / 9 ∧
    cap 1 (1 / 2) (5 / 9) = 1 / 18 ∧
    cutoff 1 (1 / 2) (5 / 9) = 5 / 27 ∧
    branchOne 1 (1 / 2) (5 / 9) = -(1 / 64) ∧
    branchTwo 1 (1 / 2) (5 / 9) = 0 := by
  norm_num [spectral_upper_pieces, cap, cutoff, branchOne, branchTwo,
    SpectralFiveElevenths.positivePart, SpectralFiveElevenths.ramanujan, max_def, min_def]

theorem spectral_corner_density :
    spectralUpper (2 / 3) = 1 / 3 ∧
    cap 1 (2 / 3) (1 / 3) = 0 ∧
    cutoff 1 (2 / 3) (1 / 3) = 0 ∧
    branchOne 1 (2 / 3) (1 / 3) = -(19 / 256) ∧
    branchTwo 1 (2 / 3) (1 / 3) = -(1 / 6) := by
  norm_num [spectral_upper_pieces, cap, cutoff, branchOne, branchTwo,
    SpectralFiveElevenths.positivePart, SpectralFiveElevenths.ramanujan, max_def, min_def]

theorem spectral_corner_leftmost :
    spectralUpper (3 / 7) = 4 / 7 ∧
    cap 1 (3 / 7) (4 / 7) = 0 ∧
    cutoff 1 (3 / 7) (4 / 7) = 4 / 21 ∧
    branchOne 1 (3 / 7) (4 / 7) = -(9 / 448) ∧
    branchTwo 1 (3 / 7) (4 / 7) = 0 := by
  norm_num [spectral_upper_pieces, cap, cutoff, branchOne, branchTwo,
    SpectralFiveElevenths.positivePart, SpectralFiveElevenths.ramanujan, max_def, min_def]

theorem spectral_corner_half_half :
    cap 1 (1 / 2) (1 / 2) = 0 ∧
    cutoff 1 (1 / 2) (1 / 2) = 1 / 6 ∧
    branchOne 1 (1 / 2) (1 / 2) = -(25 / 512) ∧
    branchTwo 1 (1 / 2) (1 / 2) = -(1 / 16) := by
  norm_num [cap, cutoff, branchOne, branchTwo, SpectralFiveElevenths.positivePart,
    SpectralFiveElevenths.ramanujan, max_def, min_def]

theorem spectral_branch_pointwise_counterexample :
    let x : ℚ := 51 / 100
    1 / 2 < x ∧ 1 < x + x ∧ x < spectralUpper x ∧
      branchTwo 1 x x = -(39 / 800) ∧ branchOne 1 x x = -(1047 / 25600) ∧
      branchTwo 1 x x < branchOne 1 x x := by
  norm_num [spectral_upper_pieces, branchOne, branchTwo,
    SpectralFiveElevenths.positivePart, SpectralFiveElevenths.ramanujan, max_def]





/-!
The analytic inputs are the Kuznetsov and spectral large-sieve estimates for
the five rows, and the Vinogradov–Korobov estimate for the unconditional
Möbius sums. The RH corollary uses the Littlewood–Mertens estimate. The
theorems below certify the finite-sum decomposition and weighted tail
inequality used with those inputs.
-/

open scoped BigOperators

theorem zero_mode_product_identity {F : Type*} [CommRing F] (L M : F) :
    L * M - 1 = (L + 1) * M - (M + 1) := by ring

theorem zero_mode_split (S : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℚ) (L M : ℕ → ℚ)
    (D E : ℕ) :
    (∑ x ∈ S, g x * (L x.1 * M x.2 - 1)) =
      ((∑ x ∈ S.filter (fun x => x.1 ≤ D), g x * ((L x.1 + 1) * M x.2)) +
       (∑ x ∈ S.filter (fun x => D < x.1), g x * ((L x.1 + 1) * M x.2))) -
      ((∑ x ∈ S.filter (fun x => x.2 ≤ E), g x * (M x.2 + 1)) +
       (∑ x ∈ S.filter (fun x => E < x.2), g x * (M x.2 + 1))) := by
  simp_rw [← not_le (α := ℕ), Finset.sum_filter_add_sum_filter_not,
    zero_mode_product_identity, mul_sub, Finset.sum_sub_distrib]

theorem zero_mode_mass {ι F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (S : Finset ι) (g u : ι → F) (B : F)
    (h : ∀ x ∈ S, |u x| ≤ B) :
    |∑ x ∈ S, g x * u x| ≤ B * ∑ x ∈ S, |g x| := by
  calc
    _ ≤ ∑ x ∈ S, |g x * u x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ S, B * |g x| := by
      apply Finset.sum_le_sum
      intro x hx
      rw [abs_mul, mul_comm |g x|]
      exact mul_le_mul_of_nonneg_right (h x hx) (abs_nonneg _)
    _ = _ := (Finset.mul_sum ..).symm

theorem zero_mode_weighted_tail {ι F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F]
    (S : Finset ι) (index : ι → ℕ) (D : ℕ)
    (g u w : ι → F) (B W : F) (hB : 0 ≤ B) (hW : 0 < W)
    (hw : ∀ x ∈ S, 0 ≤ w x)
    (h : ∀ x ∈ S, D < index x → |u x| ≤ B ∧ W ≤ w x) :
    |∑ x ∈ S.filter (fun x => D < index x), g x * u x| ≤
      (B / W) * ∑ x ∈ S, |g x| * w x := by
  have hBW : 0 ≤ B / W := div_nonneg hB hW.le
  calc
    _ ≤ ∑ x ∈ S.filter (fun x => D < index x), |g x * u x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ S.filter (fun x => D < index x), (B / W) * (|g x| * w x) := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨hxS, hDx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hu, hwx⟩ := h x hxS hDx
      have hquot : |u x| ≤ B / W * w x := calc
        |u x| ≤ B := hu
        _ = B / W * W := (div_mul_cancel₀ _ hW.ne').symm
        _ ≤ B / W * w x := mul_le_mul_of_nonneg_left hwx hBW
      rw [abs_mul]
      calc
        |g x| * |u x| ≤ |g x| * (B / W * w x) :=
          mul_le_mul_of_nonneg_left hquot (abs_nonneg _)
        _ = _ := by ring
    _ ≤ ∑ x ∈ S, (B / W) * (|g x| * w x) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      exact fun x hx _ => mul_nonneg hBW (mul_nonneg (abs_nonneg _) (hw x hx))
    _ = _ := (Finset.mul_sum ..).symm



theorem zero_mode_head_quotient {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {D d : F} (hd : 0 < d) (h : d ≤ D) : D ≤ D ^ 2 / d := by
  apply (le_div_iff₀ hd).2
  have hmul := mul_le_mul_of_nonneg_left h (hd.le.trans h)
  simpa only [pow_two] using hmul



end UnconditionalAsymmetricGoldbach
