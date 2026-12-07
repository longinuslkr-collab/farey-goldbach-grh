import Init

/-!
# Paper 33 finite kernel

This file formalizes the finite subset and degree arguments, the algebraic
monotonicity and concavity sign assertions, the Richert support test, the
minimax bound for disjoint pairing, and the exact rational certificate chain.
Roughness and degree sharpness are stated in the finite exponent model.

The analytic inputs of Iwaniec (1980), Merikoski (2023), and Grimmelt and
Merikoski (2025) are supplied by the paper. The BigInt mesh with Q = 4000
and 113,906,883 triple boxes is supplied by paper33_exact_grid.js.
Its sums pairUnits = 618852869068 and tripleUnits = 4310115748889, with
scale = 10^14, enter the rational chain as explicit integer inputs.
The finite atanh enclosures certify rational inequalities. Their
interpretation for the real logarithm comes from the analytic argument.
-/

namespace FareyGoldbach.QuadraticCommonRootP3.Ledger

/-- External sums used by the four-factor certificate. -/
structure GridTotals where
  pairUnits : Nat
  tripleUnits : Nat
  scale : Nat

/-- Integer input from the certified mesh. -/
def gridInput : GridTotals := ⟨618852869068, 4310115748889, 10^14⟩

def tau : Rat := 127 / 100
def top : Rat := 1316 / 1000
def Y : Rat := 13775 / 10000
def v : Rat := 55 / 10
def kappa : Rat := 7502 / 10000
def sCap : Rat := 23847 / 10000
def alpha : Rat := v - 1
def beta : Rat := v * kappa

/-- Partial sum of `log x = 2 atanh ((x-1)/(x+1))` using 32 terms. -/
def atanhPartial (x : Rat) : Rat :=
  let u := (x - 1) / (x + 1)
  (List.range 32).foldl (fun total (j : Nat) =>
    total + 2 * u ^ (2 * j + 1) / (2 * (j : Rat) + 1)) 0

/-- Rational geometric remainder bound for the 32-term logarithm formula. -/
def atanhTail (x : Rat) : Rat :=
  let u := (x - 1) / (x + 1)
  2 * (u ^ 65).abs / (65 * (1 - u ^ 2))

def logLower (x : Rat) : Rat := atanhPartial x - atanhTail x
def logUpper (x : Rat) : Rat := atanhPartial x + atanhTail x

def gLow : Rat := logLower (alpha - beta / top) / top
def gHigh : Rat := logUpper (alpha - beta / top) / top

def F6Lower : Rat :=
  555 / 1000 * (1 / 3 + logLower (3 / 2) + 6 * logLower (9 / 10))

def bottomUpper : Rat := 715545 / 1000000 - F6Lower
def tailLower : Rat := 1 - bottomUpper - 2 * (top ^ 2 - (5 / 4 : Rat) ^ 2)

def primitiveLower (t : Rat) : Rat :=
  let u := alpha * t - beta
  u / alpha * (logLower u - 1) - t * (logUpper t - 1)

def primitiveUpper (t : Rat) : Rat :=
  let u := alpha * t - beta
  u / alpha * (logUpper u - 1) - t * (logLower t - 1)

def sourceLower : Rat :=
  (gLow * tailLower + 4 * (primitiveLower top - primitiveUpper tau)) / 4

def firstFive : Rat := tau / v
def switchFive : Rat := Y / v
def lastFive : Rat := Y / 5

def fivePrimitive (t : Rat) : Rat :=
  let u := Y / t;
  -u ^ 3 / 3 + 15 * u ^ 2 / 2 - 75 * u

def fiveUpper : Rat :=
  (4 * (v - 5) ^ 3 * logUpper ((1 / 4 : Rat) / firstFive)
    + 3 * (v - 5) ^ 3 * logUpper (switchFive / (1 / 4))
    + 3 * (fivePrimitive lastFive - fivePrimitive switchFive
      - 125 * logLower (lastFive / switchFive))) / 576

def fourUpper (totals : GridTotals) : Rat :=
  (totals.pairUnits : Rat) / (4 * (totals.scale : Rat))
    + (totals.tripleUnits : Rat) / (4 * (totals.scale : Rat))

def surplus (totals : GridTotals) : Rat := sourceLower - fourUpper totals - fiveUpper

def b : Rat := (Y - 10001 / 10000) / (Y - kappa)
def eta (y : Rat) : Rat := 4 - y / (b * (y - kappa)) - 1 / 10000
def s0 : Rat := 1 / (b * (1 - eta Y))
def slope : Rat := 1 / b - 1

def iLow : Rat :=
  logLower (b * s0) + slope * logLower ((1 - b) / (1 - 1 / s0))

def iHigh : Rat :=
  logUpper (b * s0) + slope * logUpper ((1 - b) / (1 - 1 / s0))

def GLow : Rat := logLower (s0 - 1) - iHigh / eta Y
def GHigh : Rat := logUpper (s0 - 1) - iLow / eta Y
def G2Low : Rat := logLower (s0 - 1) - iHigh / eta 2

def matchingLower (totals : GridTotals) : Rat :=
  GLow * surplus totals / (6 * Y * gHigh + 4 * GLow)

/-- The logarithm arguments used in the source, deletion, and Richert bounds. -/
def certificateLogArguments : List Rat :=
  [alpha - beta / top, alpha - beta / Y, alpha - beta / tau, sCap - 1,
    alpha * top - beta, top, alpha * tau - beta, tau, 3 / 2, 9 / 10, 2,
    (1 / 4) / firstFive, switchFive / (1 / 4), lastFive / switchFive,
    b * s0, (1 - b) / (1 - 1 / s0), s0 - 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certificate_logarithm_domain :
    ∀ x ∈ certificateLogArguments, 0 < x ∧ logLower x ≤ logUpper x := by
  intro x hx
  have h : certificateLogArguments.all
      (fun t => decide (0 < t ∧ logLower t ≤ logUpper t)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local_parameter_certificate :
    (Y - kappa) / s0 = (12266887 / 50000000 : Rat) ∧
    (23 / 100 : Rat) < (Y - kappa) / s0 ∧
    2 < s0 ∧ s0 < 3 ∧ 1 / s0 < b ∧ b < 1 ∧ 0 < eta Y ∧ 0 < eta 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_tail_certificate :
    (6925 / 10000 : Rat) < logLower 2 ∧
    (3875 / 10000 : Rat) < logLower (3 / 2) ∧
    (591826178 / 10^10 : Rat) < F6Lower ∧
    bottomUpper < (656362383 / 10^9 : Rat) ∧ 0 < tailLower := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem monotonicity_endpoint_certificate :
    logUpper (alpha - beta / Y) < beta / (alpha * Y - beta) ∧
    0 < logLower (alpha - beta / tau) ∧
    Y * gHigh < logLower (sCap - 1) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem five_factor_breakpoints :
    (2 / 9 : Rat) < firstFive ∧ firstFive < 1 / 4 ∧
    (1 / 4 : Rat) < switchFive ∧ switchFive < lastFive ∧
    lastFive < 2 / 7 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_and_deletion_certificate :
    (126470406 / 10^10 : Rat) < sourceLower ∧
    fiveUpper < (852122 / 10^10 : Rat) ∧ 0 < surplus gridInput := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem richert_endpoint_certificate :
    0 < iLow ∧ (147667785 / 10^10 : Rat) < GLow ∧
    2 * GHigh / Y < G2Low ∧ 0 < GLow / Y ∧ GLow / Y < gHigh := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Compare the upper Richert endpoint with the lower source coefficient. -/
theorem richert_strong_bridge_certificate :
    GHigh / Y < gLow := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matching_constant_certificate :
    (175735 / 10^11 : Rat) < matchingLower gridInput ∧
    (175 / 10^8 : Rat) < (175735 / 10^11 : Rat) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem grid_mass_certificate :
    0 < gridInput.scale ∧
    fourUpper gridInput = (4928968617957 / 400000000000000 : Rat) := by decide +kernel

/-- The numerical conclusion takes the three externally computed grid integers as inputs. -/
theorem matching_constant_of_grid_counts (totals : GridTotals)
    (hPair : totals.pairUnits = 618852869068)
    (hTriple : totals.tripleUnits = 4310115748889)
    (hScale : totals.scale = 10^14) :
    0 < surplus totals ∧
    (175735 / 10^11 : Rat) < matchingLower totals ∧
    (175 / 10^8 : Rat) < matchingLower totals := by
  have ht : totals = gridInput := by
    cases totals with
    | mk pairs triples units =>
        change pairs = 618852869068 at hPair
        change triples = 4310115748889 at hTriple
        change units = 10^14 at hScale
        subst pairs
        subst triples
        subst units
        rfl
  rw [ht]
  have hlo := matching_constant_certificate.2
  have hhi := matching_constant_certificate.1
  have hfinal : (175 / 10^8 : Rat) < matchingLower gridInput :=
    Rat.lt_iff_le_and_not_ge.mpr ⟨Rat.le_trans (Rat.le_of_lt hlo) (Rat.le_of_lt hhi),
      fun hback => (Rat.lt_iff_le_and_not_ge.mp hhi).2
        (Rat.le_trans hback (Rat.le_of_lt hlo))⟩
  exact ⟨source_and_deletion_certificate.2.2, matching_constant_certificate.1,
    hfinal⟩

end FareyGoldbach.QuadraticCommonRootP3.Ledger


namespace FareyGoldbach.QuadraticCommonRootP3.Series

private theorem nonnegDiv {x d : Rat} (hx : 0 ≤ x) (hd : 0 < d) : 0 ≤ x / d := by
  apply (Rat.le_iff_lt_or_eq).2
  rcases Rat.le_iff_lt_or_eq.mp hx with h | h
  · left
    apply (Rat.lt_div_iff hd).2
    rw [Rat.mul_comm (0 : Rat), Rat.mul_zero]
    exact h
  · right
    rw [← h]
    simp [Rat.div_def, Rat.mul_comm]

private theorem divLE {x d y : Rat} (hd : 0 < d) : x / d ≤ y ↔ x ≤ y * d := by
  have hn : d ≠ 0 := Ne.symm (Rat.lt_iff_le_and_ne.1 hd).2
  constructor
  · intro h
    have hh := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hd)
    rwa [Rat.div_mul_cancel hn] at hh
  · intro h
    apply Rat.le_of_mul_le_mul_right _ hd
    rwa [Rat.div_mul_cancel hn]

private theorem recipLE {d e : Rat} (hd : 0 < d) (hde : d ≤ e) :
    1 / e ≤ 1 / d := by
  have he : 0 < e := by
    apply Rat.lt_iff_le_and_not_ge.2
    exact ⟨Rat.le_trans (Rat.le_of_lt hd) hde,
      fun h => (Rat.lt_iff_le_and_not_ge.1 hd).2 (Rat.le_trans hde h)⟩
  apply (divLE he).2
  calc
    (1 : Rat) = (1 / d) * d := (Rat.div_mul_cancel (Ne.symm (Rat.lt_iff_le_and_ne.1 hd).2)).symm
    _ ≤ (1 / d) * e := Rat.mul_le_mul_of_nonneg_left hde (nonnegDiv (by decide) hd)

/-- The positive series obtained by factoring out the first odd power in a
finite tail. The initial odd denominator is represented by `d`. -/
def tailWeight (q : Rat) : Nat → Rat → Rat
  | 0, _ => 0
  | n + 1, d => 1 / d + q * tailWeight q n (d + 2)

private theorem geometricBalance {q d : Rat} (hq : q < 1) (hd : 0 < d) :
    1 / d + q * (1 / (d * (1 - q))) = 1 / (d * (1 - q)) := by
  have hK := Rat.mul_pos hd ((Rat.lt_iff_sub_pos _ _).1 hq)
  have hnD : d ≠ 0 := Ne.symm (Rat.lt_iff_le_and_ne.1 hd).2
  have hnK : d * (1 - q) ≠ 0 := Ne.symm (Rat.lt_iff_le_and_ne.1 hK).2
  have hProd :
      (1 / d + q * (1 / (d * (1 - q)))) * (d * (1 - q)) =
      (1 / (d * (1 - q))) * (d * (1 - q)) := by
    rw [Rat.add_mul, ← Rat.mul_assoc (1 / d) d (1 - q),
      Rat.mul_assoc q (1 / (d * (1 - q))) (d * (1 - q)),
      Rat.div_mul_cancel hnD, Rat.div_mul_cancel hnK, Rat.mul_comm (1 : Rat), Rat.mul_one,
      Rat.mul_one, Rat.sub_add_cancel]
  exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (hProd ▸ Rat.le_refl) hK)
    (Rat.le_of_mul_le_mul_right (hProd.symm ▸ Rat.le_refl) hK)

theorem finite_tail_weight_bound (q d : Rat) (n : Nat)
    (hq : 0 ≤ q) (hOne : q < 1) (hd : 0 < d) :
    0 ≤ tailWeight q n d ∧ tailWeight q n d ≤ 1 / (d * (1 - q)) := by
  induction n generalizing d with
  | zero => exact ⟨Rat.le_refl, nonnegDiv (by decide) (Rat.mul_pos hd ((Rat.lt_iff_sub_pos _ _).1 hOne))⟩
  | succ n ih =>
    have hd2 : 0 < d + 2 := by
      have h := (Rat.add_lt_add_right (c := d)).2 (show (0 : Rat) < 2 by decide)
      rw [Rat.add_comm (0 : Rat), Rat.add_zero, Rat.add_comm (2 : Rat)] at h
      apply Rat.lt_iff_le_and_not_ge.2
      exact ⟨Rat.le_trans (Rat.le_of_lt hd) (Rat.le_of_lt h),
        fun h' => (Rat.lt_iff_le_and_not_ge.1 hd).2 (Rat.le_trans (Rat.le_of_lt h) h')⟩
    have hk : 0 < 1 - q := (Rat.lt_iff_sub_pos _ _).1 hOne
    have hSmall := ih (d + 2) hd2
    have hDE : d ≤ d + 2 := by
      have h := (Rat.add_le_add_left (c := d)).2 (show (0 : Rat) ≤ 2 by decide)
      rwa [Rat.add_zero] at h
    constructor
    · exact Rat.add_nonneg (nonnegDiv (by decide) hd) (Rat.mul_nonneg hq hSmall.1)
    · calc
        tailWeight q (n + 1) d =
            1 / d + q * tailWeight q n (d + 2) := rfl
        _ ≤ 1 / d + q * (1 / ((d + 2) * (1 - q))) :=
          (Rat.add_le_add_left).2 (Rat.mul_le_mul_of_nonneg_left hSmall.2 hq)
        _ ≤ 1 / d + q * (1 / (d * (1 - q))) :=
          (Rat.add_le_add_left).2 (Rat.mul_le_mul_of_nonneg_left
            (recipLE (Rat.mul_pos hd hk) (Rat.mul_le_mul_of_nonneg_right hDE (Rat.le_of_lt hk))) hq)
        _ = 1 / (d * (1 - q)) := geometricBalance hOne hd

private theorem leAbs (x : Rat) : x ≤ x.abs := by
  by_cases h : 0 ≤ x
  · rw [Rat.abs_of_nonneg h]
    exact Rat.le_refl
  · have hx : x ≤ 0 := (Rat.le_total (a := x) (b := 0)).resolve_right h
    have hy : 0 ≤ -x := by simpa only [Rat.neg_zero] using Rat.neg_le_neg hx
    rw [Rat.abs_of_nonpos hx]
    exact Rat.le_trans hx hy

private theorem ltChain {a b c : Rat} (h : a < b) (h' : b < c) : a < c :=
  Rat.lt_iff_le_and_not_ge.2
    ⟨Rat.le_trans (Rat.le_of_lt h) (Rat.le_of_lt h'),
      fun h'' => (Rat.lt_iff_le_and_not_ge.1 h).2
        (Rat.le_trans (Rat.le_of_lt h') h'')⟩

private theorem squareLTOne {r : Rat} (h0 : 0 ≤ r) (h1 : r < 1) : r ^ 2 < 1 := by
  have h := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h1) h0
  rw [Rat.mul_one] at h
  rw [show r ^ 2 = r * r from by simp [Rat.pow_succ, Rat.mul_comm]]
  apply Rat.lt_iff_le_and_not_ge.2
  exact ⟨Rat.le_trans h (Rat.le_of_lt h1),
    fun hh => (Rat.lt_iff_le_and_not_ge.1 h1).2 (Rat.le_trans hh h)⟩

theorem atanh_argument_contraction (x : Rat) (hx : 0 < x) :
    ((x - 1) / (x + 1)) ^ 2 < 1 := by
  let r := (x - 1) / (x + 1)
  have hd : 0 < x + 1 := by
    have h := (Rat.add_lt_add_right (c := (1 : Rat))).2 hx
    rw [Rat.add_comm (0 : Rat), Rat.add_zero] at h
    exact ltChain (by decide : (0 : Rat) < 1) h
  have hr : r < 1 := by
    apply (Rat.div_lt_iff hd).2
    rw [Rat.mul_comm (1 : Rat), Rat.mul_one, Rat.sub_eq_add_neg]
    exact (Rat.add_lt_add_left).2 (by decide : (-1 : Rat) < 1)
  have hrNeg : -1 < r := by
    apply (Rat.lt_div_iff hd).2
    rw [Rat.neg_mul, Rat.mul_comm (1 : Rat), Rat.mul_one, Rat.neg_add, Rat.sub_eq_add_neg]
    apply (Rat.add_lt_add_right).2
    exact ltChain (by simpa only [Rat.neg_zero] using Rat.neg_lt_neg hx) hx
  by_cases h : 0 ≤ r
  · exact squareLTOne h hr
  · have hn : r ≤ 0 := (Rat.le_total (a := r) (b := 0)).resolve_right h
    have h0 : 0 ≤ -r := by simpa only [Rat.neg_zero] using Rat.neg_le_neg hn
    have h1 : -r < 1 := by simpa only [Rat.neg_neg] using Rat.neg_lt_neg hrNeg
    have hSq := squareLTOne h0 h1
    have h' : (-r) ^ 2 = r ^ 2 := by
      simp only [Rat.pow_succ, Rat.pow_zero, Rat.mul_comm (1 : Rat), Rat.mul_one,
        Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rwa [h'] at hSq

private theorem tailProductBound (x w d : Rat) (hw : 0 ≤ w) (hBound : w ≤ 1 / d) :
    x * w ≤ x.abs / d := by
  calc
    x * w ≤ x.abs * w := Rat.mul_le_mul_of_nonneg_right (leAbs x) hw
    _ ≤ x.abs * (1 / d) := Rat.mul_le_mul_of_nonneg_left hBound Rat.abs_nonneg
    _ = x.abs / d := by simp only [Rat.div_def, Rat.mul_one, Rat.mul_comm (1 : Rat)]

/-- Every finite extension of the 32-term rational series remains inside
the rational remainder envelope. The infinite-series interpretation is separate. -/
theorem finite_atanh_enclosure (center r : Rat) (n : Nat) (hr : r ^ 2 < 1) :
    let tail := 2 * r ^ 65 * tailWeight (r ^ 2) n 65
    let radius := 2 * (r ^ 65).abs / (65 * (1 - r ^ 2))
    center - radius ≤ center + tail ∧ center + tail ≤ center + radius := by
  let d : Rat := 65 * (1 - r ^ 2)
  let w : Rat := tailWeight (r ^ 2) n 65
  let x : Rat := r ^ 65
  have hSq : 0 ≤ r ^ 2 := by
    rw [show r ^ 2 = r * r from by simp [Rat.pow_succ, Rat.mul_comm]]
    rcases Rat.le_total (a := 0) (b := r) with hp | hn
    · exact Rat.mul_nonneg hp hp
    · have hneg : 0 ≤ -r := by simpa only [Rat.neg_zero] using Rat.neg_le_neg hn
      simpa only [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] using Rat.mul_nonneg hneg hneg
  have h := finite_tail_weight_bound (r ^ 2) 65 n hSq hr (by decide)
  have halfUpper : x * w ≤ x.abs / d := tailProductBound x w d h.1 h.2
  have halfLower' : (-x) * w ≤ x.abs / d := by
    simpa only [Rat.abs_neg] using tailProductBound (-x) w d h.1 h.2
  have upper := Rat.mul_le_mul_of_nonneg_left halfUpper (show (0 : Rat) ≤ 2 by decide)
  have lower := Rat.neg_le_neg
    (Rat.mul_le_mul_of_nonneg_left halfLower' (show (0 : Rat) ≤ 2 by decide))
  change center - 2 * x.abs / d ≤ center + (2 * x * w) ∧
    center + (2 * x * w) ≤ center + 2 * x.abs / d
  constructor
  · rw [Rat.sub_eq_add_neg]
    apply (Rat.add_le_add_left).2
    simpa only [Rat.div_def, Rat.mul_assoc, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] using lower
  · apply (Rat.add_le_add_left).2
    simpa only [Rat.div_def, Rat.mul_assoc] using upper


end FareyGoldbach.QuadraticCommonRootP3.Series

namespace FareyGoldbach.QuadraticCommonRootP3.Degree

/-- An ordered finite subset of the labelled coordinates. -/
inductive Mask : Nat → Type
  | empty : Mask 0
  | cons : Bool → Mask n → Mask (n + 1)

namespace Mask

def card : Mask n → Nat
  | .empty => 0
  | .cons b m => (if b then 1 else 0) + m.card

def compl : Mask n → Mask n
  | .empty => .empty
  | .cons b m => .cons (!b) m.compl

def full : (n : Nat) → Mask n
  | 0 => .empty
  | n + 1 => .cons true (full n)

def get : Mask n → Fin n → Bool
  | .empty, i => Fin.elim0 i
  | .cons b m, i => Fin.cases b m.get i

def weight : {n : Nat} → Mask n → (Fin n → Rat) → Rat
  | _, .empty, _ => 0
  | _, .cons b m, e => (if b then e 0 else 0) + m.weight (fun i => e i.succ)

def total (e : Fin n → Rat) : Rat := (full n).weight e

def disjoint : Mask n → Mask n → Prop
  | .empty, .empty => True
  | .cons b m, .cons c t => (b = true → c = false) ∧ m.disjoint t

def all : (n : Nat) → List (Mask n)
  | 0 => [.empty]
  | n + 1 => (all n).flatMap (fun m => [.cons false m, .cons true m.compl])

private theorem compl_compl (m : Mask n) : m.compl.compl = m := by
  induction m with
  | empty => rfl
  | cons b m ih => cases b <;> simp [compl, ih]

theorem all_nodup (n : Nat) : (all n).Nodup := by
  induction n with
  | zero => simp [all]
  | succ n ih =>
    rw [all, List.Nodup, List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro m _
      simp [List.pairwise_cons]
    · apply List.Pairwise.imp _ ih
      intro m t h x hx y hy
      simp at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> subst x <;> subst y
      · intro h'
        exact h (Mask.cons.inj h').2
      · intro h'
        cases h'
      · intro h'
        cases h'
      · intro h'
        have hh := congrArg compl (Mask.cons.inj h').2
        exact h (by simpa only [compl_compl] using hh)

private theorem disjoint_compl (m : Mask n) : m.disjoint m.compl := by
  induction m with
  | empty => trivial
  | cons b m ih => cases b <;> simp [disjoint, compl, ih]

private theorem card_add_compl (m : Mask n) : m.card + m.compl.card = n := by
  induction m with
  | empty => rfl
  | cons b m ih => cases b <;> simp [card, compl] <;> omega

private theorem weight_compl (m : Mask n) (e : Fin n → Rat) :
    m.weight e + m.compl.weight e = total e := by
  induction m with
  | empty => simp [weight, compl, total, full, Rat.add_zero]
  | cons b m ih =>
    have h := ih (fun i => e i.succ)
    cases b <;> simp [weight, compl, total, full] at h ⊢ <;> grind

private theorem compl_get (m : Mask n) (i : Fin n) : m.compl.get i = !m.get i := by
  induction m with
  | empty => exact Fin.elim0 i
  | cons b m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simpa [compl, get] using ih j

private theorem weight_disjoint_le (m t : Mask n) (e : Fin n → Rat)
    (hp : ∀ i, 0 ≤ e i) (hd : m.disjoint t) :
    m.weight e + t.weight e ≤ total e := by
  induction m with
  | empty =>
    cases t
    simp [weight, total, full, Rat.add_zero]
  | cons b m ih =>
    cases t with
    | cons c t =>
      change (b = true → c = false) ∧ m.disjoint t at hd
      have hab := hd.1
      have ht := ih t (fun i => e i.succ) (fun i => hp i.succ) hd.2
      have hp0 := hp 0
      cases b <;> cases c <;>
        simp [weight, total, full] at hab ht ⊢ <;> grind

private theorem lin_lower (m : Mask n) (e : Fin n → Rat) (p : Rat)
    (hp : ∀ i, p ≤ e i) : (m.card : Rat) * p ≤ m.weight e := by
  induction m with
  | empty => simp [card, weight]
  | cons b m ih =>
    have h := ih (fun i => e i.succ) (fun i => hp i.succ)
    have h0 := hp 0
    cases b <;> simp [card, weight] <;> grind

private theorem lin_upper (m : Mask n) (e : Fin n → Rat) (p : Rat)
    (hp : ∀ i, e i ≤ p) : m.weight e ≤ (m.card : Rat) * p := by
  induction m with
  | empty => simp [card, weight]
  | cons b m ih =>
    have h := ih (fun i => e i.succ) (fun i => hp i.succ)
    have h0 := hp 0
    cases b <;> simp [card, weight] <;> grind

private theorem lin_lower_marked (m : Mask n) (e : Fin n → Rat) (p : Rat)
    (hp : ∀ i, p ≤ e i) (i : Fin n) (hi : m.get i = true) :
    (m.card : Rat) * p + (e i - p) ≤ m.weight e := by
  induction m with
  | empty => exact Fin.elim0 i
  | cons b m ih =>
    revert hi
    refine Fin.cases ?_ (fun j => ?_) i
    · intro h
      have h' := lin_lower m (fun j => e j.succ) p (fun j => hp j.succ)
      cases b <;> simp [get, card, weight] at h ⊢ <;> grind
    · intro h
      have h' := ih (fun j => e j.succ) (fun j => hp j.succ) j (by simpa [get] using h)
      have h0 := hp 0
      cases b <;> simp [card, weight] <;> grind

theorem mem_all (m : Mask n) : m ∈ all n := by
  induction n with
  | zero => cases m; simp [all]
  | succ _ ih =>
    cases m with
    | cons b m =>
      rw [all, List.mem_flatMap]
      cases b with
      | false => exact ⟨m, ih m, by simp⟩
      | true => exact ⟨m.compl, ih m.compl, by simp [compl_compl]⟩

end Mask

def eligible (threshold : Rat) (e : Fin n → Rat) (m : Mask n) : Prop :=
  1 ≤ m.card ∧ m.card ≤ 3 ∧ threshold ≤ m.weight e

instance (threshold : Rat) (e : Fin n → Rat) (m : Mask n) :
    Decidable (eligible threshold e m) := by
  unfold eligible
  infer_instance

def degree (threshold : Rat) (e : Fin n → Rat) : Nat :=
  (Mask.all n).countP (fun m => decide (eligible threshold e m))

theorem heavy_subsets_intersect (e : Fin n → Rat) (hpos : ∀ i, (23 / 100 : Rat) < e i)
    (ht : Mask.total e ≤ 2) (m t : Mask n) (hm : (127 / 100 : Rat) ≤ m.weight e)
    (hh : (127 / 100 : Rat) ≤ t.weight e) : ¬ m.disjoint t := by
  intro h
  have h0 : ∀ i, 0 ≤ e i := fun i => by have := hpos i; grind
  have := Mask.weight_disjoint_le m t e h0 h
  grind

theorem complementary_subsets_exclusive (e : Fin n → Rat)
    (hpos : ∀ i, (23 / 100 : Rat) < e i) (ht : Mask.total e ≤ 2) (m : Mask n) :
    ¬ (eligible (127 / 100) e m ∧ eligible (127 / 100) e m.compl) := by
  intro h
  exact heavy_subsets_intersect e hpos ht m m.compl h.1.2.2 h.2.2.2 (Mask.disjoint_compl m)

private theorem omitted_le (e : Fin n → Rat) (hpos : ∀ i, (23 / 100 : Rat) < e i)
    (ht : Mask.total e ≤ 2) (m : Mask n) (limit : Nat) (threshold : Rat)
    (hm : threshold ≤ m.weight e) (hgap : 2 - threshold < ((limit + 1 : Nat) : Rat) * (23 / 100)) :
    m.compl.card ≤ limit := by
  have hp : ∀ i, (23 / 100 : Rat) ≤ e i := fun i => by have := hpos i; grind
  have hlow := Mask.lin_lower m.compl e (23 / 100) hp
  have heq := Mask.weight_compl m e
  by_cases h : m.compl.card ≤ limit
  · exact h
  · have hn : limit + 1 ≤ m.compl.card := by omega
    have hRat := Rat.natCast_le_natCast.mpr hn
    have hmul : (((limit + 1 : Nat) : Rat) * (23 / 100)) ≤ (m.compl.card : Rat) * (23 / 100) := by
      exact Rat.mul_le_mul_of_nonneg_right hRat (by decide +kernel)
    grind

private theorem maxCoord (e : Fin (n+1) → Rat) : ∃ i, ∀ j, e j ≤ e i := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    intro j
    exact Fin.cases Rat.le_refl (fun a => Fin.elim0 a) j
  | succ _ ih =>
    obtain ⟨i, hm⟩ := ih (fun j => e j.succ)
    rcases Rat.le_total (a := e 0) (b := e i.succ) with h | h
    · exact ⟨i.succ, fun j => Fin.cases h hm j⟩
    · exact ⟨0, fun j => Fin.cases Rat.le_refl (fun a => Rat.le_trans (hm a) h) j⟩

private def good (threshold : Rat) (e : Fin n → Rat) (m : Mask n) : Bool :=
  decide (eligible threshold e m)

private theorem good_spec {threshold : Rat} {e : Fin n → Rat} {m : Mask n} :
    good threshold e m = true ↔ eligible threshold e m := by simp [good]

private theorem pair_count_bound (l : List (Mask n)) (P Q : Mask (n+1) → Bool)
    (hdis : ∀ m, ¬ (P (Mask.cons false m) = true ∧ P (Mask.cons true m.compl) = true))
    (hsub : ∀ m, P m = true → Q m = true) :
    (l.flatMap (fun m => [Mask.cons false m, Mask.cons true m.compl])).countP P ≤
      l.countP (fun m => Q (Mask.cons false m) || Q (Mask.cons true m.compl)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hdis a
    have hf := hsub (Mask.cons false a)
    have hg := hsub (Mask.cons true a.compl)
    have hstep : [Mask.cons false a, Mask.cons true a.compl].countP P ≤
        if Q (Mask.cons false a) || Q (Mask.cons true a.compl) then 1 else 0 := by
      cases h1 : P (Mask.cons false a) <;> cases h2 : P (Mask.cons true a.compl) <;>
        cases q1 : Q (Mask.cons false a) <;> cases q2 : Q (Mask.cons true a.compl) <;>
        simp [h1, h2, q1, q2] at *
    simp only [List.flatMap_cons, List.countP_cons, List.countP_append] at *
    omega

private def possible (limit : Nat) (m : Mask n) : Bool :=
  decide (1 ≤ m.card ∧ m.card ≤ 3 ∧ m.compl.card ≤ limit)

private def pairBudget (limit n : Nat) : Nat :=
  (Mask.all n).countP (fun m => possible limit (Mask.cons false m) ||
      possible limit (Mask.cons true m.compl))

private theorem cap_by_pairBudget (e : Fin (n+1) → Rat)
    (hpos : ∀ i, (23 / 100 : Rat) < e i) (ht : Mask.total e ≤ 2)
    (limit : Nat) (threshold : Rat) (hth : (127 / 100 : Rat) ≤ threshold)
    (hgap : 2 - threshold < ((limit+1 : Nat) : Rat) * (23 / 100)) :
    degree threshold e ≤ pairBudget limit n := by
  apply pair_count_bound (Mask.all n) (good threshold e) (possible limit)
  · intro m h
    have hf := (good_spec.mp h.1).2.2
    have hg := (good_spec.mp h.2).2.2
    have hd := Mask.disjoint_compl (Mask.cons false m)
    exact heavy_subsets_intersect e hpos ht _ _
      (Rat.le_trans hth hf) (Rat.le_trans hth hg) hd
  · intro m h
    have hg := good_spec.mp h
    have hc := omitted_le e hpos ht m limit threshold hg.2.2 hgap
    simp [possible, hg.1, hg.2.1, hc]

theorem union_degree_le_ten (e : Fin k → Rat)
    (hpos : ∀ i, (23 / 100 : Rat) < e i) (ht : Mask.total e ≤ 2)
    (hne : ∃ m, eligible (127 / 100) e m) :
    k ≤ 6 ∧ degree (127 / 100) e ≤ 10 := by
  obtain ⟨m, hm⟩ := hne
  have hc := omitted_le e hpos ht m 3 (127 / 100) hm.2.2 (by decide +kernel)
  have hsum := Mask.card_add_compl m
  have hmin := hm.1
  have hmax := hm.2.1
  have hk : k ≤ 6 := by omega
  refine ⟨hk, ?_⟩
  have casesK : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases casesK with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Nat.le_trans
      (cap_by_pairBudget e hpos ht 3 (127 / 100) (by decide +kernel) (by decide +kernel))
      (by decide +kernel)

private def smallThreshold : Rat := 13775 / 10000

private theorem mark_large (e : Fin n → Rat)
    (hpos : ∀ j, (23 / 100 : Rat) < e j) (ht : Mask.total e ≤ 2)
    (m : Mask n) (hm : eligible smallThreshold e m)
    (i : Fin n) (low : Nat) (hlow : low ≤ m.compl.card)
    (hgap : 2 - smallThreshold < (low : Rat) * (23 / 100) + (e i - 23 / 100)) :
    m.get i = true := by
  cases h : m.get i with
  | true => rfl
  | false =>
    have hp : ∀ j, (23 / 100 : Rat) ≤ e j := fun j => by have := hpos j; grind
    have hc : m.compl.get i = true := by rw [Mask.compl_get, h]; rfl
    have heq := Mask.weight_compl m e
    have hupper := hm.2.2
    have hprice := Mask.lin_lower_marked m.compl e (23 / 100) hp i hc
    have hRat := Rat.natCast_le_natCast.mpr hlow
    have hmul : (low : Rat) * (23 / 100) ≤ (m.compl.card : Rat) * (23 / 100) :=
      Rat.mul_le_mul_of_nonneg_right hRat (by decide +kernel)
    grind

private def markedSizes (low : Nat) (i : Fin n) (m : Mask n) : Bool :=
  m.get i && decide (low ≤ m.card ∧ m.card ≤ 3)

private theorem count_marked (threshold : Rat) (e : Fin n → Rat) (low : Nat) (i : Fin n)
    (h : ∀ m, eligible threshold e m → m.get i = true ∧ low ≤ m.card) :
    degree threshold e ≤ (Mask.all n).countP (markedSizes low i) := by
  apply List.countP_mono_left
  intro m _ hp
  have hh := of_decide_eq_true hp
  have hs := h m hh
  simp [markedSizes, hs.1, hs.2, hh.2.1]

private theorem small_omit (e : Fin n → Rat)
    (hpos : ∀ j, (23 / 100 : Rat) < e j) (ht : Mask.total e ≤ 2)
    (m : Mask n) (hm : eligible smallThreshold e m) :
    m.compl.card ≤ 2 :=
  omitted_le e hpos ht m 2 smallThreshold hm.2.2 (by decide +kernel)

private theorem small_four (e : Fin 4 → Rat)
    (hpos : ∀ j, (23 / 100 : Rat) < e j) (ht : Mask.total e ≤ 2) :
    degree smallThreshold e ≤ 6 := by
  by_cases h : ∃ m, eligible smallThreshold e m ∧ m.card = 2
  · obtain ⟨pair, hpair, htwo⟩ := h
    obtain ⟨i, hi⟩ := maxCoord e
    have hu := Mask.lin_upper pair e (e i) hi
    rw [htwo] at hu
    have hw := hpair.2.2
    have hl : (13775 / 20000 : Rat) ≤ e i := by
      change (smallThreshold : Rat) ≤ pair.weight e at hw
      unfold smallThreshold at hw
      grind
    have bound_i : ∀ j : Fin 4, (Mask.all 4).countP (markedSizes 2 j) ≤ 6 := by
      decide +kernel
    apply Nat.le_trans (count_marked smallThreshold e 2 i ?_) (bound_i i)
    intro m hm
    have hc := Mask.card_add_compl m
    have ho := small_omit e hpos ht m hm
    have hmax := hm.2.1
    have hlow : 1 ≤ m.compl.card := by omega
    have hgap : 2 - smallThreshold < (1 : Rat) * (23 / 100) + (e i - 23 / 100) := by
      unfold smallThreshold
      grind
    exact ⟨mark_large e hpos ht m hm i 1 hlow hgap, by omega⟩
  · have hc : (Mask.all 4).countP (fun m => decide (m.card = 3)) ≤ 6 := by decide +kernel
    apply Nat.le_trans ?_ hc
    apply List.countP_mono_left
    intro m _ hh
    have hm := of_decide_eq_true hh
    have hsum := Mask.card_add_compl m
    have ho := small_omit e hpos ht m hm
    have hmax := hm.2.1
    have hnp : m.card ≠ 2 := fun he => h ⟨m,hm,he⟩
    exact decide_eq_true (by omega)

private theorem small_five (e : Fin 5 → Rat)
    (hpos : ∀ j, (23 / 100 : Rat) < e j) (ht : Mask.total e ≤ 2)
    (m : Mask 5) (hm : eligible smallThreshold e m) :
    degree smallThreshold e ≤ 6 := by
  obtain ⟨i,hi⟩ := maxCoord e
  have hmSum := Mask.card_add_compl m
  have hmOmit := small_omit e hpos ht m hm
  have hmMax := hm.2.1
  have hmThree : m.card = 3 := by omega
  have hu := Mask.lin_upper m e (e i) hi
  rw [hmThree] at hu
  have hw := hm.2.2
  have hl : (13775 / 30000 : Rat) ≤ e i := by
    unfold smallThreshold at hw
    grind
  have bound_i : ∀ j : Fin 5, (Mask.all 5).countP (markedSizes 3 j) ≤ 6 := by
    decide +kernel
  apply Nat.le_trans (count_marked smallThreshold e 3 i ?_) (bound_i i)
  intro t ht'
  have hc := Mask.card_add_compl t
  have ho := small_omit e hpos ht t ht'
  have hmax := ht'.2.1
  have hlow : 2 ≤ t.compl.card := by omega
  have hgap : 2 - smallThreshold < (2 : Rat) * (23 / 100) + (e i - 23 / 100) := by
    unfold smallThreshold
    grind
  exact ⟨mark_large e hpos ht t ht' i 2 hlow hgap, by omega⟩

theorem small_region_degree_le_six (e : Fin k → Rat)
    (hpos : ∀ i, (23 / 100 : Rat) < e i) (ht : Mask.total e ≤ 2)
    (hne : ∃ m, eligible (13775 / 10000) e m) :
    k ≤ 5 ∧ degree (13775 / 10000) e ≤ 6 := by
  obtain ⟨m,hm⟩ := hne
  have hc := small_omit e hpos ht m hm
  have hsum := Mask.card_add_compl m
  have hmin := hm.1
  have hmax := hm.2.1
  have hk : k ≤ 5 := by omega
  refine ⟨hk, ?_⟩
  have casesK : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases casesK with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact small_four e hpos ht
    | exact small_five e hpos ht m hm
    | exact Nat.le_trans
        (cap_by_pairBudget e hpos ht 2 smallThreshold (by decide +kernel) (by decide +kernel))
        (by decide +kernel)

def smallSharpExponents (i : Fin 5) : Rat :=
  if i.val = 0 then 88 / 100 else 28 / 100

def unionSharpExponents (i : Fin 6) : Rat :=
  if i.val = 0 then 80 / 100 else 24 / 100

theorem small_degree_sharp :
    (∀ i, (23 / 100 : Rat) < smallSharpExponents i) ∧
    Mask.total smallSharpExponents ≤ 2 ∧ degree (13775 / 10000) smallSharpExponents = 6 := by
  decide +kernel

theorem union_degree_sharp :
    (∀ i, (23 / 100 : Rat) < unionSharpExponents i) ∧
    Mask.total unionSharpExponents ≤ 2 ∧ degree (127 / 100) unionSharpExponents = 10 := by
  decide +kernel


end FareyGoldbach.QuadraticCommonRootP3.Degree

namespace FareyGoldbach.QuadraticCommonRootP3

private theorem rat_le_max_left (x y : Rat) : x ≤ max x y := by
  rw [Rat.max_def]
  split
  · assumption
  · exact Rat.le_refl

private theorem rat_le_max_right (x y : Rat) : y ≤ max x y := by
  rw [Rat.max_def]
  split
  · exact Rat.le_refl
  · next h => exact Rat.le_of_lt (Rat.not_le.mp h)

private theorem rat_max_mono {a b c d : Rat} (hac : a ≤ c) (hbd : b ≤ d) :
    max a b ≤ max c d := by
  rw [Rat.max_def (n := a) (m := b)]
  split
  · exact Rat.le_trans hbd (rat_le_max_right c d)
  · exact Rat.le_trans hac (rat_le_max_left c d)

private theorem rat_div_le_iff {x y d : Rat} (hd : 0 < d) :
    x / d ≤ y ↔ x ≤ y * d := by
  constructor
  · intro h
    have hh := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hd)
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt hd)] at hh
  · intro h
    apply Rat.le_of_mul_le_mul_right _ hd
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt hd)]

private theorem rat_div_mono {a b d : Rat} (h : a ≤ b) (hd : 0 < d) :
    a / d ≤ b / d := by
  apply (rat_div_le_iff hd).2
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt hd)]

private theorem rat_sub_anti (x : Rat) {a b : Rat} (h : a ≤ b) :
    x - b ≤ x - a := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_le_add_left]
  exact Rat.neg_le_neg h

private theorem rat_sub_mono {a b : Rat} (h : a ≤ b) (x : Rat) :
    a - x ≤ b - x := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_le_add_right]
  exact h

private theorem rat_sub_mul (x y z : Rat) : (x - y) * z = x * z - y * z := by
  simp only [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]

private theorem minimax_coefficient (a g : Rat) :
    a * 10 + (g - a) * 6 = 6 * g + 4 * a := by
  have hs : a * 10 = a * 4 + a * 6 := by
    rw [← Rat.mul_add, show (4 : Rat) + 6 = 10 by decide +kernel]
  rw [hs, rat_sub_mul, Rat.sub_eq_add_neg]
  calc
    _ = a * 4 + (g * 6 + (a * 6 + -(a * 6))) := by
      simp only [Rat.add_assoc, Rat.add_left_comm]
    _ = _ := by simp only [Rat.add_neg_cancel, Rat.zero_add, Rat.add_comm, Rat.mul_comm]

theorem pairing_minimax (a0 g0 delta U : Rat)
    (ha : 0 < a0) (hag : a0 < g0) (_hdelta : 0 < delta) (_hU : 0 ≤ U) :
    a0 * delta / (6 * g0 + 4 * a0) ≤
      max (a0 * U / 6) ((a0 * U + max 0 (delta - g0 * U)) / 10) := by
  let M := max (a0 * U / 6) ((a0 * U + max 0 (delta - g0 * U)) / 10)
  change a0 * delta / (6 * g0 + 4 * a0) ≤ M
  have hfirst : a0 * U ≤ M * 6 :=
    (rat_div_le_iff (by decide : (0 : Rat) < 6)).1 (rat_le_max_left _ _)
  have hsecond : a0 * U + max 0 (delta - g0 * U) ≤ M * 10 :=
    (rat_div_le_iff (by decide : (0 : Rat) < 10)).1 (rat_le_max_right _ _)
  have hcost : a0 * U + (delta - g0 * U) ≤ M * 10 :=
    Rat.le_trans (Rat.add_le_add_left.2 (rat_le_max_right _ _)) hsecond
  have hrewrite : a0 * U + (delta - g0 * U) = delta - (g0 - a0) * U := by
    rw [rat_sub_mul]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
      Rat.add_left_comm, Rat.add_comm]
  rw [hrewrite] at hcost
  have hdelta : delta ≤ M * 10 + (g0 - a0) * U :=
    Rat.sub_right_le_iff_le_add.1 hcost
  have hgSub : 0 ≤ g0 - a0 := (Rat.le_iff_sub_nonneg _ _).1 (Rat.le_of_lt hag)
  have hbound : a0 * ((g0 - a0) * U) ≤ (g0 - a0) * (M * 6) := by
    have h := Rat.mul_le_mul_of_nonneg_left hfirst hgSub
    rwa [← Rat.mul_assoc, Rat.mul_comm (g0 - a0) a0, Rat.mul_assoc] at h
  have hden : 0 < 6 * g0 + 4 * a0 := by
    have hg : 0 < g0 := Rat.not_le.mp fun h =>
      (Rat.not_le.mpr ha) (Rat.le_trans (Rat.le_of_lt hag) h)
    have h6 : 0 < 6 * g0 := Rat.mul_pos (by decide) hg
    have h4 : 0 < 4 * a0 := Rat.mul_pos (by decide) ha
    have h := (Rat.add_lt_add_left (c := 6 * g0)).2 h4
    rw [Rat.add_zero] at h
    exact Rat.not_le.mp fun hn => (Rat.not_le.mpr h6)
      (Rat.le_trans (Rat.le_of_lt h) hn)
  apply (rat_div_le_iff hden).2
  calc
    a0 * delta ≤ a0 * (M * 10 + (g0 - a0) * U) :=
      Rat.mul_le_mul_of_nonneg_left hdelta (Rat.le_of_lt ha)
    _ = a0 * (M * 10) + a0 * ((g0 - a0) * U) := Rat.mul_add _ _ _
    _ ≤ a0 * (M * 10) + (g0 - a0) * (M * 6) := Rat.add_le_add_left.2 hbound
    _ = M * (a0 * 10) + M * ((g0 - a0) * 6) := by
      congr 1
      · rw [← Rat.mul_assoc, Rat.mul_comm a0 M, Rat.mul_assoc]
      · rw [← Rat.mul_assoc, Rat.mul_comm (g0 - a0) M, Rat.mul_assoc]
    _ = M * (6 * g0 + 4 * a0) := by
      rw [← Rat.mul_add, minimax_coefficient]

def L2 (e f : Rat) : Rat := max (1 - e - f) (max ((2 - e - f) / 4) (2 - 4 * e - f))

theorem L2_antitone_left {a b : Rat} (hab : a ≤ b) (c : Rat) : L2 b c ≤ L2 a c := by
  apply rat_max_mono
  · exact rat_sub_mono (rat_sub_anti 1 hab) c
  · apply rat_max_mono
    · exact rat_div_mono (rat_sub_mono (rat_sub_anti 2 hab) c) (by decide)
    · exact rat_sub_mono
        (rat_sub_anti 2 (Rat.mul_le_mul_of_nonneg_left hab (by decide : (0 : Rat) ≤ 4))) c

theorem L2_antitone_right {b c : Rat} (hbc : b ≤ c) (a : Rat) : L2 a c ≤ L2 a b := by
  apply rat_max_mono
  · exact rat_sub_anti (1 - a) hbc
  · apply rat_max_mono
    · exact rat_div_mono (rat_sub_anti (2 - a) hbc) (by decide)
    · exact rat_sub_anti (2 - 4 * a) hbc

theorem L2_ordered {a b c : Rat} (hab : a ≤ b) (hbc : b ≤ c) :
    L2 a c ≤ L2 a b ∧ L2 b c ≤ L2 a c :=
  ⟨L2_antitone_right hbc a, L2_antitone_left hab c⟩

theorem split_weight_sum (r : Nat) (hlo : 1 ≤ r) (hhi : r ≤ 4) :
    (List.replicate r ((1 : Rat) / r)).sum = 1 := by
  have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases h with h | h | h | h <;> subst r <;> decide +kernel

theorem split_weight_scaled (r : Nat) (hlo : 1 ≤ r) (hhi : r ≤ 4) :
    let scaled := (12 : Rat) / r
    scaled = 12 ∨ scaled = 6 ∨ scaled = 4 ∨ scaled = 3 := by
  have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases h with h | h | h | h <;> subst r <;> decide +kernel


end FareyGoldbach.QuadraticCommonRootP3

namespace FareyGoldbach.QuadraticCommonRootP3.Algebra

private theorem ratLeOfNotLt {a b : Rat} (h : ¬ b < a) : a ≤ b := by
  rcases Rat.le_total (a := a) (b := b) with hab | hba
  · exact hab
  · rcases Rat.le_iff_lt_or_eq.mp hba with hlt | heq
    · exact False.elim (h hlt)
    · rw [heq]
      exact Rat.le_refl

theorem richert_support {omegaCount : Nat} {penalty logRatio eta : Rat}
    (hCount : 4 ≤ omegaCount)
    (hPenalty : (omegaCount : Rat) - logRatio ≤ penalty)
    (hMargin : eta ≤ 4 - logRatio) (hEta : 0 < eta) :
    1 - penalty / eta ≤ 0 := by
  have hCast : (4 : Rat) ≤ (omegaCount : Rat) := by
    apply (Rat.le_iff _ _).2
    change (4 : Int) * 1 ≤ (Int.ofNat omegaCount) * 1
    rw [Int.mul_one, Int.mul_one]
    exact Int.ofNat_le.mpr hCount
  have hMinus : (4 : Rat) - logRatio ≤ (omegaCount : Rat) - logRatio := by
    simpa only [Rat.sub_eq_add_neg] using
      (Rat.add_le_add_right (c := -logRatio)).2 hCast
  have hEP : eta ≤ penalty :=
    Rat.le_trans hMargin (Rat.le_trans hMinus hPenalty)
  have hDiv : (1 : Rat) ≤ penalty / eta := by
    apply ratLeOfNotLt
    intro h
    have h' := (Rat.div_lt_iff hEta).1 h
    rw [Rat.mul_comm (1 : Rat) eta, Rat.mul_one] at h'
    exact (Rat.lt_iff_le_and_not_ge.mp h').2 hEP
  apply (Rat.sub_right_le_iff_le_add).2
  simpa only [Rat.add_comm (0 : Rat), Rat.add_zero] using hDiv

theorem richert_concavity_kernel {I eta dEta ddEta : Rat}
    (hI : 0 < I) (hEta : 0 < eta) (hDEta : 0 < dEta)
    (hDDEta : ddEta < 0) :
    I * (ddEta / eta ^ 2 - 2 * dEta ^ 2 / eta ^ 3) < 0 := by
  have hSquare : 0 < eta ^ 2 := Rat.pow_pos hEta
  have hCube : 0 < eta ^ 3 := Rat.pow_pos hEta
  have hFirst : ddEta / eta ^ 2 < 0 := by
    apply (Rat.div_lt_iff hSquare).2
    rw [Rat.mul_comm (0 : Rat), Rat.mul_zero]
    exact hDDEta
  have hSecond : 0 < 2 * dEta ^ 2 / eta ^ 3 := by
    apply (Rat.lt_div_iff hCube).2
    rw [Rat.mul_comm (0 : Rat), Rat.mul_zero]
    exact Rat.mul_pos (by decide) (Rat.pow_pos hDEta)
  have hInner : ddEta / eta ^ 2 - 2 * dEta ^ 2 / eta ^ 3 < 0 := by
    apply (Rat.sub_lt_iff).2
    rw [Rat.add_comm (0 : Rat), Rat.add_zero]
    apply Rat.lt_iff_le_and_not_ge.2
    exact ⟨Rat.le_trans (Rat.le_of_lt hFirst) (Rat.le_of_lt hSecond),
      fun h => (Rat.lt_iff_le_and_not_ge.1 hFirst).2
        (Rat.le_trans (Rat.le_of_lt hSecond) h)⟩
  have h := Rat.mul_lt_mul_of_pos_left hInner hI
  simpa only [Rat.mul_zero] using h

theorem p3_signed_moment (omegaCount : Nat)
    (hMin : 1 ≤ omegaCount) (hMax : omegaCount ≤ 3) :
    (2 - (omegaCount : Int)) =
      (if omegaCount = 1 then (1 : Int) else 0) -
      (if omegaCount = 3 then 1 else 0) ∧
    Int.natAbs (2 - (omegaCount : Int)) =
      (if omegaCount % 2 = 1 then (1 : Nat) else 0) := by
  have hCases : omegaCount = 1 ∨ omegaCount = 2 ∨ omegaCount = 3 := by omega
  rcases hCases with h | h | h <;> subst omegaCount <;> decide

theorem negative_pell_unit_lower (a b k : Int)
    (hA : 0 < a) (hB : 0 < b) (hK : 2 ≤ k)
    (hUnit : a ^ 2 - k * b ^ 2 = 1) : 2 ≤ a := by
  by_cases h : 2 ≤ a
  · exact h
  · have hOne : a = 1 := by omega
    have hKB : 0 < k * b ^ 2 := by
      rw [show b ^ 2 = b * b from by simp [Int.pow_succ]]
      exact Int.mul_pos (by omega) (Int.mul_pos hB hB)
    subst a
    simp at hUnit
    omega


end FareyGoldbach.QuadraticCommonRootP3.Algebra

namespace FareyGoldbach.QuadraticCommonRootP3

/-- This comparison connects the certificate endpoints to finite extensions of
the rational series. The real logarithm is supplied by the analytic argument. -/
theorem certified_log_finite_extension (x : Rat) (n : Nat) (hx : 0 < x) :
    let r := (x - 1) / (x + 1)
    let value := Ledger.atanhPartial x + 2 * r ^ 65 * Series.tailWeight (r ^ 2) n 65
    Ledger.logLower x ≤ value ∧ value ≤ Ledger.logUpper x := by
  exact Series.finite_atanh_enclosure (Ledger.atanhPartial x)
    ((x - 1) / (x + 1)) n (Series.atanh_argument_contraction x hx)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The exact certified coefficients give the numerical matching bound for
every nonnegative small-modulus source mass. -/
theorem certified_pairing_bound (U : Rat) (hU : 0 ≤ U) :
    let a := Ledger.GLow / Ledger.Y
    let g := Ledger.gHigh
    let delta := Ledger.surplus Ledger.gridInput
    (175 / 10^8 : Rat) <
      max (a * U / 6) ((a * U + max 0 (delta - g * U)) / 10) := by
  let a := Ledger.GLow / Ledger.Y
  let g := Ledger.gHigh
  let delta := Ledger.surplus Ledger.gridInput
  have hLe := pairing_minimax a g delta U
    Ledger.richert_endpoint_certificate.2.2.2.1
    Ledger.richert_endpoint_certificate.2.2.2.2
    Ledger.source_and_deletion_certificate.2.2 hU
  have hScale : a * delta / (6 * g + 4 * a) =
      Ledger.matchingLower Ledger.gridInput := by decide +kernel
  rw [hScale] at hLe
  have hLt := (Ledger.matching_constant_of_grid_counts Ledger.gridInput
    rfl rfl rfl).2.2
  exact Rat.not_le.mp (fun hBack => (Rat.not_le.mpr hLt) (Rat.le_trans hLe hBack))


end FareyGoldbach.QuadraticCommonRootP3
