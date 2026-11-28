import Lean

/-!
This certificate checks the rational exponent comparisons and the integer identities
used in the proof. The estimates for exponential sums are analytic inputs.
-/

namespace MobiusKloosterman

set_option linter.unusedVariables false

-- All sizes in these rows are exponents to base N, and the sum is divided by AB.
def typeIZero (a j : Rat) : Rat := j - a
def typeIWeil (a b j r : Rat) : Rat := j + r + a/2 - b
def factorDiagonal (j t : Rat) : Rat := (j - t)/2
def factorZero (b j t : Rat) : Rat := j - t/2 - b/2
def factorWeil (a b j t : Rat) : Rat := j + t/4 + b/4 - a/2

def fourth (a b j t : Rat) : Rat :=
  (3*j + a - b - t + max 0 (b-t+j-a) + max 0 (2*t-a))/4

def shortCutoff (x c : Rat) : Rat := (x-c)/3
def fourthCutoff (x c : Rat) : Rat := (x-c)/2
def target (x c : Rat) : Rat := (7*c-x)/8

theorem balanced_cutoffs (x c : Rat) (hc : 0 ≤ c) (hcx : 7*c ≤ x) :
    0 ≤ shortCutoff x c ∧ c ≤ shortCutoff x c ∧ shortCutoff x c ≤ x/3 ∧
    shortCutoff x c ≤ fourthCutoff x c ∧ fourthCutoff x c ≤ x/2 := by
  unfold shortCutoff fourthCutoff
  grind

theorem balanced_typeI (x c j : Rat) (hc : 0 ≤ c) (hcx : 7*c ≤ x) (hj : j ≤ c) :
    typeIZero x j ≤ target x c ∧ typeIWeil x x j (shortCutoff x c) ≤ target x c := by
  unfold typeIZero typeIWeil shortCutoff target
  grind

theorem balanced_factor (x c j t : Rat) (hc : 0 ≤ c) (hcx : 7*c ≤ x) (hj : j ≤ c)
    (htl : shortCutoff x c ≤ t) (htr : t ≤ fourthCutoff x c) :
    factorDiagonal j t ≤ target x c ∧ factorZero x j t ≤ target x c ∧
    factorWeil x x j t ≤ target x c := by
  unfold shortCutoff at htl
  unfold fourthCutoff at htr
  unfold factorDiagonal factorZero factorWeil target
  grind

theorem fourth_balanced_eq (x j t : Rat) (hjt : j ≤ t) (ht : t ≤ x/2) :
    fourth x x j t = (3*j-t)/4 := by
  have h1 : x-t+j-x ≤ 0 := by grind
  have h2 : 2*t-x ≤ 0 := by grind
  simp only [fourth, Std.max_eq_ite, ite_eq_left h1, ite_eq_left h2]
  grind

theorem balanced_fourth (x c j t : Rat) (hc : 0 ≤ c) (hcx : 7*c ≤ x) (hj : j ≤ c)
    (htl : fourthCutoff x c ≤ t) (htr : t ≤ x/2) :
    fourth x x j t ≤ target x c := by
  unfold fourthCutoff at htl
  have hjt : j ≤ t := by grind
  rw [fourth_balanced_eq x j t hjt htr]
  unfold target
  grind

theorem theta_identity (theta : Rat) :
    target (1-theta) (1-2*theta) = (6-13*theta)/8 := by
  unfold target
  grind

theorem theta_negative_iff (theta : Rat) :
    target (1-theta) (1-2*theta) < 0 ↔ 6/13 < theta := by
  rw [theta_identity]
  grind

theorem barrier_rows (x : Rat) (hx : 0 < x) :
    factorDiagonal (x/7) (3*x/7) = -x/7 ∧
    factorZero x (x/7) (3*x/7) = -4*x/7 ∧
    factorWeil x x (x/7) (3*x/7) = 0 ∧
    fourth x x (x/7) (3*x/7) = 0 := by
  rw [fourth_balanced_eq x (x/7) (3*x/7) (by grind) (by grind)]
  unfold factorDiagonal factorZero factorWeil
  grind

theorem barrier_admissible (x c r : Rat) (hx : 0 < x) (hc : x/7 ≤ c) (hr : r ≤ x/3) :
    0 < x/7 ∧ x/7 ≤ c ∧ r < 3*x/7 ∧ 3*x/7 < x/2 := by
  grind

/-- The two methods attain the stated exponent at the meeting point. -/
theorem balanced_meeting (x c : Rat) (hc : 0 ≤ c) (hcx : 7*c ≤ x) :
    factorWeil x x c (fourthCutoff x c) = target x c ∧
    fourth x x c (fourthCutoff x c) = target x c := by
  unfold fourthCutoff
  rw [fourth_balanced_eq x c ((x-c)/2) (by grind) (by grind)]
  unfold factorWeil target
  grind

theorem barrier_swapped (x : Rat) (hx : 0 < x) :
    factorWeil x x (x/7) (4*x/7) = x/28 ∧
    fourth x x (x/7) (4*x/7) = 0 := by
  have h1 : x-4*x/7+x/7-x ≤ 0 := by grind
  have h2 : ¬ (2*(4*x/7)-x ≤ 0) := by grind
  simp only [factorWeil, fourth, Std.max_eq_ite, ite_eq_left h1, ite_eq_right h2]
  grind

theorem fourth_negative_iff (a b j t : Rat) :
    fourth a b j t < 0 ↔ 4*j < a ∧ 2*j < t ∧ 3*j+a-b < t ∧ t < b-3*j := by
  unfold fourth
  rw [Std.max_eq_ite, Std.max_eq_ite]
  split <;> split <;> grind

theorem factor_negative_iff (a b j t : Rat) (ht : t ≤ b) :
    (factorDiagonal j t < 0 ∧ factorZero b j t < 0 ∧ factorWeil a b j t < 0) ↔
    j < t ∧ t < 2*a-b-4*j := by
  unfold factorDiagonal factorZero factorWeil
  grind

/-- The gcd loss at zero Poisson frequency, with s = |Δ′| for signed Δ′. -/
theorem gcd_split (g n s : Nat) (hg : 0 < g) :
    g.gcd (n*s) = g.gcd n * (g / g.gcd n).gcd s := by
  have hcop : (g / g.gcd n).gcd (n / g.gcd n) = 1 :=
    Nat.gcd_div_gcd_div_gcd_of_pos_left hg
  calc
    g.gcd (n*s) = ((g.gcd n)*(g / g.gcd n)).gcd (((g.gcd n)*(n / g.gcd n))*s) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left g n),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right g n)]
    _ = g.gcd n * (g / g.gcd n).gcd ((n / g.gcd n)*s) := by
      rw [Nat.mul_assoc, Nat.gcd_mul_left]
    _ = g.gcd n * (g / g.gcd n).gcd s := by
      rw [Nat.gcd_mul_right_right_of_gcd_eq_one hcop]

/-- The common modulus remains m times the lcm when m shares its prime factors. -/
theorem lcm_factor (d1 d2 m : Nat) :
    (d1*m).lcm (d2*m) = d1.lcm d2 * m :=
  Nat.lcm_mul_right d1 m d2

/-- Coprimality with both factors is equivalent to coprimality with the common modulus. -/
theorem gcd_factor_modulus (a d1 d2 m : Nat) :
    (a.gcd (d1*m) = 1 ∧ a.gcd (d2*m) = 1) ↔ a.gcd (d1.lcm d2*m) = 1 := by
  rw [← lcm_factor]
  constructor
  · rintro ⟨h1, h2⟩
    have hprod : a.gcd ((d1*m)*(d2*m)) = 1 := by
      rw [Nat.gcd_mul_right_right_of_gcd_eq_one h1, h2]
    apply Nat.gcd_eq_one_iff.mpr
    intro c hca hclcm
    exact Nat.gcd_eq_one_iff.mp hprod c hca (Nat.dvd_trans hclcm (Nat.lcm_dvd_mul _ _))
  · intro h
    exact ⟨Nat.gcd_eq_one_iff.mpr fun c hca hc =>
      Nat.gcd_eq_one_iff.mp h c hca (Nat.dvd_trans hc (Nat.dvd_lcm_left _ _)),
      Nat.gcd_eq_one_iff.mpr fun c hca hc =>
      Nat.gcd_eq_one_iff.mp h c hca (Nat.dvd_trans hc (Nat.dvd_lcm_right _ _))⟩

/-- A common inverse representative may replace both inverses in the phase. -/
theorem phase_reduction (g u v m n h1 h2 z z1 z2 : Int)
    (hz1 : g*u*m ∣ z1-z) (hz2 : g*v*m ∣ z2-z) :
    g*u*v*m ∣ n*(h1*v*z1-h2*u*z2) - n*(h1*v-h2*u)*z := by
  obtain ⟨k1, hk1⟩ := hz1
  obtain ⟨k2, hk2⟩ := hz2
  refine ⟨n*(h1*k1-h2*k2), ?_⟩
  calc
    _ = n*(h1*v*(z1-z)-h2*u*(z2-z)) := by grind
    _ = _ := by rw [hk1, hk2]; grind

/-- The open half-plane cells for the method with the short factor inside. -/
def unbalancedRegion (alpha beta : Rat) : Prop :=
  (2 < 3*alpha+2*beta ∧ 3 < 5*alpha+2*beta ∧ 7 < 4*alpha+11*beta) ∨
  (3 < 3*alpha+4*beta ∧ 5 < 6*alpha+5*beta ∧ 5 < 8*alpha+3*beta ∧
    3 < 5*alpha+2*beta ∧ 6 < 6*alpha+7*beta) ∨
  (3 < 3*alpha+4*beta ∧ 5 < 6*alpha+5*beta ∧ 8 < 12*alpha+5*beta ∧
    7 < 11*alpha+4*beta)

def unbalancedBoundary (alpha : Rat) : Rat :=
  if alpha ≤ 19/47 then (3-5*alpha)/2
  else if alpha ≤ 17/38 then (7-4*alpha)/11
  else if alpha ≤ 13/27 then (6-6*alpha)/7
  else (8-12*alpha)/5

set_option maxHeartbeats 1000000 in
theorem unbalanced_boundary_iff (alpha beta : Rat)
    (ha0 : 0 ≤ alpha) (ha : alpha ≤ 1/2) (hb0 : 0 ≤ beta) (hb : beta ≤ 1/2) :
    unbalancedRegion alpha beta ↔ 2/5 < alpha ∧ unbalancedBoundary alpha < beta := by
  unfold unbalancedRegion unbalancedBoundary
  split
  · grind
  · split
    · grind
    · split <;> grind

/-- Conditions for covering the remaining short-factor scales by the two Type II bounds. -/
def unbalancedCoverage (a b : Rat) : Prop :=
  let c := a+b-1
  let L := max (2*c) (3*c+a-b)
  let U := b-3*c
  let W := 2*a-b-4*c
  let R := min (b/3) (b-a/2-c)
  (c < R ∧ b/2 < W) ∨
    (4*c < a ∧ L < b/2 ∧ b/2 < U ∧ ((c < R ∧ L < W) ∨ L < R))

set_option maxHeartbeats 1000000 in
theorem unbalanced_coverage_iff (alpha beta : Rat)
    (ha0 : 0 ≤ alpha) (ha : alpha ≤ 1/2) (hb0 : 0 ≤ beta) (hb : beta ≤ 1/2) :
    unbalancedCoverage (1-alpha) (1-beta) ↔ unbalancedRegion alpha beta := by
  unfold unbalancedCoverage unbalancedRegion
  dsimp only
  have hL : max (2*(1-alpha+(1-beta)-1)) (3*(1-alpha+(1-beta)-1)+(1-alpha)-(1-beta)) =
      3*(1-alpha+(1-beta)-1)+(1-alpha)-(1-beta) := by
    rw [Std.max_eq_ite]
    split <;> grind
  simp only [hL, Std.lt_min_iff]
  grind (splits := 30)

/-- Inverse reciprocity with independent integer representatives. -/
theorem inverse_reciprocity (a b x y : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a.gcd b = 1) (hx : b ∣ a*x-1) (hy : a ∣ b*y-1) :
    a*b ∣ a*x+b*y-1 := by
  have hleft : a ∣ a*x+b*y-1 := by
    have h := Int.dvd_add (Int.dvd_mul_right a x) hy
    exact (by grind : a*x + (b*y-1) = a*x+b*y-1) ▸ h
  have hright : b ∣ a*x+b*y-1 := by
    have h := Int.dvd_add hx (Int.dvd_mul_right b y)
    exact (by grind : (a*x-1) + b*y = a*x+b*y-1) ▸ h
  have hprod : (a.lcm b : Int) = a*b := by
    have hl := Int.gcd_mul_lcm a b
    rw [hab, Nat.one_mul] at hl
    rw [hl]
    simp [Int.natAbs_of_nonneg ha, Int.natAbs_of_nonneg hb]
  rw [← hprod]
  exact Int.coe_lcm_dvd hleft hright

/-- The double truncation identity in the convolution ring. -/
theorem double_truncation (R : Type) [Lean.Grind.CommRing R] (mu u1 u2 oneFn : R)
    (hinv : mu*oneFn = 1) :
    mu = u1+u2-u1*u2*oneFn+(mu-u1)*(mu-u2)*oneFn := by
  calc
    mu = mu*(mu*oneFn) := by grind
    _ = u1+u2-u1*u2*oneFn+(mu-u1)*(mu-u2)*oneFn := by grind

end MobiusKloosterman
