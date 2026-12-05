import Mathlib

/-!
# Finite estimates for odd-order Chowla correlations

The arithmetic estimates below state the normalizations explicitly. In particular, finite
counting uses the cutoff in the summation variable, while a logarithmic window is an
interval of the real scale variable.
-/

namespace FareyGoldbach.QuantitativeOddChowlaScales

open scoped BigOperators symmDiff
open Finset MeasureTheory Filter

section MobiusDilation

/-- Multiplication by a prime reverses the Möbius sign off its divisibility class. -/
theorem moebius_prime_mul {p n : ℕ} (hp : p.Prime) (hn : ¬p ∣ n) :
    ArithmeticFunction.moebius (p * n) = -ArithmeticFunction.moebius n := by
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (hp.coprime_iff_not_dvd.mpr hn), ArithmeticFunction.moebius_apply_prime hp, neg_one_mul]

/-- The Liouville sign reversal is exact, including at arguments divisible by the prime. -/
theorem liouville_prime_mul {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ArithmeticFunction.liouville (p * n) = -ArithmeticFunction.liouville n := by
  rw [ArithmeticFunction.liouville_apply_mul, ArithmeticFunction.liouville_apply hp.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp, pow_one, neg_one_mul]

/-- The elementary product sign needed for odd orders. -/
theorem odd_product_neg {ι : Type*} (s : Finset ι) (hs : Odd s.card) (g : ι → ℤ) :
    (∏ i ∈ s, -g i) = -(∏ i ∈ s, g i) := by
  rw [Finset.prod_neg, hs.neg_one_pow, neg_one_mul]

/-- Dilation of an arbitrary finite odd tuple of Liouville arguments. -/
theorem liouville_odd_dilation {ι : Type*} (s : Finset ι) (hs : Odd s.card)
    {p : ℕ} (hp : p.Prime) (g : ι → ℕ) :
    (∏ i ∈ s, ArithmeticFunction.liouville (p * g i)) =
      -(∏ i ∈ s, ArithmeticFunction.liouville (g i)) := by
  simpa only [liouville_prime_mul hp] using
    odd_product_neg s hs (fun i => ArithmeticFunction.liouville (g i))

/-- Möbius dilation when every shifted argument avoids the prime. -/
theorem moebius_odd_dilation {ι : Type*} (s : Finset ι) (hs : Odd s.card)
    {p : ℕ} (hp : p.Prime) (g : ι → ℕ) (hg : ∀ i ∈ s, ¬p ∣ g i) :
    (∏ i ∈ s, ArithmeticFunction.moebius (p * g i)) =
      -(∏ i ∈ s, ArithmeticFunction.moebius (g i)) := by
  rw [← odd_product_neg s hs]
  exact Finset.prod_congr rfl fun i hi => moebius_prime_mul hp (hg i hi)

/-- The positive-index count of multiples in a translated interval. -/
theorem shifted_multiples_card (p h N : ℕ) :
    ((range N).filter fun l => p ∣ h + l + 1).card = (h + N) / p - h / p := by
  have ind (n : ℕ) :
      (∑ l ∈ range n, if p ∣ l + 1 then (1 : ℕ) else 0) = n / p := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_multiples]
    simp
  have shifted :
      (∑ l ∈ range N, if p ∣ h + l + 1 then (1 : ℕ) else 0) =
        ((range N).filter fun l => p ∣ h + l + 1).card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp
  have split := Finset.sum_range_add (fun l => if p ∣ l + 1 then (1 : ℕ) else 0) h N
  rw [ind (h + N), ind h, shifted] at split
  omega

/-- Each square-factor exception occupies at most one residue class of the prime. -/
theorem shifted_multiples_card_le {p : ℕ} (hp : 0 < p) (h N : ℕ) :
    ((range N).filter fun l => p ∣ h + l + 1).card ≤ N / p + 1 := by
  rw [shifted_multiples_card, Nat.add_div hp]
  have hn := Nat.zero_le (N / p)
  split <;> omega

/-- Union bound, with every coordinate included even when several classes coincide. -/
theorem square_factor_exception_card_le {ι : Type*} (s : Finset ι)
    (h : ι → ℕ) (N : ℕ) {p : ℕ} (hp : 0 < p) :
    (s.biUnion fun i => (range N).filter fun l => p ∣ h i + l + 1).card
      ≤ s.card * (N / p + 1) := by
  calc
    _ ≤ ∑ i ∈ s, ((range N).filter fun l => p ∣ h i + l + 1).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, (N / p + 1) :=
      Finset.sum_le_sum fun i _ => shifted_multiples_card_le hp (h i) N
    _ = _ := by simp

/-- Translation of the scale integral for one prime or any other real dilation. -/
theorem scale_integral_translate (g : ℝ → ℝ) (T R d : ℝ) :
    (∫ t in T..T + R, g (t + d)) = ∫ s in T + d..(T + R) + d, g s :=
  intervalIntegral.integral_comp_add_right g d

/-- The symmetric difference of the windows is contained in two endpoint strips. -/
theorem shifted_window_symmDiff_subset (T R : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    Set.Ioc T (T + R) ∆ Set.Ioc (T + d) (T + R + d) ⊆
      Set.Ioc T (T + d) ∪ Set.Ioc (T + R) (T + R + d) := by
  intro s hs
  rw [Set.mem_symmDiff] at hs
  simp only [Set.mem_Ioc, Set.mem_union] at hs ⊢
  rcases hs with ⟨⟨hT, hR⟩, hout⟩ | ⟨⟨hT, hR⟩, hout⟩
  · left
    refine ⟨hT, ?_⟩
    by_contra! hbig
    exact hout ⟨hbig, by linarith⟩
  · right
    refine ⟨?_, hR⟩
    by_contra! hsmall
    exact hout ⟨by linarith, hsmall⟩

/-- The endpoint measure bound is independent of the starting point and the width. -/
theorem shifted_window_symmDiff_volume (T R : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    volume (Set.Ioc T (T + R) ∆ Set.Ioc (T + d) (T + R + d)) ≤
      ENNReal.ofReal (2 * d) := by
  calc
    _ ≤ volume (Set.Ioc T (T + d) ∪ Set.Ioc (T + R) (T + R + d)) :=
      measure_mono (shifted_window_symmDiff_subset T R hd)
    _ ≤ volume (Set.Ioc T (T + d)) + volume (Set.Ioc (T + R) (T + R + d)) :=
      measure_union_le _ _
    _ = _ := by
      rw [Real.volume_Ioc, Real.volume_Ioc]
      rw [show T + d - T = d by ring, show T + R + d - (T + R) = d by ring,
        ← ENNReal.ofReal_add hd hd, two_mul]

/-- Bounded defects lose at most the two endpoint contributions under translation. -/
theorem shifted_window_integral_error {g : ℝ → ℝ} {T R d K : ℝ}
    (hd : 0 ≤ d) (hbound : ∀ t, |g t| ≤ K)
    (hint : ∀ a b : ℝ, IntervalIntegrable g volume a b) :
    |(∫ t in T..T + R, g (t + d)) - ∫ t in T..T + R, g t| ≤ 2 * K * d := by
  rw [scale_integral_translate]
  have hEq : (∫ t in T + d..T + R + d, g t) - (∫ t in T..T + R, g t) =
      (∫ t in T + R..T + R + d, g t) - (∫ t in T..T + d, g t) := by
    have h₁ := intervalIntegral.integral_add_adjacent_intervals
      (hint T (T + d)) (hint (T + d) (T + R + d))
    have h₂ := intervalIntegral.integral_add_adjacent_intervals
      (hint T (T + R)) (hint (T + R) (T + R + d))
    linarith
  rw [hEq]
  have hStrip (a : ℝ) : |∫ t in a..a+d, g t| ≤ K * d := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := g) (a := a) (b := a+d) (C := K) (fun t _ => by simpa only [Real.norm_eq_abs] using hbound t)
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hd] using h
  calc
    _ ≤ |∫ t in T + R..T + R + d, g t| + |∫ t in T..T + d, g t| := abs_sub _ _
    _ ≤ _ := by linarith [hStrip (T+R), hStrip T]

/-- Opposite signs from one and two dilations convert pointwise defects into a bound. -/
theorem opposite_dilation_pointwise (f a b : ℝ) :
    2 * |f| ≤ |b - a| + |f + a| + |f - b| := by
  have hEq : 2 * f = (b - a + (f + a)) + (f - b) := by ring
  calc
    2 * |f| = |2 * f| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ _ := by
      rw [hEq]
      linarith [abs_add_le (b - a + (f + a)) (f - b), abs_add_le (b - a) (f + a)]

/-- Integrated one- and two-dilation defects, with no choice of window phase. -/
theorem opposite_dilation_integral {F A B : ℝ → ℝ} {T R : ℝ}
    (hR : 0 ≤ R) (hF : IntervalIntegrable F volume T (T+R))
    (hA : IntervalIntegrable A volume T (T+R)) (hB : IntervalIntegrable B volume T (T+R)) :
    2 * (∫ t in T..T+R, |F t|) ≤
      (∫ t in T..T+R, |B t - A t|) +
      (∫ t in T..T+R, |F t + A t|) +
      ∫ t in T..T+R, |F t - B t| := by
  have h₁ := (hB.sub hA).abs
  have h₂ := (hF.add hA).abs
  have h₃ := (hF.sub hB).abs
  have hm := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hR)
    (hF.abs.const_mul 2) ((h₁.add h₂).add h₃)
    (fun t _ => opposite_dilation_pointwise (F t) (A t) (B t))
  rwa [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (h₁.add h₂) h₃,
    intervalIntegral.integral_add h₁ h₂] at hm

end MobiusDilation

end FareyGoldbach.QuantitativeOddChowlaScales

namespace FareyGoldbach.QuantitativeOddChowlaScales

open scoped BigOperators

section LocalGowers

/-- At an integral endpoint, the complete blocks enumerate the prefix exactly. -/
theorem sum_completeBlocks (F : ℕ → ℝ) (q D : ℕ) :
    (∑ s ∈ Finset.range (q * D), F s) =
      ∑ j ∈ Finset.range q, ∑ v ∈ Finset.range D, F (j * D + v) := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

/-- For a cutoff of N samples, exactly the final N % D samples are discarded. -/
theorem sum_sub_completeBlocks (F : ℕ → ℝ) (N D : ℕ) :
    (∑ s ∈ Finset.range N, F s) -
        (∑ j ∈ Finset.range (N / D), ∑ v ∈ Finset.range D, F (j * D + v)) =
      ∑ v ∈ Finset.range (N % D), F ((N / D) * D + v) := by
  rw [← sum_completeBlocks]
  have split : (N / D) * D + N % D = N := by
    simpa [Nat.mul_comm] using Nat.div_add_mod N D
  have h := Finset.sum_range_add F ((N / D) * D) (N % D)
  rw [split] at h
  rw [h, add_sub_cancel_left]

/-- The cost of keeping complete blocks is at most one block of bounded summands. -/
theorem abs_sum_sub_completeBlocks_le (F : ℕ → ℝ) {N D : ℕ} (hD : 0 < D)
    (hF : ∀ s, |F s| ≤ 1) :
    |(∑ s ∈ Finset.range N, F s) -
        (∑ j ∈ Finset.range (N / D), ∑ v ∈ Finset.range D, F (j * D + v))| < D := by
  rw [sum_sub_completeBlocks]
  calc
    _ ≤ ∑ v ∈ Finset.range (N % D), |F ((N / D) * D + v)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ Finset.range (N % D), (1 : ℝ) :=
      Finset.sum_le_sum (fun v _ => hF _)
    _ < D := by simpa using (show ((N % D : ℕ) : ℝ) < D by exact_mod_cast Nat.mod_lt N hD)

/-- Inclusion in the moving cutoff is decided by the last point of a block. -/
theorem wholeBlock_iff_rightEndpoint {a d j D b : ℕ} {X : ℝ} (hD : 0 < D) :
    (∀ v : ℕ, v < D → ((a * (j * D + v) + b : ℕ) : ℝ) ≤ (a : ℝ) * d * X) ↔
      ((a * (j * D + (D - 1)) + b : ℕ) : ℝ) ≤ (a : ℝ) * d * X := by
  constructor
  · intro h
    exact h (D - 1) (by omega)
  · intro h v hv
    refine le_trans ?_ h
    exact_mod_cast Nat.add_le_add_right
      (Nat.mul_le_mul_left a (Nat.add_le_add_left (show v ≤ D - 1 by omega) _)) b

/-- The real lower threshold admits an equivalent inequality on d. -/
theorem wholeBlock_iff_lowerThreshold {a d j D b : ℕ} {X : ℝ} (hD : 0 < D)
    (ha : 0 < a) (hX : 0 < X) :
    (∀ v : ℕ, v < D → ((a * (j * D + v) + b : ℕ) : ℝ) ≤ (a : ℝ) * d * X) ↔
      (((a * (j * D + (D - 1)) + b : ℕ) : ℝ) / ((a : ℝ) * X)) ≤ (d : ℝ) := by
  rw [wholeBlock_iff_rightEndpoint hD, div_le_iff₀ (mul_pos (by exact_mod_cast ha) hX)]
  rw [mul_left_comm (d : ℝ) (a : ℝ), mul_assoc]

/-- Subtracting two prefixes gives a uniform estimate on every subinterval. -/
theorem abs_interval_sum_le_two_prefixes (F : ℕ → ℝ) {l u : ℕ} (hlu : l ≤ u)
    {B : ℝ} (hl : |∑ i ∈ Finset.range l, F i| ≤ B)
    (hu : |∑ i ∈ Finset.range u, F i| ≤ B) :
    |∑ i ∈ Finset.Ico l u, F i| ≤ 2 * B := by
  rw [Finset.sum_Ico_eq_sub F hlu]
  calc
    _ ≤ |∑ i ∈ Finset.range u, F i| + |∑ i ∈ Finset.range l, F i| := abs_sub _ _
    _ ≤ 2 * B := by linarith

/-- Finite Abel summation, in the form used for both weights in the comparison. -/
theorem localGowers_abel_identity (F w : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, w i * F i) =
      w (n - 1) * (∑ i ∈ Finset.range n, F i) +
        ∑ i ∈ Finset.range (n - 1),
          (w i - w (i + 1)) * (∑ j ∈ Finset.range (i + 1), F j) := by
  calc
    _ = w (n - 1) * (∑ i ∈ Finset.range n, F i) -
        ∑ i ∈ Finset.range (n - 1),
          (w (i + 1) - w i) * (∑ j ∈ Finset.range (i + 1), F j) := by
      simpa only [smul_eq_mul] using Finset.sum_range_by_parts w F n
    _ = _ := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      ring

/-- A nonnegative decreasing weight costs only its initial value times a prefix bound. -/
theorem abs_weighted_sum_le_of_prefixes (F w : ℕ → ℝ) {B : ℝ} (n : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hd : Antitone w)
    (hF : ∀ j, j ≤ n → |∑ i ∈ Finset.range j, F i| ≤ B) :
    |∑ i ∈ Finset.range n, w i * F i| ≤ w 0 * B := by
  rw [localGowers_abel_identity]
  calc
    _ ≤ |w (n - 1) * (∑ i ∈ Finset.range n, F i)| +
        |∑ i ∈ Finset.range (n - 1),
          (w i - w (i + 1)) * (∑ j ∈ Finset.range (i + 1), F j)| := abs_add_le _ _
    _ ≤ w (n - 1) * B +
        ∑ i ∈ Finset.range (n - 1), (w i - w (i + 1)) * B := by
      apply add_le_add
      · simpa [abs_of_nonneg (hw _), abs_mul] using
          mul_le_mul_of_nonneg_left (hF n le_rfl) (hw (n - 1))
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
        intro i hi
        have hdiff : 0 ≤ w i - w (i + 1) := sub_nonneg.mpr (hd (by omega))
        have hindex : i + 1 ≤ n := by
          have := Finset.mem_range.mp hi
          omega
        simpa [abs_of_nonneg hdiff, abs_mul] using
          mul_le_mul_of_nonneg_left (hF _ hindex) hdiff
    _ = w 0 * B := by
      rw [← Finset.sum_mul, Finset.sum_range_sub']
      ring

/-- Residue index b denotes the representative b + 1. Every r in the cutoff is
thus written exactly once as as + (b + 1), with s the quotient of r - 1. -/
theorem sum_cutoff_by_stride (F : ℕ → ℝ) (N a : ℕ) (ha : 0 < a) :
    (∑ r ∈ Finset.range N, F (r + 1)) =
      ∑ b ∈ Finset.range a, ∑ s ∈ Finset.range N,
        if a * s + b < N then F (a * s + b + 1) else 0 := by
  classical
  rw [← Finset.sum_product']
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun r _ => (r % a, r / a)) ?_ ?_ ?_ ?_
  · intro r hr
    have hr' := Finset.mem_range.mp hr
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨Nat.mod_lt r ha, (Nat.div_le_self r a).trans_lt hr'⟩, by
      simpa only [Nat.div_add_mod] using hr'⟩
  · intro r hr x hx h
    calc
      r = a * (r / a) + r % a := (Nat.div_add_mod _ _).symm
      _ = a * (x / a) + x % a := by
        rw [show r / a = x / a from congrArg Prod.snd h,
          show r % a = x % a from congrArg Prod.fst h]
      _ = x := Nat.div_add_mod _ _
  · intro p hp
    obtain ⟨b, s⟩ := p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    refine ⟨a * s + b, Finset.mem_range.mpr hp.2, ?_⟩
    ext
    · simp [Nat.mul_comm a s, Nat.add_mod, Nat.mod_eq_of_lt hp.1.1]
    · change (a * s + b) / a = s
      rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hp.1.1, add_zero]
  · intro r hr
    rw [Nat.div_add_mod]

/-- A complete-block mask becomes a fixed lower cutoff on d after swapping sums. -/
theorem sum_completeBlocks_swap
    (ds js : Finset ℕ) (w : ℕ → ℝ) (ℓ : ℕ → ℝ) (u : ℕ → ℕ → ℝ) :
    (∑ d ∈ ds, w d * ∑ j ∈ js, if ℓ j ≤ (d : ℝ) then u j d else 0) =
      ∑ j ∈ js, ∑ d ∈ ds.filter (fun d : ℕ => ℓ j ≤ (d : ℝ)), w d * u j d := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  split_ifs <;> simp

/-- The first Abel step uses the reciprocal weight on a positive interval. -/
theorem abs_reciprocal_weighted_sum_le (F : ℕ → ℝ) {B : ℝ} {D : ℕ}
    (hD : 0 < D) (n : ℕ)
    (hF : ∀ j, j ≤ n → |∑ i ∈ Finset.range j, F i| ≤ B) :
    |∑ i ∈ Finset.range n, (1 / ((D : ℝ) + i)) * F i| ≤ (1 / (D : ℝ)) * B := by
  have hpos : ∀ i : ℕ, 0 < (D : ℝ) + i := by
    intro i
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast hD) (by positivity)
  simpa only [Nat.cast_zero, add_zero] using
    abs_weighted_sum_le_of_prefixes F (fun i => 1 / ((D : ℝ) + i)) n
      (fun i => one_div_nonneg.mpr (hpos i).le)
      (fun i j hij => one_div_le_one_div_of_le (hpos i) (by exact_mod_cast Nat.add_le_add_left hij D))
      hF

/-- The second Abel step uses the reciprocal logarithmic weight. -/
theorem abs_reciprocal_log_weighted_sum_le (F : ℕ → ℝ) {B : ℝ} {D : ℕ}
    (hD : 1 < D) (n : ℕ)
    (hF : ∀ j, j ≤ n → |∑ i ∈ Finset.range j, F i| ≤ B) :
    |∑ i ∈ Finset.range n, (1 / (((D : ℝ) + i) * Real.log ((D : ℝ) + i))) * F i| ≤
      (1 / ((D : ℝ) * Real.log D)) * B := by
  have hlarge : ∀ i : ℕ, 1 < (D : ℝ) + i := by
    intro i
    exact lt_of_lt_of_le (by exact_mod_cast hD) (le_add_of_nonneg_right (by positivity))
  have hpos : ∀ i : ℕ, 0 < ((D : ℝ) + i) * Real.log ((D : ℝ) + i) :=
    fun i => mul_pos (lt_trans zero_lt_one (hlarge i)) (Real.log_pos (hlarge i))
  have hinc : Monotone (fun i : ℕ => ((D : ℝ) + i) * Real.log ((D : ℝ) + i)) := by
    intro i j hij
    have hmono : (D : ℝ) + i ≤ (D : ℝ) + j :=
      add_le_add le_rfl (by exact_mod_cast hij)
    exact mul_le_mul hmono (Real.log_le_log (lt_trans zero_lt_one (hlarge i)) hmono)
      (Real.log_pos (hlarge i)).le (lt_trans zero_lt_one (hlarge j)).le
  simpa only [Nat.cast_zero, add_zero] using
    abs_weighted_sum_le_of_prefixes F
      (fun i => 1 / (((D : ℝ) + i) * Real.log ((D : ℝ) + i))) n
      (fun i => one_div_nonneg.mpr (hpos i).le)
      (fun i j hij => one_div_le_one_div_of_le (hpos i) (hinc hij)) hF

open Finset

/-- Doubling each coordinate in turn gives the signed real box moment. -/
noncomputable def realBoxMoment {A : Type*} [Fintype A] :
    (n : ℕ) → ((Fin n → A) → ℝ) → ℝ
  | 0, T => T Fin.elim0
  | n + 1, T =>
      𝔼 a : A, 𝔼 b : A, realBoxMoment n (fun x => T (Fin.cons a x) * T (Fin.cons b x))

private theorem expect_finCons {A : Type*} [Fintype A] {n : ℕ}
    (f : (Fin (n + 1) → A) → ℝ) :
    (𝔼 x, f x) = 𝔼 a : A, 𝔼 x : Fin n → A, f (Fin.cons a x) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => A)
  calc
    _ = 𝔼 y : A × (Fin n → A), f (e y) :=
      Fintype.expect_equiv e.symm _ _ (fun x => by simp)
    _ = _ := by
      simpa only [Finset.univ_product_univ, e, Fin.consEquiv_apply] using
        Finset.expect_product' (Finset.univ : Finset A) (Finset.univ : Finset (Fin n → A))
          (fun a x => f (Fin.cons a x))

private theorem expect_mul_sq_of_bounded {A : Type*} [Fintype A] [Nonempty A]
    (f g : A → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (𝔼 x, f x * g x) ^ 2 ≤ 𝔼 x, (g x) ^ 2 := by
  have hfg := Finset.expect_mul_sq_le_sq_mul_sq (Finset.univ : Finset A) f g
  have hf₂ : (𝔼 x, (f x) ^ 2) ≤ 1 := by
    refine Finset.expect_le Finset.univ_nonempty (fun x _ => ?_)
    calc
      _ = |f x| ^ 2 := (sq_abs _).symm
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hf x) _
      _ = 1 := one_pow _
  exact hfg.trans (le_of_le_of_eq
    (mul_le_mul_of_nonneg_right hf₂ (Finset.expect_nonneg (fun x _ => sq_nonneg (g x))))
    (one_mul _))

private theorem expect_dyadic_pow_le {A : Type*} [Fintype A] [Nonempty A]
    (f : A → ℝ) (n : ℕ) : (𝔼 x, f x) ^ (2 ^ n) ≤ 𝔼 x, (f x) ^ (2 ^ n) := by
  cases n with
  | zero => simp
  | succ n =>
      have hn : Even (2 ^ (n + 1)) := by
        refine ⟨2 ^ n, ?_⟩
        rw [pow_succ, Nat.mul_two]
      let c := (Fintype.card A : ℝ)⁻¹
      have hpos : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
      have hc : (∑ _x : A, c) = 1 := by
        simp [c, ne_of_gt hpos]
      have hJ := (hn.convexOn_pow (𝕜 := ℝ)).map_sum_le (t := (Finset.univ : Finset A))
        (w := fun _ => c) (p := f) (fun _ _ => inv_nonneg.mpr hpos.le) hc
        (fun _ _ => Set.mem_univ _)
      simpa only [Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul,
        ← Finset.mul_sum, c, smul_eq_mul] using hJ

/-- Each bounded factor misses one coordinate. Repeated Cauchy–Schwarz keeps the
undifferenced function in the signed box moment, with the full exponent 2^n. -/
theorem pow_expect_mul_prod_le_realBoxMoment {A : Type*} [Fintype A] [Nonempty A]
    (n : ℕ) (T : (Fin n → A) → ℝ) (g : Fin n → (Fin n → A) → ℝ)
    (hg : ∀ i x, |g i x| ≤ 1)
    (hind : ∀ i x y, (∀ j, j ≠ i → x j = y j) → g i x = g i y) :
    (𝔼 x, T x * ∏ i, g i x) ^ (2 ^ n) ≤ realBoxMoment n T := by
  induction n with
  | zero =>
      have hn : (𝔼 x : Fin 0 → A, T x) = 𝔼 _x : Fin 0 → A, T Fin.elim0 := by
        apply Finset.expect_congr rfl
        intro x _
        congr 1
        exact Subsingleton.elim _ _
      simp only [Fin.prod_univ_zero, mul_one, pow_zero, pow_one, realBoxMoment, hn,
        Fintype.expect_const, le_refl]
  | succ n ih =>
      let a₀ : A := Classical.choice ‹Nonempty A›
      let T' (a b : A) (x : Fin n → A) := T (Fin.cons a x) * T (Fin.cons b x)
      let g' (a b : A) (i : Fin n) (x : Fin n → A) :=
        g i.succ (Fin.cons a x) * g i.succ (Fin.cons b x)
      let U (a : A) (x : Fin n → A) := T (Fin.cons a x) * ∏ i : Fin n, g i.succ (Fin.cons a x)
      let V (a b : A) : ℝ := 𝔼 x, T' a b x * ∏ i, g' a b i x
      have hg' (a b : A) (i : Fin n) (x : Fin n → A) : |g' a b i x| ≤ 1 := by
        rw [show g' a b i x = g i.succ (Fin.cons a x) * g i.succ (Fin.cons b x) from rfl,
          abs_mul]
        exact (mul_le_mul_of_nonneg_right (hg _ _) (abs_nonneg _)).trans
          (by simpa only [one_mul] using hg i.succ (Fin.cons b x))
      have hind' (a b : A) (i : Fin n) (x y : Fin n → A)
          (h : ∀ j, j ≠ i → x j = y j) : g' a b i x = g' a b i y := by
        have heq (z : A) : g i.succ (Fin.cons z x) = g i.succ (Fin.cons z y) := by
          apply hind
          intro l
          refine Fin.cases (by simp) (fun j hj => ?_) l
          simp only [Fin.cons_succ]
          exact h j (fun he => hj (congrArg Fin.succ he))
        simp only [g', heq]
      have hfirst (a : A) (x : Fin n → A) :
          g 0 (Fin.cons a x) = g 0 (Fin.cons a₀ x) := by
        apply hind
        intro l
        refine Fin.cases (fun hl => False.elim (hl rfl)) (fun _ => by simp) l
      have hleft : (𝔼 x, T x * ∏ i, g i x) =
          𝔼 x : Fin n → A, g 0 (Fin.cons a₀ x) * (𝔼 a : A, U a x) := by
        rw [expect_finCons, Finset.expect_comm]
        apply Finset.expect_congr rfl
        intro x _
        rw [Finset.mul_expect]
        apply Finset.expect_congr rfl
        intro a _
        rw [Fin.prod_univ_succ, hfirst]
        simp only [U]
        ring
      have hright : (𝔼 x : Fin n → A, (𝔼 a : A, U a x) ^ 2) =
          𝔼 a : A, 𝔼 b : A, V a b := by
        simp_rw [pow_two, Fintype.expect_mul_expect]
        rw [Finset.expect_comm]
        apply Finset.expect_congr rfl
        intro a _
        rw [Finset.expect_comm]
        apply Finset.expect_congr rfl
        intro b _
        apply Finset.expect_congr rfl
        intro x _
        simp only [U, T', g', Finset.prod_mul_distrib]
        ring
      have hsq : (𝔼 x, T x * ∏ i, g i x) ^ 2 ≤ 𝔼 a : A, 𝔼 b : A, V a b := by
        rw [← hright, hleft]
        exact expect_mul_sq_of_bounded _ _ (fun x => hg _ _)
      rw [pow_succ, Nat.mul_comm (2 ^ n) 2, pow_mul, realBoxMoment]
      calc
        _ ≤ (𝔼 a : A, 𝔼 b : A, V a b) ^ (2 ^ n) :=
          pow_le_pow_left₀ (sq_nonneg _) hsq _
        _ ≤ 𝔼 a : A, (𝔼 b : A, V a b) ^ (2 ^ n) := expect_dyadic_pow_le _ _
        _ ≤ 𝔼 a : A, 𝔼 b : A, (V a b) ^ (2 ^ n) :=
          Finset.expect_le_expect (fun a _ => expect_dyadic_pow_le (V a) _)
        _ ≤ _ := Finset.expect_le_expect fun a _ =>
          Finset.expect_le_expect fun b _ => ih (T' a b) (g' a b) (hg' a b) (hind' a b)

private theorem prod_finCons {A : Type*} [Fintype A] {n : ℕ}
    (f : (Fin (n + 1) → A) → ℝ) :
    (∏ x, f x) = ∏ a : A, ∏ x : Fin n → A, f (Fin.cons a x) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => A)
  calc
    _ = ∏ y : A × (Fin n → A), f (e y) :=
      Fintype.prod_equiv e.symm _ _ (fun x => by simp)
    _ = _ := by simp only [Fintype.prod_prod_type, e, Fin.consEquiv_apply]

/-- The recursive Cauchy–Schwarz moment is the average over all box vertices. -/
theorem realBoxMoment_eq_vertices {A : Type*} [Fintype A]
    (n : ℕ) (T : (Fin n → A) → ℝ) :
    realBoxMoment n T = 𝔼 x : Fin n → A × A, ∏ ω : Fin n → Bool,
      T (fun i => if ω i then (x i).2 else (x i).1) := by
  classical
  induction n with
  | zero =>
      have h (x : Fin 0 → A × A) (ω : Fin 0 → Bool) :
          (fun i => if ω i then (x i).2 else (x i).1) = Fin.elim0 :=
        Subsingleton.elim _ _
      simp only [realBoxMoment, h, Finset.prod_const, Fintype.card_fun, Fintype.card_fin,
        pow_zero, pow_one, Finset.card_univ, Fintype.expect_const]
  | succ n ih =>
      rw [realBoxMoment, expect_finCons]
      let U (a b : A) := 𝔼 x : Fin n → A × A, ∏ ω : Fin (n + 1) → Bool,
        T (fun i => if ω i then ((Fin.cons (a, b) x : Fin (n + 1) → A × A) i).2 else ((Fin.cons (a, b) x : Fin (n + 1) → A × A) i).1)
      have hU : (𝔼 p : A × A, U p.1 p.2) = 𝔼 a : A, 𝔼 b : A, U a b := by
        simpa only [Finset.univ_product_univ] using
          Finset.expect_product' (Finset.univ : Finset A) (Finset.univ : Finset A) U
      change _ = 𝔼 p : A × A, U p.1 p.2
      rw [hU]
      apply Finset.expect_congr rfl
      intro a _
      apply Finset.expect_congr rfl
      intro b _
      rw [ih]
      dsimp only [U]
      apply Finset.expect_congr rfl
      intro x _
      rw [prod_finCons, Fintype.prod_bool, Finset.prod_mul_distrib]
      have hc (c : Bool) (ω : Fin n → Bool) :
          (fun i => if (Fin.cons c ω : Fin (n + 1) → Bool) i then ((Fin.cons (a, b) x : Fin (n + 1) → A × A) i).2
            else ((Fin.cons (a, b) x : Fin (n + 1) → A × A) i).1) =
          Fin.cons (if c then b else a) (fun i => if ω i then (x i).2 else (x i).1) := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp
      simp only [hc, Bool.false_eq_true, ite_false, ite_true]
      exact mul_comm _ _

private def coordinateDifferenceEquiv {A : Type*} [AddCommGroup A] : A × A ≃ A × A where
  toFun p := (p.1, p.2 - p.1)
  invFun p := (p.1, p.1 + p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private theorem expect_coordinate_sum {A : Type*} [Fintype A] [AddCommGroup A]
    (n : ℕ) (F : A → ℝ) : (𝔼 x : Fin (n + 1) → A, F (∑ i, x i)) = 𝔼 a, F a := by
  classical
  rw [expect_finCons, Finset.expect_comm]
  have hb (x : Fin n → A) : (𝔼 a : A, F (∑ i : Fin (n + 1), (Fin.cons a x : Fin (n + 1) → A) i)) = 𝔼 a, F a := by
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    exact Fintype.expect_equiv (Equiv.addRight (∑ i, x i)) _ _ (fun a => rfl)
  simp only [hb, Fintype.expect_const]

/-- The usual real Gowers cube moment on a finite additive group. -/
noncomputable def localGowersCubeMoment {A : Type*} [Fintype A] [AddCommGroup A]
    (n : ℕ) (θ : A → ℝ) : ℝ :=
  𝔼 x : A, 𝔼 h : Fin n → A, ∏ ω : Fin n → Bool,
    θ (x + ∑ i, if ω i then h i else 0)

/-- A box moment of a function of the coordinate sum is exactly its Gowers cube moment. -/
theorem realBoxMoment_sum_eq_localGowersCubeMoment
    {A : Type*} [Fintype A] [AddCommGroup A] (n : ℕ) (θ : A → ℝ) :
    realBoxMoment (n + 1) (fun x => θ (∑ i, x i)) = localGowersCubeMoment (n + 1) θ := by
  classical
  let e :=
    (Equiv.piCongrRight (fun _ : Fin (n + 1) => coordinateDifferenceEquiv (A := A))).trans
      (Equiv.arrowProdEquivProdArrow (Fin (n + 1)) (fun _ => A) (fun _ => A))
  let P (x : A) (h : Fin (n + 1) → A) :=
    ∏ ω : Fin (n + 1) → Bool, θ (x + ∑ i, if ω i then h i else 0)
  rw [realBoxMoment_eq_vertices]
  calc
    _ = 𝔼 p : (Fin (n + 1) → A) × (Fin (n + 1) → A), P (∑ i, p.1 i) p.2 := by
      apply Fintype.expect_equiv e
      intro v
      apply Finset.prod_congr rfl
      intro ω _
      congr 1
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases hw : ω i <;> simp [e, hw, coordinateDifferenceEquiv]
    _ = 𝔼 x : Fin (n + 1) → A, 𝔼 h : Fin (n + 1) → A, P (∑ i, x i) h := by
      simpa only [Finset.univ_product_univ] using
        Finset.expect_product' (Finset.univ : Finset (Fin (n + 1) → A))
          (Finset.univ : Finset (Fin (n + 1) → A)) (fun x h => P (∑ i, x i) h)
    _ = _ := by
      rw [localGowersCubeMoment, Finset.expect_comm]
      conv_rhs => rw [Finset.expect_comm]
      apply Finset.expect_congr rfl
      intro h _
      exact expect_coordinate_sum n (fun x => P x h)

/-- After rank-two reparametrization, each auxiliary linear form misses its own
coordinate. The estimate is stated as a power inequality so no norm root is needed. -/
theorem localGowers_affine_coordinate_bound {A : Type*} [Fintype A] [CommRing A]
    (n : ℕ) (θ : A → ℝ) (h : Fin (n + 1) → A) (f : Fin (n + 1) → A → ℝ)
    (hf : ∀ i z, |f i z| ≤ 1) :
    (𝔼 x : Fin (n + 1) → A,
      θ (∑ i, x i) * ∏ i, f i (∑ j, (h i - h j) * x j)) ^ (2 ^ (n + 1)) ≤
      localGowersCubeMoment (n + 1) θ := by
  rw [← realBoxMoment_sum_eq_localGowersCubeMoment]
  apply pow_expect_mul_prod_le_realBoxMoment
  · exact fun i x => hf i (∑ j, (h i - h j) * x j)
  · intro i x y he
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : j = i
    · simp [hij]
    · rw [he j hij]

private def twoShiftCoordinates {A : Type*} [Field A]
    (h₀ h₁ tailD tailS : A) (hne : h₀ ≠ h₁) : A × A ≃ A × A where
  toFun p := (p.1 + p.2 + tailD, -(h₀ * p.1 + h₁ * p.2 + tailS))
  invFun p :=
    let a := (p.2 + tailS + h₁ * (p.1 - tailD)) / (h₁ - h₀)
    (a, p.1 - tailD - a)
  left_inv p := by
    have hd : h₁ - h₀ ≠ 0 := sub_ne_zero.mpr hne.symm
    ext <;> dsimp <;> field_simp <;> ring
  right_inv p := by
    have hd : h₁ - h₀ ≠ 0 := sub_ne_zero.mpr hne.symm
    ext <;> dsimp <;> field_simp <;> ring

private theorem expect_product_univ {A B : Type*} [Fintype A] [Fintype B] (F : A → B → ℝ) :
    (𝔼 p : A × B, F p.1 p.2) = 𝔼 a : A, 𝔼 b : B, F a b := by
  simpa only [Finset.univ_product_univ] using
    Finset.expect_product' (Finset.univ : Finset A) (Finset.univ : Finset B) F

/-- Two distinct shifts make the change of coordinates onto the pair (d,s) uniform. -/
theorem expect_two_linear_forms {A : Type*} [Fintype A] [Field A] (n : ℕ)
    (h : Fin (n + 2) → A) (hne : h 0 ≠ h (Fin.succ 0)) (F : A → A → ℝ) :
    (𝔼 x : Fin (n + 2) → A, F (∑ i, x i) (-(∑ i, h i * x i))) =
      (𝔼 d : A, 𝔼 s : A, F d s) := by
  classical
  let D (z : Fin n → A) := ∑ j, z j
  let S (z : Fin n → A) := ∑ j, h j.succ.succ * z j
  let U (a b : A) (z : Fin n → A) :=
    F (a + b + D z) (-(h 0 * a + h (Fin.succ 0) * b + S z))
  have hsplit : (𝔼 x : Fin (n + 2) → A, F (∑ i, x i) (-(∑ i, h i * x i))) =
      𝔼 a : A, 𝔼 b : A, 𝔼 z : Fin n → A, U a b z := by
    rw [expect_finCons]
    apply Finset.expect_congr rfl
    intro a _
    rw [expect_finCons]
    apply Finset.expect_congr rfl
    intro b _
    apply Finset.expect_congr rfl
    intro z _
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, U, D, S]
    congr 1 <;> ring
  rw [hsplit]
  have hswap : (𝔼 a : A, 𝔼 b : A, 𝔼 z : Fin n → A, U a b z) =
      𝔼 z : Fin n → A, 𝔼 a : A, 𝔼 b : A, U a b z := by
    simp_rw [show ∀ a : A, (𝔼 b : A, 𝔼 z : Fin n → A, U a b z) =
      𝔼 z : Fin n → A, 𝔼 b : A, U a b z from
      fun a => Finset.expect_comm _ _ (U a)]
    exact Finset.expect_comm _ _ _
  rw [hswap]
  have hz (z : Fin n → A) : (𝔼 a : A, 𝔼 b : A, U a b z) =
      𝔼 d : A, 𝔼 s : A, F d s := by
    rw [← expect_product_univ, ← expect_product_univ]
    exact Fintype.expect_equiv (twoShiftCoordinates _ _ _ _ hne) _ _ (fun _ => rfl)
  simp only [hz, Fintype.expect_const]

/-- Finite generalized von Neumann inequality for the forms d and s + hᵢd. -/
theorem localGowers_cyclic_linear_forms_bound
    {A : Type*} [Fintype A] [Field A] (n : ℕ) (θ : A → ℝ)
    (h : Fin (n + 2) → A) (hne : h 0 ≠ h (Fin.succ 0))
    (f : Fin (n + 2) → A → ℝ) (hf : ∀ i z, |f i z| ≤ 1) :
    (𝔼 d : A, 𝔼 s : A, θ d * ∏ i, f i (s + h i * d)) ^ (2 ^ (n + 2)) ≤
      localGowersCubeMoment (n + 2) θ := by
  rw [← expect_two_linear_forms n h hne (fun d s => θ d * ∏ i, f i (s + h i * d))]
  have hforms (x : Fin (n + 2) → A) (i : Fin (n + 2)) :
      -(∑ j, h j * x j) + h i * (∑ j, x j) = ∑ j, (h i - h j) * x j := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  simp_rw [hforms]
  exact localGowers_affine_coordinate_bound (n + 1) θ h f hf

/-- A nonnegative uniformity bound expressed in moment form gives the
absolute-value estimate with the same bound and no exponent loss. -/
theorem abs_cyclic_linear_forms_le_of_gowers
    {A : Type*} [Fintype A] [Field A] (n : ℕ) (θ : A → ℝ)
    (h : Fin (n + 2) → A) (hne : h 0 ≠ h (Fin.succ 0))
    (f : Fin (n + 2) → A → ℝ) (hf : ∀ i z, |f i z| ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hθ : localGowersCubeMoment (n + 2) θ ≤ δ ^ (2 ^ (n + 2))) :
    |𝔼 d : A, 𝔼 s : A, θ d * ∏ i, f i (s + h i * d)| ≤ δ := by
  have hm := (localGowers_cyclic_linear_forms_bound n θ h hne f hf).trans hθ
  let M : ℝ := 𝔼 d : A, 𝔼 s : A, θ d * ∏ i, f i (s + h i * d)
  change |M| ≤ δ
  change M ^ (2 ^ (n + 2)) ≤ δ ^ (2 ^ (n + 2)) at hm
  have he : Even (2 ^ (n + 2)) := by
    exact ⟨2 ^ (n + 1), by rw [show n + 2 = (n + 1) + 1 by omega, pow_succ, Nat.mul_two]⟩
  have ha : |M| ^ (2 ^ (n + 2)) = M ^ (2 ^ (n + 2)) := by
    rcases abs_choice M with hM | hM
    · rw [hM]
    · rw [hM, he.neg_pow]
  by_contra! hbad
  exact (not_lt_of_ge (ha.trans_le hm))
    (pow_lt_pow_left₀ hbad hδ (by positivity : 2 ^ (n + 2) ≠ 0))

/-- A cyclic vertex with a representative in the support equals the integer vertex
when the base and every first-step vertex lie in a short interval. -/
theorem supported_cube_vertex_no_wrap {n : ℕ} {D q x y : ℤ}
    (h : Fin n → ℤ) (ω : Fin n → Bool) (hD : 0 < D)
    (hx₀ : 0 ≤ x) (hxD : x < D) (hy₀ : 0 ≤ y) (hyD : y < D)
    (hfirst : ∀ i, 0 ≤ x + h i ∧ x + h i < D)
    (hq : ((n : ℤ) + 1) * D < q)
    (hmod : (x + ∑ i, if ω i then h i else 0) ≡ y [ZMOD q]) :
    x + (∑ i, if ω i then h i else 0) = y := by
  let S : ℤ := ∑ i, if ω i then h i else 0
  have hsum : |S| ≤ (n : ℤ) * D := by
    dsimp only [S]
    calc
      _ ≤ ∑ i : Fin n, |if ω i then h i else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, D := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := hfirst i
        have hi' : |h i| ≤ D := abs_le.mpr ⟨by omega, by omega⟩
        split_ifs <;> simp [hi', hD.le]
      _ = _ := by simp
  have hxy : |y - x| ≤ D := abs_le.mpr ⟨by omega, by omega⟩
  have hnear : |y - (x + S)| < q := by
    rw [show y - (x + S) = y - x - S by ring]
    calc
      _ ≤ |y - x| + |S| := abs_sub _ _
      _ ≤ D + (n : ℤ) * D := add_le_add hxy hsum
      _ < q := by linarith
  have hq₀ : 0 < q :=
    lt_of_le_of_lt (mul_nonneg (by positivity) hD.le) hq
  obtain ⟨v, hv⟩ := hmod.dvd
  change y - (x + S) = q * v at hv
  change x + S = y
  by_contra hbad
  have hvne : v ≠ 0 := by
    intro hv₀
    simp [hv₀] at hv
    exact hbad (sub_eq_zero.mp hv).symm
  rw [hv, abs_mul, abs_of_pos hq₀] at hnear
  have hl := mul_le_mul_of_nonneg_left (Int.one_le_abs hvne) hq₀.le
  nlinarith

end LocalGowers

end FareyGoldbach.QuantitativeOddChowlaScales


namespace FareyGoldbach.QuantitativeOddChowlaScales
section BadScalesAndDrift

/-- A bounded search for a small value along every orbit of the same real step. -/
def UniformGood (F : ℝ → ℝ) (step : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ t : ℝ, 0 ≤ t →
    ∃ j : ℕ, j ≤ J ∧ |F (t + (j : ℝ) * step)| < ε

/-- The epsilon formulation of an eventual nonpositive upper drift. -/
def UpperDrift (F : ℝ → ℝ) (step : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧
    ∀ t : ℝ, T ≤ t → F (t + step) - F t ≤ ε

/-- The epsilon formulation of an eventual nonnegative lower drift. -/
def LowerDrift (F : ℝ → ℝ) (step : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧
    ∀ t : ℝ, T ≤ t → -ε ≤ F (t + step) - F t

open Filter
open scoped Topology

private theorem telescoping_upper_drift {F : ℝ → ℝ} {step T δ : ℝ}
    (hstep : 0 ≤ step) (hdrift : ∀ t : ℝ, T ≤ t → F (t + step) - F t ≤ δ)
    {t : ℝ} (ht : T ≤ t) (j : ℕ) :
    F (t + (j : ℝ) * step) - F t ≤ (j : ℝ) * δ := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hj : T ≤ t + (j : ℝ) * step :=
        le_trans ht (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hstep))
      have h := hdrift _ hj
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      nlinarith only [h, ih]

/-- Uniform recurrence to small values makes an upper drift bound sufficient. -/
theorem tendsto_zero_of_upperDrift {F : ℝ → ℝ} {step : ℝ} (hstep : 0 < step)
    (hgood : UniformGood F step) (hdrift : UpperDrift F step) :
    Tendsto F atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ := hgood (ε / 2) (by positivity)
  let δ : ℝ := ε / (2 * ((J : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hbound (k : ℕ) (hk : k ≤ J) : (k : ℝ) * δ ≤ ε / 2 := by
    have hden : 0 < 2 * ((J : ℝ) + 1) := by positivity
    have hkj : (k : ℝ) ≤ J := Nat.cast_le.mpr hk
    dsimp [δ]
    rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith only [hkj, hε]
  obtain ⟨T, hT, hupper⟩ := hdrift δ hδ
  refine ⟨T + (J : ℝ) * step, ?_⟩
  intro t ht
  have htT : T ≤ t := le_trans (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg J) hstep.le)) ht
  have ht0 : 0 ≤ t := hT.trans htT
  have hbaseT : T ≤ t - (J : ℝ) * step := by linarith only [ht]
  have hbase0 : 0 ≤ t - (J : ℝ) * step := hT.trans hbaseT
  obtain ⟨jBefore, hjBefore, hsmallBefore⟩ := hJ (t - (J : ℝ) * step) hbase0
  obtain ⟨jAfter, hjAfter, hsmallAfter⟩ := hJ t ht0
  let b : ℝ := t - (J : ℝ) * step + (jBefore : ℝ) * step
  have hbT : T ≤ b := hbaseT.trans (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg jBefore) hstep.le))
  have hb_eq : b + ((J - jBefore : ℕ) : ℝ) * step = t := by
    dsimp [b]
    rw [Nat.cast_sub hjBefore]
    ring
  have hbefore := telescoping_upper_drift hstep.le hupper hbT (J - jBefore)
  rw [hb_eq] at hbefore
  have hafter := telescoping_upper_drift hstep.le hupper htT jAfter
  have hbsmall : |F b| < ε / 2 := hsmallBefore
  have hb := (abs_lt.mp hbsmall).2
  have ha := (abs_lt.mp hsmallAfter).1
  have hbounded_before := hbound (J - jBefore) (Nat.sub_le J jBefore)
  have hbounded_after := hbound jAfter hjAfter
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith only [ha, hafter, hbounded_after],
    by linarith only [hb, hbefore, hbounded_before]⟩

/-- The same recurrence condition suffices for a lower drift bound. -/
theorem tendsto_zero_of_lowerDrift {F : ℝ → ℝ} {step : ℝ} (hstep : 0 < step)
    (hgood : UniformGood F step) (hdrift : LowerDrift F step) :
    Tendsto F atTop (𝓝 0) := by
  have hnGood : UniformGood (fun t => -F t) step := by
    intro ε hε
    obtain ⟨J, hJ⟩ := hgood ε hε
    refine ⟨J, fun t ht => ?_⟩
    simpa only [abs_neg] using hJ t ht
  have hnDrift : UpperDrift (fun t => -F t) step := by
    intro ε hε
    obtain ⟨T, hT, h⟩ := hdrift ε hε
    exact ⟨T, hT, fun t ht => by linarith only [h t ht]⟩
  have hn := (tendsto_zero_of_upperDrift hstep hnGood hnDrift).neg
  simpa only [neg_neg, neg_zero] using hn

private theorem both_drift_of_tendsto_zero {F : ℝ → ℝ} {step : ℝ} (hstep : 0 ≤ step)
    (hF : Tendsto F atTop (𝓝 0)) : UpperDrift F step ∧ LowerDrift F step := by
  rw [Metric.tendsto_atTop] at hF
  have aux (ε : ℝ) (hε : 0 < ε) : ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t →
      -ε ≤ F (t + step) - F t ∧ F (t + step) - F t ≤ ε := by
    obtain ⟨T, hT⟩ := hF (ε / 2) (by positivity)
    refine ⟨max 0 T, le_max_left _ _, fun t ht => ?_⟩
    have ht' : T ≤ t := (le_max_right 0 T).trans ht
    have hu' : T ≤ t + step := ht'.trans (le_add_of_nonneg_right hstep)
    have h₁ := hT t ht'
    have h₂ := hT (t + step) hu'
    rw [Real.dist_eq, sub_zero, abs_lt] at h₁ h₂
    exact ⟨by linarith only [h₁.2, h₂.1], by linarith only [h₁.1, h₂.2]⟩
  constructor <;> intro ε hε <;> obtain ⟨T, hT, h⟩ := aux ε hε
  · exact ⟨T, hT, fun t ht => (h t ht).2⟩
  · exact ⟨T, hT, fun t ht => (h t ht).1⟩

/-- The two separate one-sided equivalences, for a real log-scale parameter. -/
theorem one_sided_drift_iff {F : ℝ → ℝ} {step : ℝ} (hstep : 0 < step)
    (hgood : UniformGood F step) :
    (Tendsto F atTop (𝓝 0) ↔ UpperDrift F step) ∧
    (Tendsto F atTop (𝓝 0) ↔ LowerDrift F step) :=
  ⟨⟨fun h => (both_drift_of_tendsto_zero hstep.le h).1,
      tendsto_zero_of_upperDrift hstep hgood⟩,
   ⟨fun h => (both_drift_of_tendsto_zero hstep.le h).2,
      tendsto_zero_of_lowerDrift hstep hgood⟩⟩


/-- For bounded values the epsilon drift statements are the indicated limit inequalities. -/
theorem one_sided_drift_limits_iff {F : ℝ → ℝ} {step : ℝ}
    (hstep : 0 < step) (hgood : UniformGood F step) {B : ℝ}
    (hB : ∀ t, |F t| ≤ B) :
    (Tendsto F atTop (𝓝 0) ↔ limsup (fun t => F (t + step) - F t) atTop ≤ 0) ∧
    (Tendsto F atTop (𝓝 0) ↔ 0 ≤ liminf (fun t => F (t + step) - F t) atTop) := by
  let d : ℝ → ℝ := fun t => F (t + step) - F t
  have b₀ : ∀ t, -2 * B ≤ d t := by
    intro t
    have hl := (abs_le.mp (hB (t + step))).1
    have hr := (abs_le.mp (hB t)).2
    change -2 * B ≤ F (t + step) - F t
    linarith only [hl, hr]
  have b₁ : ∀ t, d t ≤ 2 * B := by
    intro t
    have hl := (abs_le.mp (hB (t + step))).2
    have hr := (abs_le.mp (hB t)).1
    change F (t + step) - F t ≤ 2 * B
    linarith only [hl, hr]
  have h₀ : IsBoundedUnder (· ≥ ·) atTop d := Filter.isBoundedUnder_of ⟨-2 * B, b₀⟩
  have h₁ : IsBoundedUnder (· ≤ ·) atTop d := Filter.isBoundedUnder_of ⟨2 * B, b₁⟩
  obtain ⟨up, low⟩ := one_sided_drift_iff hstep hgood
  constructor
  · rw [up]
    change UpperDrift F step ↔ limsup d atTop ≤ 0
    rw [limsup_le_iff h₀.isCoboundedUnder_le h₁]
    constructor
    · intro drift y hy
      obtain ⟨T, _hT, h⟩ := drift (y / 2) (by positivity)
      exact eventually_atTop.2 ⟨T, fun t ht => (h t ht).trans_lt (by linarith)⟩
    · intro drift ε hε
      obtain ⟨T, h⟩ := eventually_atTop.1 (drift ε hε)
      exact ⟨max 0 T, le_max_left _ _, fun t ht => (h t ((le_max_right 0 T).trans ht)).le⟩
  · rw [low]
    change LowerDrift F step ↔ 0 ≤ liminf d atTop
    rw [le_liminf_iff h₁.isCoboundedUnder_ge h₀]
    constructor
    · intro drift y hy
      obtain ⟨T, _hT, h⟩ := drift (-y / 2) (by linarith)
      exact eventually_atTop.2 ⟨T, fun t ht => (show y < -(-y / 2) by linarith).trans_le (h t ht)⟩
    · intro drift ε hε
      obtain ⟨T, h⟩ := eventually_atTop.1 (drift (-ε) (by linarith))
      exact ⟨max 0 T, le_max_left _ _, fun t ht => (h t ((le_max_right 0 T).trans ht)).le⟩


/-- A bounded sequence averaged up to the integer part of a real cutoff. -/
noncomputable def normalizedPartialSum (a : ℕ → ℝ) (X : ℝ) : ℝ :=
  (∑ n ∈ Finset.range ⌊X⌋₊, a (n + 1)) / X

private theorem abs_prefix_sum_le (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) (m : ℕ) :
    |∑ n ∈ Finset.range m, a (n + 1)| ≤ (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      exact (abs_add_le _ _).trans (add_le_add ih (ha (m + 1)))

private theorem abs_prefix_sum_sub_le (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1)
    {m n : ℕ} (hmn : m ≤ n) :
    |(∑ j ∈ Finset.range n, a (j + 1)) - ∑ j ∈ Finset.range m, a (j + 1)| ≤
      (n : ℝ) - (m : ℝ) := by
  rw [← Finset.sum_Ico_eq_sub (fun j => a (j + 1)) hmn, ← Nat.cast_sub hmn]
  calc
    |∑ j ∈ Finset.Ico m n, a (j + 1)| ≤ ∑ j ∈ Finset.Ico m n, |a (j + 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.Ico m n, (1 : ℝ) := Finset.sum_le_sum fun j _ => ha (j + 1)
    _ = (↑(n - m) : ℝ) := by simp

private theorem normalizedPartialSum_variation (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1)
    {X Y : ℝ} (hX : 0 < X) (hXY : X ≤ Y) :
    |normalizedPartialSum a Y - normalizedPartialSum a X| ≤
      ((⌊Y⌋₊ : ℝ) - ⌊X⌋₊) / Y + (1 - X / Y) := by
  have hY := hX.trans_le hXY
  have hfloor : ⌊X⌋₊ ≤ ⌊Y⌋₊ := Nat.floor_mono hXY
  have hsX := abs_prefix_sum_le a ha ⌊X⌋₊
  have hsYX := abs_prefix_sum_sub_le a ha hfloor
  let U : ℝ := ∑ n ∈ Finset.range ⌊X⌋₊, a (n + 1)
  let V : ℝ := ∑ n ∈ Finset.range ⌊Y⌋₊, a (n + 1)
  change |V / Y - U / X| ≤ _
  have split : V / Y - U / X = (V - U) / Y + (U / X) * (X / Y - 1) := by
    field_simp [hX.ne', hY.ne']; ring
  have hratio : X / Y ≤ 1 := (div_le_one hY).2 hXY
  have hmean' : |U| / X ≤ 1 :=
    (div_le_one hX).2 (hsX.trans (Nat.floor_le hX.le))
  rw [split]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [abs_div, abs_of_pos hY] using div_le_div_of_nonneg_right hsYX hY.le
  · rw [abs_mul, abs_div, abs_of_pos hX, abs_of_nonpos (sub_nonpos.mpr hratio), neg_sub]
    simpa using mul_le_mul_of_nonneg_right hmean' (sub_nonneg.mpr hratio)

/-- The exact right-hand modulus when the initial cutoff is integral. -/
theorem normalizedPartialSum_integer_scale_modulus (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1)
    {N : ℕ} (hN : 0 < N) {u : ℝ} (hu : 0 ≤ u) :
    |normalizedPartialSum a ((N : ℝ) * Real.exp u) - normalizedPartialSum a N| ≤
      2 * (1 - Real.exp (-u)) := by
  have hNp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hYp : 0 < (N : ℝ) * Real.exp u := mul_pos hNp (Real.exp_pos u)
  have hY : (N : ℝ) ≤ (N : ℝ) * Real.exp u := by
    have h := Real.add_one_le_exp u
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ Real.exp u by linarith) hNp.le
  refine (normalizedPartialSum_variation a ha hNp hY).trans ?_
  rw [Nat.floor_natCast]
  have hfloor : (↑⌊(N : ℝ) * Real.exp u⌋₊ : ℝ) ≤ (N : ℝ) * Real.exp u :=
    Nat.floor_le hYp.le
  have hfrac := (div_le_div_of_nonneg_right (sub_le_sub_right hfloor (N : ℝ)) hYp.le)
  have hratio : (N : ℝ) / ((N : ℝ) * Real.exp u) = Real.exp (-u) := by
    rw [Real.exp_neg]
    field_simp [hNp.ne', (Real.exp_pos u).ne']
  rw [hratio]
  simp only [sub_div, div_self hYp.ne', hratio] at hfrac ⊢
  linarith only [hfrac]

/-- A linear bound for the exact integer-cutoff modulus. -/
theorem two_mul_one_sub_exp_neg_le {u : ℝ} :
    2 * (1 - Real.exp (-u)) ≤ 2 * u := by
  linarith only [Real.add_one_le_exp (-u)]

/-- The corresponding one-sided modulus at a real starting point. -/
theorem normalizedPartialSum_real_scale_modulus (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1)
    (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    |normalizedPartialSum a (Real.exp (t + u)) - normalizedPartialSum a (Real.exp t)| ≤
      2 * u + Real.exp (-t) := by
  have hX : 0 < Real.exp t := Real.exp_pos t
  have hY : 0 < Real.exp (t + u) := Real.exp_pos _
  have hXY : Real.exp t ≤ Real.exp (t + u) := Real.exp_le_exp.mpr (by linarith)
  refine (normalizedPartialSum_variation a ha hX hXY).trans ?_
  have hfx : (↑⌊Real.exp t⌋₊ : ℝ) + 1 > Real.exp t := Nat.lt_floor_add_one _
  have hfy : (↑⌊Real.exp (t + u)⌋₊ : ℝ) ≤ Real.exp (t + u) := Nat.floor_le hY.le
  have hdiff : (↑⌊Real.exp (t + u)⌋₊ : ℝ) - ⌊Real.exp t⌋₊ ≤
      Real.exp (t + u) - Real.exp t + 1 := by linarith only [hfx,hfy]
  have hratio : Real.exp t / Real.exp (t + u) = Real.exp (-u) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  have herror : 1 / Real.exp (t + u) ≤ Real.exp (-t) := by
    rw [one_div, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hfrac := div_le_div_of_nonneg_right hdiff hY.le
  simp only [add_div, sub_div, div_self hY.ne', hratio] at hfrac ⊢
  linarith only [hfrac, herror, two_mul_one_sub_exp_neg_le (u := u)]


open MeasureTheory

/-- Sum the mass contributed by disjoint right neighborhoods of the sampled scales. -/
theorem bad_scale_card_mul_le_integral {F : ℝ → ℝ} {t step width ε : ℝ} {J : ℕ}
    (hw : 0 ≤ width) (hws : width ≤ step)
    (hI : ∀ a b, IntervalIntegrable (fun x => |F x|) volume a b)
    (hsustained : ∀ j : ℕ, j < J → ε < |F (t + (j : ℝ) * step)| →
      ∀ u ∈ Set.Icc 0 width, ε / 2 ≤ |F (t + (j : ℝ) * step + u)|) :
    (((Finset.range J).filter fun j : ℕ => ε < |F (t + (j : ℝ) * step)|).card : ℝ) *
      (width * (ε / 2)) ≤
        ∫ x in t..t + (J : ℝ) * step, |F x| := by
  classical
  let start : ℕ → ℝ := fun j => t + (j : ℝ) * step
  let cell : ℕ → ℝ := fun j => ∫ x in start j..start (j + 1), |F x|
  have hstep (j : ℕ) : start (j + 1) = start j + step := by
    simp only [start, Nat.cast_add, Nat.cast_one]
    ring
  have hcell (j : ℕ) (hj : j < J) :
      (if ε < |F (start j)| then width * (ε / 2) else 0) ≤ cell j := by
    by_cases hb : ε < |F (start j)|
    · simp only [hb, ite_true]
      have hleft : start j ≤ start j + width := le_add_of_nonneg_right hw
      have hright : start j + width ≤ start (j + 1) := by
        rw [hstep]
        linarith only [hws]
      have hlocal (x : ℝ) (hx : x ∈ Set.Icc (start j) (start j + width)) :
          ε / 2 ≤ |F x| := by
        have hux : x - start j ∈ Set.Icc 0 width :=
          ⟨sub_nonneg.mpr hx.1, sub_le_iff_le_add.mpr (by simpa [add_comm] using hx.2)⟩
        have h := hsustained j hj hb (x - start j) hux
        have hk : start j + (x - start j) = x := by ring
        change ε / 2 ≤ |F (start j + (x - start j))| at h
        rwa [hk] at h
      have hlo := intervalIntegral.integral_mono_on hleft intervalIntegrable_const
        (hI (start j) (start j + width)) hlocal
      have hcalc :
          (∫ _x : ℝ in start j..start j + width, ε / 2) = width * (ε / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [hcalc] at hlo
      have hhi := intervalIntegral.integral_nonneg (μ := volume) (f := fun x => |F x|) hright
        (fun x _ => abs_nonneg (F x))
      have hsum := intervalIntegral.integral_add_adjacent_intervals
        (hI (start j) (start j + width)) (hI (start j + width) (start (j + 1)))
      change width * (ε / 2) ≤ ∫ x in start j..start (j + 1), |F x|
      linarith only [hlo, hhi, hsum]
    · simp only [hb, ite_false]
      exact intervalIntegral.integral_nonneg (by rw [hstep]; linarith)
        (fun x _ => abs_nonneg (F x))
  have hcells (n : ℕ) : ∑ j ∈ Finset.range n, cell j = ∫ x in start 0..start n, |F x| := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hI (start 0) (start n)) (hI (start n) (start (n + 1)))
  have hstart : start 0 = t := by simp [start]
  rw [show t + (J : ℝ) * step = start J by rfl, ← hstart, ← hcells]
  calc
    _ = ∑ j ∈ Finset.range J,
        if ε < |F (start j)| then width * (ε / 2) else 0 := by
      rw [← Finset.sum_filter]
      simp [start]
    _ ≤ _ := Finset.sum_le_sum fun j hj => hcell j (Finset.mem_range.mp hj)

private theorem abs_left_le_abs_right_plus_abs_diff (x y : ℝ) :
    |x| ≤ |y| + |y - x| := by
  calc
    |x| = |y + -(y - x)| := by congr 1; ring
    _ ≤ _ := by simpa only [abs_neg] using abs_add_le y (-(y - x))

/-- A quantitative bound for a block of integer dyadic scales. -/
theorem dyadic_bad_card_sq_le_integral (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (j₀ J : ℕ)
    (hI : ∀ a₀ b₀, IntervalIntegrable
      (fun t => |normalizedPartialSum a (Real.exp t)|) volume a₀ b₀) :
    (((Finset.range J).filter fun j =>
      ε < |normalizedPartialSum a (↑((2 : ℕ) ^ (j₀ + j)) : ℝ)|).card : ℝ) * (ε ^ 2 / 8) ≤
        ∫ x in (j₀ : ℝ) * Real.log 2..(j₀ : ℝ) * Real.log 2 + (J : ℝ) * Real.log 2,
          |normalizedPartialSum a (Real.exp x)| := by
  have hj (j : ℕ) :
      Real.exp ((j₀ : ℝ) * Real.log 2 + (j : ℝ) * Real.log 2) =
        (↑((2 : ℕ) ^ (j₀ + j)) : ℝ) := by
    rw [← add_mul, ← Nat.cast_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simp
  have hmod := bad_scale_card_mul_le_integral (F := fun t => normalizedPartialSum a (Real.exp t))
    (t := (j₀ : ℝ) * Real.log 2) (step := Real.log 2) (width := ε / 4) (J := J) (ε := ε)
    (by positivity) (by linarith only [Real.log_two_gt_d9, hε₁]) hI
  have hs (j : ℕ) (_hj : j < J)
      (hb : ε < |normalizedPartialSum a
        (Real.exp ((j₀ : ℝ) * Real.log 2 + (j : ℝ) * Real.log 2))|) :
      ∀ u ∈ Set.Icc 0 (ε / 4), ε / 2 ≤ |normalizedPartialSum a
        (Real.exp ((j₀ : ℝ) * Real.log 2 + (j : ℝ) * Real.log 2 + u))| := by
    intro u hu
    rw [hj] at hb
    rw [Real.exp_add, hj]
    have hNp : 0 < (2 : ℕ) ^ (j₀ + j) := by positivity
    have h := (normalizedPartialSum_integer_scale_modulus a ha hNp hu.1).trans
      (two_mul_one_sub_exp_neg_le (u := u))
    have hbnd := abs_left_le_abs_right_plus_abs_diff
      (normalizedPartialSum a (↑((2 : ℕ) ^ (j₀ + j)) : ℝ))
      (normalizedPartialSum a ((↑((2 : ℕ) ^ (j₀ + j)) : ℝ) * Real.exp u))
    linarith only [hb, h, hu.2, hbnd]
  have hh := hmod hs
  simp_rw [hj, show ε / 4 * (ε / 2) = ε ^ 2 / 8 by ring] at hh
  exact hh


/-- Vanishing normalized window means, with the threshold uniform in the left endpoint. -/
def UniformWindowSmall (F : ℝ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
    ∀ t : ℝ, 0 ≤ t → (∫ x in t..t + R, |F x|) < R * η

theorem abs_normalizedPartialSum_le_one (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1)
    {X : ℝ} (hX : 0 < X) : |normalizedPartialSum a X| ≤ 1 := by
  rw [normalizedPartialSum, abs_div, abs_of_pos hX, div_le_one hX]
  exact (abs_prefix_sum_le a ha ⌊X⌋₊).trans (Nat.floor_le hX.le)

theorem intervalIntegrable_abs_log_partial_sum (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1)
    (a₀ b₀ : ℝ) : IntervalIntegrable (fun t => |normalizedPartialSum a (Real.exp t)|)
      volume a₀ b₀ := by
  have mp : Measurable (fun m : ℕ => ∑ j ∈ Finset.range m, a (j + 1)) :=
    Measurable.of_discrete
  have md : Measurable (fun t : ℝ => normalizedPartialSum a (Real.exp t)) :=
    (mp.comp (Nat.measurable_floor.comp Real.measurable_exp)).div Real.measurable_exp
  exact (intervalIntegrable_const (c := (1 : ℝ))).mono_fun md.abs.aestronglyMeasurable
    (ae_of_all _ fun t => by simpa [Real.norm_eq_abs, abs_abs] using
      abs_normalizedPartialSum_le_one a ha (Real.exp_pos t))


/-- Any uniform quantitative estimate with a vanishing rate supplies the qualitative input. -/
theorem uniformWindowSmall_of_rate (F : ℝ → ℝ) {rate : ℝ → ℝ}
    (hlimit : Tendsto rate atTop (𝓝 0)) (R₀ : ℝ)
    (hbound : ∀ R : ℝ, R₀ ≤ R → ∀ t : ℝ, 0 ≤ t →
      (∫ x in t..t + R, |F x|) ≤ R * rate R) :
    UniformWindowSmall F := by
  intro η hη
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp hlimit η hη
  refine ⟨max 1 (max R₀ S), fun R hR t ht => ?_⟩
  have hR_pos : 0 < R := zero_lt_one.trans_le ((le_max_left 1 _).trans hR)
  have hR₀ : R₀ ≤ R := (le_max_left R₀ S).trans ((le_max_right 1 _).trans hR)
  have hSR : S ≤ R := (le_max_right R₀ S).trans ((le_max_right 1 _).trans hR)
  have hηR := hS R hSR
  rw [Real.dist_eq, sub_zero, abs_lt] at hηR
  exact (hbound R hR₀ t ht).trans_lt (mul_lt_mul_of_pos_left hηR.2 hR_pos)

/-- A vanishing window bound supplies bounded gaps on all translated real phases. -/
theorem uniformGood_of_uniformWindowSmall (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1)
    {step : ℝ} (hstep : 0 < step)
    (hwin : UniformWindowSmall (fun t => normalizedPartialSum a (Real.exp t))) :
    UniformGood (fun t => normalizedPartialSum a (Real.exp t)) step := by
  intro ε hε
  let F : ℝ → ℝ := fun t => normalizedPartialSum a (Real.exp t)
  let η : ℝ := ε / 2
  let width : ℝ := min step (η / 8)
  have hη : 0 < η := by dsimp [η]; positivity
  have hw : 0 < width := lt_min hstep (by positivity)
  have hwidth_step : width ≤ step := min_le_left _ _
  have hwidth_η : width ≤ η / 8 := min_le_right _ _
  let T : ℝ := max 0 (-Real.log (η / 4))
  obtain ⟨N, hN⟩ := exists_nat_gt (T / step)
  have hN' : T ≤ (N : ℝ) * step := ((div_lt_iff₀ hstep).1 hN).le
  let β : ℝ := width * (η / 2) / (2 * step)
  have hβ : 0 < β := by dsimp [β]; positivity
  obtain ⟨R₀, hR⟩ := hwin β hβ
  obtain ⟨J, hJ⟩ := exists_nat_gt (max 0 R₀ / step)
  have hJ' : max 0 R₀ < (J : ℝ) * step := (div_lt_iff₀ hstep).1 hJ
  have hR₀ : R₀ ≤ (J : ℝ) * step := (le_max_right 0 R₀).trans hJ'.le
  have hJpos : 0 < (J : ℝ) := by
    have hp := (le_max_left 0 R₀).trans_lt hJ'
    exact pos_of_mul_pos_left hp hstep.le
  refine ⟨N + J, fun t ht => ?_⟩
  let s : ℝ := t + (N : ℝ) * step
  have hTs : T ≤ s := by dsimp [s]; linarith only [ht,hN']
  have hs₀ : 0 ≤ s := (le_max_left 0 _).trans hTs
  have hnoBlock : ∃ j : ℕ, j < J ∧ |F (s + (j : ℝ) * step)| ≤ η := by
    by_contra hn
    have hbad (j : ℕ) (hj : j < J) : η < |F (s + (j : ℝ) * step)| := by
      exact lt_of_not_ge fun hh => hn ⟨j, hj, hh⟩
    have hpersist (j : ℕ) (_hj : j < J) (hb : η < |F (s + (j : ℝ) * step)|) :
        ∀ u ∈ Set.Icc 0 width, η / 2 ≤ |F (s + (j : ℝ) * step + u)| := by
      intro u hu
      let b := s + (j : ℝ) * step
      have hbT : T ≤ b := hTs.trans
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hstep.le))
      have he : Real.exp (-b) ≤ η / 4 := by
        have hh : -Real.log (η / 4) ≤ b := (le_max_right 0 _).trans hbT
        calc
          Real.exp (-b) ≤ Real.exp (Real.log (η / 4)) := Real.exp_le_exp.mpr (by linarith)
          _ = η / 4 := Real.exp_log (by positivity)
      have hmod : |F (b + u) - F b| ≤ 2 * u + Real.exp (-b) :=
        normalizedPartialSum_real_scale_modulus a ha b hu.1
      have hm := abs_left_le_abs_right_plus_abs_diff (F b) (F (b + u))
      have hb' : η < |F b| := hb
      change η / 2 ≤ |F (b + u)|
      linarith only [hmod, hm, hb', he, hu.2, hwidth_η]
    have hncount := bad_scale_card_mul_le_integral hw.le hwidth_step
      (intervalIntegrable_abs_log_partial_sum a ha) hpersist
    have hfilter : ((Finset.range J).filter fun j : ℕ => η < |F (s + (j : ℝ) * step)|) =
        Finset.range J := Finset.filter_eq_self.mpr fun j hj => hbad j (Finset.mem_range.mp hj)
    rw [hfilter, Finset.card_range] at hncount
    have hh := hR ((J : ℝ) * step) hR₀ s hs₀
    have hhalves : ((J : ℝ) * step) * β = (J : ℝ) * (width * (η / 2)) / 2 := by
      dsimp [β]
      field_simp [hstep.ne']
    rw [hhalves] at hh
    change (∫ x in s..s + (J : ℝ) * step, |F x|) < _ at hh
    have hmass : 0 < (J : ℝ) * (width * (η / 2)) := by positivity
    linarith only [hh, hncount, hmass]
  obtain ⟨j, hj, hsmall⟩ := hnoBlock
  refine ⟨N + j, Nat.add_le_add_left hj.le N, ?_⟩
  have hphase : t + (↑(N + j) : ℝ) * step = s + (j : ℝ) * step := by
    dsimp [s]
    push_cast
    ring
  rw [hphase]
  change |F (s + (j : ℝ) * step)| < ε
  exact hsmall.trans_lt (by dsimp [η]; linarith)

/-- One-sided dyadic drift characterizes convergence under the uniform window estimate. -/
theorem normalized_dyadic_drift_limits_iff (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1)
    (hwin : UniformWindowSmall (fun t => normalizedPartialSum a (Real.exp t))) :
    let F : ℝ → ℝ := fun t => normalizedPartialSum a (Real.exp t)
    let Δ : ℝ → ℝ := fun t => normalizedPartialSum a (2 * Real.exp t) - F t
    (Tendsto F atTop (𝓝 0) ↔ limsup Δ atTop ≤ 0) ∧
      (Tendsto F atTop (𝓝 0) ↔ 0 ≤ liminf Δ atTop) := by
  let F : ℝ → ℝ := fun t => normalizedPartialSum a (Real.exp t)
  have hs : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB (t : ℝ) : |F t| ≤ 1 :=
    abs_normalizedPartialSum_le_one a ha (Real.exp_pos t)
  have result := one_sided_drift_limits_iff hs (uniformGood_of_uniformWindowSmall a ha hs hwin) hB
  have hdouble (t : ℝ) : Real.exp (t + Real.log 2) = 2 * Real.exp t := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm (Real.exp t) 2]
  simpa only [hdouble] using result


/-- The same equivalence on the original real cutoff scale. -/
theorem normalized_full_scale_drift_iff (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1)
    (hwin : UniformWindowSmall (fun t => normalizedPartialSum a (Real.exp t))) :
    let C : ℝ → ℝ := normalizedPartialSum a
    let Δ : ℝ → ℝ := fun X => C (2 * X) - C X
    (Tendsto C atTop (𝓝 0) ↔ limsup Δ atTop ≤ 0) ∧
      (Tendsto C atTop (𝓝 0) ↔ 0 ≤ liminf Δ atTop) := by
  let C : ℝ → ℝ := normalizedPartialSum a
  let Δ : ℝ → ℝ := fun X => C (2 * X) - C X
  have hsup : limsup (fun t => Δ (Real.exp t)) atTop = limsup Δ atTop := by
    change limsup (Δ ∘ Real.exp) atTop = _
    rw [limsup_comp, Real.map_exp_atTop]
  have hinf : liminf (fun t => Δ (Real.exp t)) atTop = liminf Δ atTop := by
    change liminf (Δ ∘ Real.exp) atTop = _
    rw [liminf_comp, Real.map_exp_atTop]
  have h := normalized_dyadic_drift_limits_iff a ha hwin
  change
    (Tendsto (fun t => C (Real.exp t)) atTop (𝓝 0) ↔
      limsup (fun t => Δ (Real.exp t)) atTop ≤ 0) ∧
    (Tendsto (fun t => C (Real.exp t)) atTop (𝓝 0) ↔
      0 ≤ liminf (fun t => Δ (Real.exp t)) atTop) at h
  rw [Real.tendsto_comp_exp_atTop, hsup, hinf] at h
  exact h

/-- The dyadic count bound with the window upper bound supplied as a parameter. -/
theorem dyadic_bad_card_of_window_bound (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1)
    {ε M : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (j₀ J : ℕ)
    (hM : (∫ x in (j₀ : ℝ) * Real.log 2..(j₀ : ℝ) * Real.log 2 + (J : ℝ) * Real.log 2,
      |normalizedPartialSum a (Real.exp x)|) ≤ M) :
    (((Finset.range J).filter fun j =>
      ε < |normalizedPartialSum a (↑((2 : ℕ) ^ (j₀ + j)) : ℝ)|).card : ℝ) ≤
      8 * M / ε ^ 2 := by
  have hmass := (dyadic_bad_card_sq_le_integral a ha hε hε₁ j₀ J
    (intervalIntegrable_abs_log_partial_sum a ha)).trans hM
  apply (le_div_iff₀ (sq_pos_of_pos hε)).2
  calc
    _ = 8 * ((((Finset.range J).filter fun j =>
      ε < |normalizedPartialSum a (↑((2 : ℕ) ^ (j₀ + j)) : ℝ)|).card : ℝ) *
      (ε ^ 2 / 8)) := by ring
    _ ≤ 8 * M := mul_le_mul_of_nonneg_left hmass (by norm_num)

end BadScalesAndDrift
end FareyGoldbach.QuantitativeOddChowlaScales

namespace FareyGoldbach.QuantitativeOddChowlaScales

section FiniteEntropyCRT

open scoped BigOperators

/-- The mass of a fibre of a function of a uniform finite random variable. -/
noncomputable def uniformFiberMass {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (sample : Ω → A) (value : A) : ℝ :=
  (∑ n : Ω, if sample n = value then (1 : ℝ) else 0) / Fintype.card Ω

theorem uniformFiberMass_nonneg {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (sample : Ω → A) (value : A) : 0 ≤ uniformFiberMass sample value := by
  unfold uniformFiberMass
  exact div_nonneg (Finset.sum_nonneg fun _ _ => by split <;> norm_num)
    (Nat.cast_nonneg _)

theorem uniformFiberMass_sum_one {Ω A : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype A] [DecidableEq A] (sample : Ω → A) :
    ∑ value, uniformFiberMass sample value = 1 := by
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold uniformFiberMass
  rw [← Finset.sum_div, Finset.sum_comm]
  simp [eq_comm, hcard]

theorem uniformFiberMass_comp_source {Ω Ω' A : Type*} [Fintype Ω] [Fintype Ω']
    [DecidableEq A] (e : Ω ≃ Ω') (sample : Ω' → A) (value : A) :
    uniformFiberMass (sample ∘ e) value = uniformFiberMass sample value := by
  unfold uniformFiberMass
  rw [Fintype.card_congr e]
  congr 1
  exact e.sum_comp (fun n => if sample n = value then (1 : ℝ) else 0)

theorem uniformFiberMass_comp_target {Ω A B : Type*} [Fintype Ω] [DecidableEq A]
    [DecidableEq B] (e : A ≃ B) (sample : Ω → A) (value : A) :
    uniformFiberMass (e ∘ sample) (e value) = uniformFiberMass sample value := by
  simp [uniformFiberMass, e.apply_eq_iff_eq]

/-- Shannon entropy in nats for a uniform finite sample. -/
noncomputable def finiteShannon {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
    (sample : Ω → A) : ℝ :=
  ∑ value, Real.negMulLog (uniformFiberMass sample value)

theorem finiteShannon_comp_source {Ω Ω' A : Type*} [Fintype Ω] [Fintype Ω']
    [Fintype A] [DecidableEq A] (e : Ω ≃ Ω') (sample : Ω' → A) :
    finiteShannon (sample ∘ e) = finiteShannon sample := by
  simp [finiteShannon, uniformFiberMass_comp_source]

theorem finiteShannon_comp_target {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (e : A ≃ B) (sample : Ω → A) :
    finiteShannon (e ∘ sample) = finiteShannon sample := by
  unfold finiteShannon
  rw [← e.sum_comp (fun b => Real.negMulLog (uniformFiberMass (e ∘ sample) b))]
  simp [uniformFiberMass_comp_target]

/-- Conditional entropy defined by the joint entropy chain rule. -/
noncomputable def finiteConditionalEntropy {Ω A B : Type*} [Fintype Ω] [Fintype A]
    [Fintype B] [DecidableEq A] [DecidableEq B] (f : Ω → A) (g : Ω → B) : ℝ :=
  finiteShannon (fun n => (f n, g n)) - finiteShannon g

/-- Source translation and a deterministic permutation of the conditioning labels. -/
theorem finiteConditionalEntropy_stride {Ω A B : Type*} [Fintype Ω] [Fintype A]
    [Fintype B] [DecidableEq A] [DecidableEq B] (f : Ω → A) (g : Ω → B)
    (sourceShift : Ω ≃ Ω) (labelShift : B ≃ B)
    (hshift : ∀ n, g (sourceShift n) = labelShift (g n)) :
    finiteConditionalEntropy (f ∘ sourceShift) g = finiteConditionalEntropy f g := by
  have hpair :
      (Equiv.prodCongr (Equiv.refl A) labelShift) ∘
          (fun n => ((f ∘ sourceShift) n, g n)) =
        (fun n => (f n, g n)) ∘ sourceShift := by
    funext n
    exact Prod.ext rfl (hshift n).symm
  unfold finiteConditionalEntropy
  rw [← finiteShannon_comp_target (Equiv.prodCongr (Equiv.refl A) labelShift)
    (fun n => ((f ∘ sourceShift) n, g n)), hpair, finiteShannon_comp_source]

/-- The residue vector of an element of a cyclic group whose order is divisible by
the coordinate moduli. -/
def finiteResidueVector {P : Type*} {M : ℕ} (modulus : P → ℕ)
    (hdiv : ∀ p, modulus p ∣ M) (n : ZMod M) : ∀ p, ZMod (modulus p) :=
  fun p => ZMod.castHom (hdiv p) _ n

/-- Every source translation induces a fixed permutation of all CRT coordinates. -/
theorem finiteResidueVector_translate {P : Type*} {M : ℕ} (modulus : P → ℕ)
    (hdiv : ∀ p, modulus p ∣ M) (shift n : ZMod M) :
    finiteResidueVector modulus hdiv (n + shift) =
      Equiv.addRight (finiteResidueVector modulus hdiv shift)
        (finiteResidueVector modulus hdiv n) := by
  funext p
  exact map_add (ZMod.castHom (hdiv p) (ZMod (modulus p))) n shift

/-- The exact entropy telescope, including the conditional information between halves. -/
theorem finiteEntropy_telescope (height mass information : ℕ → ℝ) (N : ℕ)
    (hstep : ∀ m < N,
      height m - height (m + 1) = mass m + information m) :
    (∑ m ∈ Finset.range N, mass m) + (∑ m ∈ Finset.range N, information m) =
      height 0 - height N := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_range_sub' height N]
  exact Finset.sum_congr rfl fun m hm => (hstep m (Finset.mem_range.mp hm)).symm

/-- The information budget when the terminal entropy and half-block information
are both nonnegative. -/
theorem finiteEntropy_telescope_bound (height mass information : ℕ → ℝ) (N : ℕ)
    (hstep : ∀ m < N,
      height m - height (m + 1) = mass m + information m)
    (hfinal : 0 ≤ height N) (hinfo : ∀ m < N, 0 ≤ information m) :
    (∑ m ∈ Finset.range N, mass m) ≤ height 0 := by
  have htel := finiteEntropy_telescope height mass information N hstep
  have hsum : 0 ≤ ∑ m ∈ Finset.range N, information m :=
    Finset.sum_nonneg fun m hm => hinfo m (Finset.mem_range.mp hm)
  linarith

/-- Relative entropy of two finite nonnegative weights. The finite Pinsker
estimate below specifies the support condition separately. -/
noncomputable def finiteRelativeEntropy {ι : Type*} (s : Finset ι)
    (p q : ι → ℝ) : ℝ :=
  ∑ i ∈ s, p i * Real.log (p i / q i)

private theorem finiteEntropy_hellinger_pointwise {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (habs : 0 < p → 0 < q) :
    (√p - √q) ^ 2 ≤ p * Real.log (p / q) + q - p := by
  by_cases hp0 : p = 0
  · simp [hp0, Real.sq_sqrt hq]
  have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have hq' : 0 < q := habs hp'
  have hratio : 0 < q / p := div_pos hq' hp'
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hratio)
  have hlog_eq : Real.log (√(q / p)) = -Real.log (p / q) / 2 := by
    rw [Real.log_sqrt hratio.le, Real.log_div hq'.ne' hp'.ne', Real.log_div hp'.ne' hq'.ne']
    ring
  rw [hlog_eq] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * p by positivity)
  have hsqrt : p * √(q / p) = √p * √q := by
    rw [Real.sqrt_div hq]
    have hroot : √p ≠ 0 := (Real.sqrt_pos.2 hp').ne'
    field_simp
    nlinarith only [Real.sq_sqrt hp, congrArg (fun x : ℝ => x * √q) (Real.sq_sqrt hp)]
  nlinarith only [hmul, hsqrt, Real.sq_sqrt hp, Real.sq_sqrt hq]

/-- Hellinger distance squared is at most finite relative entropy. -/
theorem finiteHellinger_le_relativeEntropy {ι : Type*} (s : Finset ι)
    (p q : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (habs : ∀ i ∈ s, 0 < p i → 0 < q i)
    (htotal : (∑ i ∈ s, p i) = ∑ i ∈ s, q i) :
    (∑ i ∈ s, (√(p i) - √(q i)) ^ 2) ≤ finiteRelativeEntropy s p q := by
  calc
    _ ≤ ∑ i ∈ s, (p i * Real.log (p i / q i) + q i - p i) :=
      Finset.sum_le_sum fun i hi => finiteEntropy_hellinger_pointwise
        (hp i hi) (hq i hi) (habs i hi)
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, htotal, add_sub_cancel_right]
      rfl

/-- A finite Pinsker estimate for a bounded observable, with a factor four
obtained from the Hellinger bound. -/
theorem finitePinsker_boundedObservable {ι : Type*} (s : Finset ι)
    (p q value : ι → ℝ) {bound : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (habs : ∀ i ∈ s, 0 < p i → 0 < q i)
    (hpone : ∑ i ∈ s, p i = 1) (hqone : ∑ i ∈ s, q i = 1)
    (hvalue : ∀ i ∈ s, |value i| ≤ bound) :
    (∑ i ∈ s, (p i - q i) * value i) ^ 2 ≤
      4 * bound ^ 2 * finiteRelativeEntropy s p q := by
  let u : ι → ℝ := fun i => √(p i) - √(q i)
  let v : ι → ℝ := fun i => (√(p i) + √(q i)) * value i
  have hs : (∑ i ∈ s, (p i - q i) * value i) = ∑ i ∈ s, u i * v i := by
    apply Finset.sum_congr rfl
    intro i hi
    calc
      _ = ((√(p i)) ^ 2 - (√(q i)) ^ 2) * value i := by
         rw [Real.sq_sqrt (hp i hi), Real.sq_sqrt (hq i hi)]
      _ = _ := by dsimp [u, v]; ring
  have hu := finiteHellinger_le_relativeEntropy s p q hp hq habs (hpone.trans hqone.symm)
  have hv : (∑ i ∈ s, v i ^ 2) ≤ 4 * bound ^ 2 := by
    calc
      _ ≤ ∑ i ∈ s, (2 * bound ^ 2) * (p i + q i) := by
        apply Finset.sum_le_sum
        intro i hi
        have hvalue_sq : value i ^ 2 ≤ bound ^ 2 :=
          sq_le_sq' (neg_le_of_abs_le (hvalue i hi)) (le_of_abs_le (hvalue i hi))
        have hroot : (√(p i) + √(q i)) ^ 2 ≤ 2 * (p i + q i) := by
          nlinarith only [Real.sq_sqrt (hp i hi), Real.sq_sqrt (hq i hi),
            sq_nonneg (√(p i) - √(q i))]
        dsimp [v]
        rw [mul_pow]
        calc
          _ ≤ (2 * (p i + q i)) * bound ^ 2 :=
            mul_le_mul hroot hvalue_sq (sq_nonneg _)
              (mul_nonneg (by norm_num) (add_nonneg (hp i hi) (hq i hi)))
          _ = _ := by ring
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hpone, hqone]
        ring
  rw [hs]
  calc
    _ ≤ (∑ i ∈ s, u i ^ 2) * ∑ i ∈ s, v i ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s u v
    _ ≤ finiteRelativeEntropy s p q * (4 * bound ^ 2) :=
      mul_le_mul hu hv (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hu)
    _ = _ := by ring

/-- Weighted prime-wise Cauchy--Schwarz. The dyadic block length `D i` is at
most the positive prime parameter `p i`. -/
theorem finitePrimeBudget_weighted {ι : Type*} (s : Finset ι)
    (error information D p : ι → ℝ) {constant budget : ℝ}
    (hD : ∀ i ∈ s, 0 < D i) (hpD : ∀ i ∈ s, D i ≤ p i)
    (hc : 0 ≤ constant)
    (hpoint : ∀ i ∈ s, error i ^ 2 ≤ constant * information i)
    (hbudget : (∑ i ∈ s, information i / D i) ≤ budget) :
    (∑ i ∈ s, |error i| / p i) ^ 2 ≤ constant * budget * (∑ i ∈ s, 1 / p i) := by
  let u : ι → ℝ := fun i => |error i| / √(D i)
  let v : ι → ℝ := fun i => √(D i) / p i
  have sum_eq : (∑ i ∈ s, |error i| / p i) = ∑ i ∈ s, u i * v i := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [u, v]
    have hr : √(D i) ≠ 0 := (Real.sqrt_pos.2 (hD i hi)).ne'
    have hpi : p i ≠ 0 := ((hD i hi).trans_le (hpD i hi)).ne'
    field_simp
  have hu : (∑ i ∈ s, u i ^ 2) ≤ constant * budget := by
    calc
      _ ≤ ∑ i ∈ s, constant * (information i / D i) := by
        apply Finset.sum_le_sum
        intro i hi
        dsimp [u]
        rw [div_pow, sq_abs, Real.sq_sqrt (hD i hi).le, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hpoint i hi) (hD i hi).le
      _ = constant * (∑ i ∈ s, information i / D i) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hbudget hc
  have hv : (∑ i ∈ s, v i ^ 2) ≤ ∑ i ∈ s, 1 / p i := by
    apply Finset.sum_le_sum
    intro i hi
    dsimp [v]
    rw [div_pow, Real.sq_sqrt (hD i hi).le]
    have hpi : 0 < p i := (hD i hi).trans_le (hpD i hi)
    calc
      _ ≤ p i / (p i)^2 := div_le_div_of_nonneg_right (hpD i hi) (sq_nonneg _)
      _ = _ := by field_simp
  rw [sum_eq]
  exact (Finset.sum_mul_sq_le_sq_mul_sq s u v).trans
    (mul_le_mul hu hv (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hu))

/-- Finite law-of-the-unconscious-statistician identity for fibre masses. -/
theorem uniformFiberMass_expectation {Ω A : Type*} [Fintype Ω] [Fintype A]
    [DecidableEq A] (sample : Ω → A) (value : A → ℝ) :
    (∑ a, uniformFiberMass sample a * value a) =
      (∑ n : Ω, value (sample n)) / Fintype.card Ω := by
  unfold uniformFiberMass
  simp only [div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp [ite_mul, eq_comm]

/-- Deterministic projections preserve finite expectations. -/
theorem uniformFiberMass_project {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (sample : Ω → A) (project : A → B) (value : B → ℝ) :
    (∑ a, uniformFiberMass sample a * value (project a)) =
      ∑ b, uniformFiberMass (project ∘ sample) b * value b := by
  rw [uniformFiberMass_expectation, uniformFiberMass_expectation]
  rfl

/-- Deterministic projection at the level of individual finite masses. -/
theorem uniformFiberMass_projection_mass {Ω A B : Type*} [Fintype Ω] [Fintype A]
    [Fintype B] [DecidableEq A] [DecidableEq B] (sample : Ω → A) (project : A → B) (b : B) :
    uniformFiberMass (project ∘ sample) b =
      ∑ a, if project a = b then uniformFiberMass sample a else 0 := by
  have h := uniformFiberMass_project sample project (fun b' => if b' = b then 1 else 0)
  simpa [mul_ite] using h.symm

theorem uniformFiberMass_le_projection {Ω A B : Type*} [Fintype Ω] [Fintype A]
    [Fintype B] [DecidableEq A] [DecidableEq B] (sample : Ω → A) (project : A → B) (a : A) :
    uniformFiberMass sample a ≤ uniformFiberMass (project ∘ sample) (project a) := by
  rw [uniformFiberMass_projection_mass]
  have h := Finset.single_le_sum
      (f := fun a' => if project a' = project a then uniformFiberMass sample a' else 0)
      (fun x (_ : x ∈ Finset.univ) => by
        split
        · exact uniformFiberMass_nonneg sample x
        · exact le_rfl)
      (Finset.mem_univ a)
  simpa using h

/-- Conditional mutual information written in symmetric entropy form. -/
noncomputable def finiteConditionalInformation {Ω A B C : Type*} [Fintype Ω]
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : Ω → A) (g : Ω → B) (conditioned : Ω → C) : ℝ :=
  finiteConditionalEntropy f conditioned + finiteConditionalEntropy g conditioned -
    finiteConditionalEntropy (fun n => (f n, g n)) conditioned

theorem finiteConditionalInformation_chain {Ω A B C : Type*} [Fintype Ω]
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : Ω → A) (g : Ω → B) (conditioned : Ω → C) :
    finiteConditionalInformation f g conditioned =
      finiteConditionalEntropy f conditioned -
        finiteConditionalEntropy f (fun n => (g n, conditioned n)) := by
  have hassoc := finiteShannon_comp_target (Equiv.prodAssoc A B C)
    (fun n => ((f n, g n), conditioned n))
  change finiteShannon (fun n => (f n, (g n, conditioned n))) =
    finiteShannon (fun n => ((f n, g n), conditioned n)) at hassoc
  unfold finiteConditionalInformation finiteConditionalEntropy
  linarith only [hassoc]

/-- One exact normalised entropy-decrement step for a block and its translate. -/
theorem finiteEntropy_stride_split {Ω A B C : Type*} [Fintype Ω]
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : Ω → A) (new : Ω → B) (previous : Ω → C) (sourceShift : Ω ≃ Ω)
    (labelShift : B × C ≃ B × C)
    (hshift : ∀ n, (new (sourceShift n), previous (sourceShift n)) =
      labelShift (new n, previous n)) :
    finiteConditionalEntropy f previous -
      finiteConditionalEntropy (fun n => (f n, (f ∘ sourceShift) n))
        (fun n => (new n, previous n)) / 2 =
      finiteConditionalInformation f new previous +
        finiteConditionalInformation f (f ∘ sourceShift) (fun n => (new n, previous n)) / 2 := by
  rw [finiteConditionalInformation_chain f new previous]
  have htranslated := finiteConditionalEntropy_stride f (fun n => (new n, previous n))
    sourceShift labelShift hshift
  unfold finiteConditionalInformation
  linarith only [htranslated]

/-- An exact uniform law on two relatively prime CRT coordinates. -/
theorem finiteCRT_pair_uniform {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (x : ZMod m) (y : ZMod n) :
    uniformFiberMass (ZMod.chineseRemainder h).toEquiv (x, y) =
      (1 / (m : ℝ)) * (1 / (n : ℝ)) := by
  classical
  calc
    _ = uniformFiberMass id (x, y) :=
      uniformFiberMass_comp_source (ZMod.chineseRemainder h).toEquiv id (x, y)
    _ = _ := by
      simp [uniformFiberMass, Fintype.card_prod, ZMod.card, mul_comm]

/-- A stride-`a` symbol block in a cyclic model. -/
def finiteStrideBlock {M : ℕ} {A : Type*} (symbol : ZMod M → A) (a L : ℕ)
    (n : ZMod M) (j : Fin L) : A :=
  symbol (n + (a * j.val : ℕ))

theorem finiteStrideBlock_left {M : ℕ} {A : Type*} (symbol : ZMod M → A)
    (a L : ℕ) (n : ZMod M) (j : Fin L) :
    finiteStrideBlock symbol a (L + L) n (Fin.castAdd L j) =
      finiteStrideBlock symbol a L n j := rfl

theorem finiteStrideBlock_right {M : ℕ} {A : Type*} (symbol : ZMod M → A)
    (a L : ℕ) (n : ZMod M) (j : Fin L) :
    finiteStrideBlock symbol a (L + L) n (Fin.natAdd L j) =
      finiteStrideBlock symbol a L (n + (a * L : ℕ)) j := by
  simp [finiteStrideBlock, Nat.mul_add, Nat.cast_add, add_assoc, add_comm]

private theorem finiteEntropy_pair_margin {Ω A B : Type*} [Fintype Ω] [Fintype A]
    [Fintype B] [DecidableEq A] [DecidableEq B] (f : Ω → A) (g : Ω → B) (b : B) :
    (∑ a, uniformFiberMass (fun n => (f n, g n)) (a, b)) = uniformFiberMass g b := by
  have h := uniformFiberMass_projection_mass (fun n => (f n, g n)) Prod.snd b
  simp only [Fintype.sum_prod_type] at h
  rw [Finset.sum_comm] at h
  have hfiber (y : B) :
      (∑ x : A, if y = b then uniformFiberMass (fun n => (f n, g n)) (x, y) else 0) =
        if y = b then ∑ x : A, uniformFiberMass (fun n => (f n, g n)) (x, y) else 0 := by
    split <;> simp_all
  simp_rw [hfiber] at h
  simpa [Function.comp_def] using h.symm

/-- The product law that keeps the conditioning marginal and makes the
two other coordinates independent conditionally on its value. -/
noncomputable def finiteConditionalProductMass {Ω A B C : Type*} [Fintype Ω]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : Ω → A) (g : Ω → B) (c : Ω → C) (x : A × B × C) : ℝ :=
  uniformFiberMass (fun n => (f n, c n)) (x.1, x.2.2) *
    uniformFiberMass (fun n => (g n, c n)) x.2 / uniformFiberMass c x.2.2

theorem finiteConditionalProductMass_nonnegative {Ω A B C : Type*} [Fintype Ω]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : Ω → A) (g : Ω → B) (c : Ω → C) (x : A × B × C) :
    0 ≤ finiteConditionalProductMass f g c x := by
  unfold finiteConditionalProductMass
  exact div_nonneg (mul_nonneg (uniformFiberMass_nonneg _ _) (uniformFiberMass_nonneg _ _))
    (uniformFiberMass_nonneg _ _)

theorem finiteConditionalProductMass_sum_one {Ω A B C : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : Ω → A) (g : Ω → B) (c : Ω → C) :
    ∑ x, finiteConditionalProductMass f g c x = 1 := by
  have hfub (z : C) :
      (∑ a : A, ∑ b : B, finiteConditionalProductMass f g c (a, b, z)) =
        uniformFiberMass c z := by
    unfold finiteConditionalProductMass
    dsimp only
    simp only [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [finiteEntropy_pair_margin f c z, finiteEntropy_pair_margin g c z]
    by_cases hz : uniformFiberMass c z = 0
    · simp [hz]
    · field_simp
  calc
    _ = ∑ a : A, ∑ b : B, ∑ z : C, finiteConditionalProductMass f g c (a, b, z) := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ a : A, ∑ z : C, ∑ b : B, finiteConditionalProductMass f g c (a, b, z) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ z : C, ∑ a : A, ∑ b : B, finiteConditionalProductMass f g c (a, b, z) :=
      Finset.sum_comm
    _ = _ := by simp only [hfub, uniformFiberMass_sum_one]

theorem finiteConditionalProductMass_pos_of_joint {Ω A B C : Type*} [Fintype Ω]
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : Ω → A) (g : Ω → B) (c : Ω → C) (x : A × B × C)
    (hjoint : 0 < uniformFiberMass (fun n => (f n, g n, c n)) x) :
    0 < finiteConditionalProductMass f g c x := by
  let sample : Ω → A × B × C := fun n => (f n, g n, c n)
  exact div_pos (mul_pos
    (hjoint.trans_le (uniformFiberMass_le_projection sample (fun y => (y.1, y.2.2)) x))
    (hjoint.trans_le (uniformFiberMass_le_projection sample Prod.snd x)))
    (hjoint.trans_le (uniformFiberMass_le_projection sample (fun y => y.2.2) x))

private theorem finiteEntropy_log_factorization {joint first second marginal : ℝ}
    (h : 0 < joint → 0 < first ∧ 0 < second ∧ 0 < marginal)
    (hjoint : 0 ≤ joint) :
    joint * Real.log (joint / (first * second / marginal)) =
      joint * Real.log joint - joint * Real.log first -
        joint * Real.log second + joint * Real.log marginal := by
  by_cases hzero : joint = 0
  · simp [hzero]
  have hj : 0 < joint := lt_of_le_of_ne hjoint (Ne.symm hzero)
  obtain ⟨hf, hs, hm⟩ := h hj
  rw [Real.log_div hj.ne' (div_pos (mul_pos hf hs) hm).ne',
    Real.log_div (mul_pos hf hs).ne' hm.ne', Real.log_mul hf.ne' hs.ne']
  ring

/-- Conditional mutual information is the KL divergence from the corresponding
conditionally independent law. -/
theorem finiteConditionalInformation_eq_relativeEntropy {Ω A B C : Type*} [Fintype Ω]
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : Ω → A) (g : Ω → B) (c : Ω → C) :
    finiteConditionalInformation f g c = finiteRelativeEntropy Finset.univ
      (uniformFiberMass (fun n => (f n, g n, c n))) (finiteConditionalProductMass f g c) := by
  let joint : Ω → A × B × C := fun n => (f n, g n, c n)
  let p := uniformFiberMass joint
  let first : A × B × C → A × C := fun x => (x.1, x.2.2)
  let second : A × B × C → B × C := Prod.snd
  let last : A × B × C → C := fun x => x.2.2
  let r := uniformFiberMass (first ∘ joint)
  let s := uniformFiberMass (second ∘ joint)
  let t := uniformFiberMass (last ∘ joint)
  have hpoint (x : A × B × C) :
      p x * Real.log (p x / finiteConditionalProductMass f g c x) =
        p x * Real.log (p x) - p x * Real.log (r (first x)) -
          p x * Real.log (s (second x)) + p x * Real.log (t (last x)) :=
    finiteEntropy_log_factorization
      (fun hp => ⟨hp.trans_le (uniformFiberMass_le_projection joint first x),
        hp.trans_le (uniformFiberMass_le_projection joint second x),
        hp.trans_le (uniformFiberMass_le_projection joint last x)⟩)
      (uniformFiberMass_nonneg joint x)
  change _ = finiteRelativeEntropy Finset.univ p _
  rw [finiteRelativeEntropy, Finset.sum_congr rfl (fun x _ => hpoint x),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  change _ = (∑ x, p x * Real.log (p x)) -
    (∑ x, uniformFiberMass joint x * (fun a => Real.log (r a)) (first x)) -
    (∑ x, uniformFiberMass joint x * (fun a => Real.log (s a)) (second x)) +
    (∑ x, uniformFiberMass joint x * (fun a => Real.log (t a)) (last x))
  rw [uniformFiberMass_project joint first (fun x => Real.log (r x)),
    uniformFiberMass_project joint second (fun x => Real.log (s x)),
    uniformFiberMass_project joint last (fun x => Real.log (t x))]
  have hassoc := finiteShannon_comp_target (Equiv.prodAssoc A B C)
    (fun n => ((f n, g n), c n))
  change finiteShannon joint = finiteShannon (fun n => ((f n, g n), c n)) at hassoc
  unfold finiteConditionalInformation finiteConditionalEntropy
  rw [← hassoc]
  change finiteShannon (first ∘ joint) - finiteShannon (last ∘ joint) +
      (finiteShannon (second ∘ joint) - finiteShannon (last ∘ joint)) -
      (finiteShannon joint - finiteShannon (last ∘ joint)) = _
  simp only [finiteShannon, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  dsimp only [p, r, s, t]
  ring

theorem finiteConditionalInformation_nonnegative {Ω A B C : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : Ω → A) (g : Ω → B) (c : Ω → C) :
    0 ≤ finiteConditionalInformation f g c := by
  rw [finiteConditionalInformation_eq_relativeEntropy]
  exact (Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans
    (finiteHellinger_le_relativeEntropy Finset.univ _ _
      (fun x _ => uniformFiberMass_nonneg _ x)
      (fun x _ => finiteConditionalProductMass_nonnegative f g c x)
      (fun x _ => finiteConditionalProductMass_pos_of_joint f g c x)
      ((uniformFiberMass_sum_one _).trans (finiteConditionalProductMass_sum_one f g c).symm))

/-- Conditional Pinsker for the genuine joint and conditionally independent laws. -/
theorem finiteConditionalPinsker {Ω A B C : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : Ω → A) (g : Ω → B) (c : Ω → C) (observable : A × B × C → ℝ)
    {bound : ℝ} (hbound : ∀ x, |observable x| ≤ bound) :
    (∑ x, (uniformFiberMass (fun n => (f n, g n, c n)) x -
      finiteConditionalProductMass f g c x) * observable x) ^ 2 ≤
        4 * bound ^ 2 * finiteConditionalInformation f g c := by
  rw [finiteConditionalInformation_eq_relativeEntropy]
  exact finitePinsker_boundedObservable Finset.univ _ _ _
    (fun x _ => uniformFiberMass_nonneg _ x)
    (fun x _ => finiteConditionalProductMass_nonnegative f g c x)
    (fun x _ => finiteConditionalProductMass_pos_of_joint f g c x)
    (uniformFiberMass_sum_one _) (finiteConditionalProductMass_sum_one f g c)
    (fun x _ => hbound x)

/-- Relabel the conditioning variable by a fibre bijection. -/
theorem finiteConditionalEntropy_relabel {Ω A B C : Type*} [Fintype Ω]
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : Ω → A) (g : Ω → B) (e : B ≃ C) :
    finiteConditionalEntropy f (e ∘ g) = finiteConditionalEntropy f g := by
  have h := finiteShannon_comp_target (Equiv.prodCongr (Equiv.refl A) e)
    (fun n => (f n, g n))
  change finiteShannon (fun n => (f n, (e ∘ g) n)) =
    finiteShannon (fun n => (f n, g n)) at h
  unfold finiteConditionalEntropy
  rw [h, finiteShannon_comp_target]

theorem finiteConditionalInformation_symm {Ω A B C : Type*} [Fintype Ω]
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : Ω → A) (g : Ω → B) (c : Ω → C) :
    finiteConditionalInformation f g c = finiteConditionalInformation g f c := by
  have h := finiteShannon_comp_target
    (Equiv.prodCongr (Equiv.prodComm A B) (Equiv.refl C))
    (fun n => ((f n, g n), c n))
  change finiteShannon (fun n => ((g n, f n), c n)) =
    finiteShannon (fun n => ((f n, g n), c n)) at h
  unfold finiteConditionalInformation finiteConditionalEntropy
  linarith only [h]

theorem finiteConditionalInformation_relabel_right {Ω A B C D : Type*} [Fintype Ω]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (f : Ω → A) (g : Ω → B) (c : Ω → C) (e : B ≃ D) :
    finiteConditionalInformation f (e ∘ g) c = finiteConditionalInformation f g c := by
  simp only [finiteConditionalInformation_chain]
  have h := finiteConditionalEntropy_relabel f (fun n => (g n, c n))
    (Equiv.prodCongr e (Equiv.refl C))
  change finiteConditionalEntropy f (fun n => ((e ∘ g) n, c n)) =
    finiteConditionalEntropy f (fun n => (g n, c n)) at h
  rw [h]

theorem finiteConditionalInformation_pair_chain {Ω A B C D : Type*} [Fintype Ω]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (f : Ω → A) (g₁ : Ω → B) (g₂ : Ω → C) (c : Ω → D) :
    finiteConditionalInformation f (fun n => (g₁ n, g₂ n)) c =
      finiteConditionalInformation f g₁ c +
        finiteConditionalInformation f g₂ (fun n => (g₁ n, c n)) := by
  simp only [finiteConditionalInformation_chain]
  have h := finiteConditionalEntropy_relabel f (fun n => ((g₁ n, g₂ n), c n))
    ((Equiv.prodCongr (Equiv.prodComm B C) (Equiv.refl D)).trans (Equiv.prodAssoc C B D))
  change finiteConditionalEntropy f (fun n => (g₂ n, g₁ n, c n)) =
    finiteConditionalEntropy f (fun n => ((g₁ n, g₂ n), c n)) at h
  linarith only [h]

/-- The conditional information of a pair dominates the sum of its coordinates
when the two coordinate laws are conditionally independent. -/
theorem finiteConditionalInformation_pair_budget {Ω A B C D : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (f : Ω → A) (g₁ : Ω → B) (g₂ : Ω → C) (c : Ω → D)
    (hfree : finiteConditionalInformation g₂ g₁ c = 0) :
    finiteConditionalInformation f g₁ c + finiteConditionalInformation f g₂ c ≤
      finiteConditionalInformation f (fun n => (g₁ n, g₂ n)) c := by
  have hswap := finiteConditionalInformation_relabel_right g₂
    (fun n => (f n, g₁ n)) c (Equiv.prodComm A B)
  change finiteConditionalInformation g₂ (fun n => (g₁ n, f n)) c =
    finiteConditionalInformation g₂ (fun n => (f n, g₁ n)) c at hswap
  rw [finiteConditionalInformation_pair_chain g₂ g₁ f c,
    finiteConditionalInformation_pair_chain g₂ f g₁ c, hfree,
    finiteConditionalInformation_symm g₂ f c,
    finiteConditionalInformation_symm g₂ f (fun n => (g₁ n, c n))] at hswap
  rw [finiteConditionalInformation_pair_chain]
  have hpositive := finiteConditionalInformation_nonnegative g₂ g₁ (fun n => (f n, c n))
  linarith only [hswap, hpositive]

/-- A direct probabilistic sufficient condition for zero conditional information. -/
theorem finiteConditionalInformation_zero_of_productLaw {Ω A B C : Type*} [Fintype Ω]
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : Ω → A) (g : Ω → B) (c : Ω → C)
    (hlaw : uniformFiberMass (fun n => (f n, g n, c n)) =
      finiteConditionalProductMass f g c) :
    finiteConditionalInformation f g c = 0 := by
  rw [finiteConditionalInformation_eq_relativeEntropy, hlaw]
  unfold finiteRelativeEntropy
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : finiteConditionalProductMass f g c x = 0
  · simp [hx]
  · simp [div_self hx]

end FiniteEntropyCRT
end FareyGoldbach.QuantitativeOddChowlaScales

namespace FareyGoldbach.QuantitativeOddChowlaScales
open scoped BigOperators
open Finset MeasureTheory Filter

section RoughMoments

noncomputable def cramerWeight (W v : ℕ) : ℝ :=
  if W.Coprime v then (W : ℝ) / W.totient else 0

theorem cramerWeight_nonneg (W v : ℕ) : 0 ≤ cramerWeight W v := by
  unfold cramerWeight
  split <;> positivity

theorem cramerWeight_period (W v : ℕ) : cramerWeight W (v + W) = cramerWeight W v := by
  simp only [cramerWeight, Nat.coprime_add_self_right]

theorem cramerWeight_mul {W p : ℕ} (hp : W.Coprime p) (v : ℕ) :
    cramerWeight W (p * v) = cramerWeight W v := by
  by_cases hv : W.Coprime v
  · have hm : W.Coprime (p*v) := Nat.coprime_mul_iff_right.mpr ⟨hp, hv⟩
    simp only [cramerWeight, ite_eq_left hm, ite_eq_left hv]
  · have hm : ¬W.Coprime (p*v) := fun hm => hv (Nat.coprime_mul_iff_right.mp hm).2
    simp only [cramerWeight, ite_eq_right hm, ite_eq_right hv]

theorem cramerWeight_sum_period {W : ℕ} (hW : 0 < W) :
    ∑ v ∈ range W, cramerWeight W v = (W : ℝ) := by
  simp only [cramerWeight, ← Finset.sum_filter, Finset.sum_const,
    ← Nat.totient_eq_card_coprime, nsmul_eq_mul]
  have h : (W.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hW).ne'
  field_simp

private theorem cramerWeight_shift_periods (W q v : ℕ) :
    cramerWeight W (v + W * q) = cramerWeight W v := by
  induction q with
  | zero => simp
  | succ q ih => simpa only [Nat.mul_succ, ← Nat.add_assoc, cramerWeight_period] using ih

private theorem cramerWeight_sum_periods {W : ℕ} (hW : 0 < W) (q : ℕ) :
    ∑ v ∈ range (W * q), cramerWeight W v = (W * q : ℕ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp only [Nat.add_comm (W * q), cramerWeight_shift_periods, cramerWeight_sum_period hW,
      Nat.cast_add]
    exact add_comm _ _

theorem cramerWeight_prefix_error {W : ℕ} (hW : 0 < W) (N : ℕ) :
    |(∑ v ∈ range N, cramerWeight W v) - (N : ℝ)| ≤ W := by
  have hrem : N % W < W := Nat.mod_lt _ hW
  have hsplit : W * (N / W) + N % W = N := by
    simpa only [Nat.add_comm] using Nat.mod_add_div N W
  have hEq : (∑ v ∈ range N, cramerWeight W v) =
      (W * (N / W) : ℕ) + ∑ v ∈ range (N % W), cramerWeight W v := by
    calc
      _ = ∑ v ∈ range (W * (N/W) + N % W), cramerWeight W v := by rw [hsplit]
      _ = _ := by
        rw [Finset.sum_range_add, cramerWeight_sum_periods hW]
        simp only [Nat.add_comm (W * (N/W)), cramerWeight_shift_periods]
  have hl : 0 ≤ ∑ v ∈ range (N % W), cramerWeight W v :=
    sum_nonneg fun v _ => cramerWeight_nonneg W v
  have hu : ∑ v ∈ range (N % W), cramerWeight W v ≤ (W : ℝ) := by
    rw [← cramerWeight_sum_period hW]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hrem.le)
      fun v _ _ => cramerWeight_nonneg W v
  have hc : (W * (N / W) : ℕ) + ((N % W : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast hsplit
  have hm : ((N % W : ℕ) : ℝ) ≤ (W : ℝ) := by exact_mod_cast hrem.le
  rw [hEq, abs_le]
  constructor <;> linarith

theorem cramerWeight_interval_error {W : ℕ} (hW : 0 < W) (a N : ℕ) :
    |(∑ v ∈ range N, cramerWeight W (a + v)) - (N : ℝ)| ≤ 2 * W := by
  have hEq : (∑ v ∈ range N, cramerWeight W (a+v)) - (N : ℝ) =
      ((∑ v ∈ range (a+N), cramerWeight W v) - ((a+N : ℕ) : ℝ)) -
        ((∑ v ∈ range a, cramerWeight W v) - (a : ℝ)) := by
    rw [Finset.sum_range_add]
    push_cast
    ring
  rw [hEq]
  have htotal := cramerWeight_prefix_error hW (a+N)
  have hstart := cramerWeight_prefix_error hW a
  exact (abs_sub _ _).trans (by linarith)

theorem cramerWeight_reciprocal_log_error {W a : ℕ} (hW : 0 < W) (ha : 1 < a) (N : ℕ) :
    |(∑ i ∈ range N, (1 / (((a : ℝ) + i) * Real.log ((a : ℝ) + i))) *
          cramerWeight W (a+i)) -
        ∑ i ∈ range N, 1 / (((a : ℝ) + i) * Real.log ((a : ℝ) + i))|
      ≤ (1 / ((a : ℝ) * Real.log a)) * (2 * W) := by
  have hn (j : ℕ) (_ : j ≤ N) :
      |∑ i ∈ range j, (cramerWeight W (a+i) - 1)| ≤ 2 * (W : ℝ) := by
    rw [Finset.sum_sub_distrib]
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, card_range] using
      cramerWeight_interval_error hW a j
  simpa only [mul_sub, mul_one, Finset.sum_sub_distrib] using
    abs_reciprocal_log_weighted_sum_le (fun i => cramerWeight W (a+i) - 1) ha N hn

theorem rough_change_variable (W : ℕ) {p : ℕ} (hp : 0 < p) (hWp : W.Coprime p)
    (I : Finset ℕ) (g : ℕ → ℝ) :
    (∑ v ∈ I.image (fun d => p * d), cramerWeight W v * g v) =
      ∑ d ∈ I, cramerWeight W d * g (p * d) := by
  rw [Finset.sum_image]
  · exact Finset.sum_congr rfl fun d _ => by rw [cramerWeight_mul hWp]
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hp hab

theorem rough_endpoint_log_mass {H p : ℝ} (hp : 0 < p) (hH : p < H)
    (hH1 : 1 < H) :
    Real.log (Real.log H) - Real.log (Real.log (H / p)) =
      -Real.log (1 - Real.log p / Real.log H) := by
  have hH0 : 0 < H := lt_trans hp hH
  have hlog : 0 < Real.log H := Real.log_pos hH1
  have hpos : 0 < Real.log (H/p) := Real.log_pos ((lt_div_iff₀ hp).2 (by simpa using hH))
  have hratio : 1 - Real.log p / Real.log H = Real.log (H/p) / Real.log H := by
    rw [Real.log_div hH0.ne' hp.ne']
    field_simp
  rw [hratio, Real.log_div hpos.ne' hlog.ne']
  ring

theorem rough_endpoint_log_le {x : ℝ} (hx : 0 ≤ x) (hsmall : x ≤ 1/2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have hp : 0 < 1-x := by linarith
  rw [← Real.log_inv]
  apply (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)).trans
  apply (sub_le_iff_le_add).2
  rw [inv_eq_one_div, div_le_iff₀ hp]
  nlinarith [mul_nonneg hx (show 0 ≤ 1 - 2*x by linarith)]

noncomputable def roughExpectation (V : Finset ℕ) (w h : ℕ → ℝ) : ℝ :=
  ∑ v ∈ V, w v * h v
noncomputable def roughIndicator (p v : ℕ) : ℝ := if p ∣ v then 1 else 0
noncomputable def roughDivisorFrequency (P : Finset ℕ) (S : ℝ) (v : ℕ) : ℝ :=
  S⁻¹ * ∑ p ∈ P, roughIndicator p v

theorem roughIndicator_self (p v : ℕ) :
    roughIndicator p v * roughIndicator p v = roughIndicator p v := by
  unfold roughIndicator
  split <;> norm_num

theorem roughIndicator_pair {p q : ℕ} (hp : p.Coprime q) (v : ℕ) :
    roughIndicator p v * roughIndicator q v = roughIndicator (p * q) v := by
  have hh : p * q ∣ v ↔ p ∣ v ∧ q ∣ v :=
    ⟨fun h => ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩,
      fun h => hp.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [roughIndicator, hh]
  by_cases h₁ : p ∣ v <;> by_cases h₂ : q ∣ v <;> simp [h₁, h₂]

theorem rough_mean_expansion (V P : Finset ℕ) (w : ℕ → ℝ) (S : ℝ) :
    roughExpectation V w (roughDivisorFrequency P S) =
      S⁻¹ * ∑ p ∈ P, roughExpectation V w (roughIndicator p) := by
  unfold roughExpectation roughDivisorFrequency
  conv_lhs =>
    arg 2
    intro v
    rw [← mul_assoc, mul_comm (w v) S⁻¹, mul_assoc, Finset.mul_sum]
  rw [← Finset.mul_sum, Finset.sum_comm]

theorem rough_second_moment_expansion (V P : Finset ℕ) (w : ℕ → ℝ) (S : ℝ) :
    roughExpectation V w (fun v => roughDivisorFrequency P S v ^ 2) =
      (S⁻¹)^2 * ∑ p ∈ P, ∑ q ∈ P,
        roughExpectation V w (fun v => roughIndicator p v * roughIndicator q v) := by
  unfold roughExpectation roughDivisorFrequency
  have hSq (v : ℕ) : w v * (S⁻¹ * ∑ p ∈ P, roughIndicator p v)^2 =
      (S⁻¹)^2 * ∑ p ∈ P, ∑ q ∈ P, w v * (roughIndicator p v * roughIndicator q v) := by
    rw [mul_pow, pow_two (∑ p ∈ P, roughIndicator p v), Finset.sum_mul_sum]
    simp only [Finset.mul_sum, mul_left_comm (w v)]
  simp_rw [hSq]
  rw [← Finset.mul_sum]
  congr 1
  calc
    (∑ v ∈ V, ∑ p ∈ P, ∑ q ∈ P, w v * (roughIndicator p v * roughIndicator q v)) =
        ∑ p ∈ P, ∑ v ∈ V, ∑ q ∈ P, w v * (roughIndicator p v * roughIndicator q v) :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem rough_mean_error (V P : Finset ℕ) (w r : ℕ → ℝ) {η S : ℝ}
    (hS : 0 < S) (hSum : ∑ p ∈ P, r p = S)
    (h : ∀ p ∈ P, |roughExpectation V w (roughIndicator p) - r p| ≤ η) :
    |roughExpectation V w (roughDivisorFrequency P S) - 1| ≤ P.card * η / S := by
  rw [rough_mean_expansion]
  have hOne : S⁻¹ * (∑ p ∈ P, r p) = 1 := by rw [hSum, inv_mul_cancel₀ hS.ne']
  rw [← hOne, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  rw [div_eq_inv_mul]
  gcongr
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum h).trans_eq (by simp))

/-- The diagonal pays one reciprocal-prime mass. Each off-diagonal pair pays its probability error. -/
theorem rough_variance_le (V P : Finset ℕ) (w r : ℕ → ℝ) {S η : ℝ}
    (hS : 0 < S) (hw : ∑ v ∈ V, w v = 1) (hSum : ∑ p ∈ P, r p = S)
    (hsingle : ∀ p ∈ P, |roughExpectation V w (roughIndicator p) - r p| ≤ η)
    (hpair : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      |roughExpectation V w (fun v => roughIndicator p v * roughIndicator q v)
        - r p * r q| ≤ η) :
    roughExpectation V w (fun v => (roughDivisorFrequency P S v - 1)^2) ≤
      S⁻¹ + (S⁻¹)^2 * ((P.card : ℝ)^2 * η) + 2 * (P.card * η / S) := by
  have hsecond (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) :
      roughExpectation V w (fun v => roughIndicator p v * roughIndicator q v) ≤
        r p * r q + (if q = p then r p - r p ^ 2 else 0) + η := by
    by_cases he : q = p
    · subst q
      simp only [roughIndicator_self, ite_true]
      linarith [(abs_le.mp (hsingle p hp)).2]
    · rw [ite_eq_right he, add_zero]
      linarith [(abs_le.mp (hpair p hp q hq (Ne.symm he))).2]
  have hsum : (∑ p ∈ P, ∑ q ∈ P,
      roughExpectation V w (fun v => roughIndicator p v * roughIndicator q v)) ≤
        S^2 + S + (P.card : ℝ)^2 * η := by
    calc
      _ ≤ ∑ p ∈ P, ∑ q ∈ P, (r p * r q + (if q = p then r p - r p^2 else 0) + η) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hsecond p hp q hq
      _ = ∑ p ∈ P, (r p * S + (r p - r p^2) + P.card * η) := by
        exact Finset.sum_congr rfl fun p hp => by
          simp [Finset.sum_add_distrib, ← Finset.mul_sum, hSum, hp]
      _ ≤ ∑ p ∈ P, (r p * S + r p + P.card * η) :=
        Finset.sum_le_sum fun p _ => by nlinarith
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hSum]
        simp
        ring
  have h₂ := mul_le_mul_of_nonneg_left hsum (sq_nonneg S⁻¹)
  rw [← rough_second_moment_expansion] at h₂
  have hdec : (S⁻¹)^2 * (S^2 + S + (P.card : ℝ)^2 * η) =
      1 + S⁻¹ + (S⁻¹)^2 * ((P.card : ℝ)^2 * η) := by field_simp
  rw [hdec] at h₂
  have h₁ := (abs_le.mp (rough_mean_error V P w r hS hSum hsingle)).1
  have hx : roughExpectation V w (fun v => (roughDivisorFrequency P S v - 1)^2) =
      roughExpectation V w (fun v => roughDivisorFrequency P S v ^ 2) -
        2 * roughExpectation V w (roughDivisorFrequency P S) + 1 := by
    unfold roughExpectation
    calc
      _ = ∑ v ∈ V, (w v * roughDivisorFrequency P S v ^ 2 -
          2 * (w v * roughDivisorFrequency P S v) + w v) :=
        Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
  rw [hx]
  linarith

end RoughMoments
end FareyGoldbach.QuantitativeOddChowlaScales

namespace FareyGoldbach.QuantitativeOddChowlaScales
open scoped BigOperators
open Finset MeasureTheory Filter

section ParametersAndMain

noncomputable def windowDecayExponent (γ : ℝ) : ℝ := min (1 / 2) γ

theorem windowDecayExponent_pos {γ : ℝ} (hγ : 0 < γ) :
    0 < windowDecayExponent γ :=
  lt_min (by norm_num) hγ

theorem windowDecayExponent_absorbs {L γ : ℝ} (hL : 1 ≤ L) :
    L ^ (-(1 / 2 : ℝ)) + L ^ (-γ) ≤ 2 * L ^ (-windowDecayExponent γ) := by
  have hhalf : -(1 / 2 : ℝ) ≤ -windowDecayExponent γ := neg_le_neg (min_le_left _ _)
  have hγ : -γ ≤ -windowDecayExponent γ := neg_le_neg (min_le_right _ _)
  rw [two_mul]
  exact add_le_add (Real.rpow_le_rpow_of_exponent_le hL hhalf)
    (Real.rpow_le_rpow_of_exponent_le hL hγ)

noncomputable def cutH₁ (L : ℝ) : ℝ := Real.exp (Real.exp (L / 8))
noncomputable def cutH₂ (L : ℝ) : ℝ := Real.exp (Real.exp (L / 4))
noncomputable def cutH₃ (L : ℝ) : ℝ := Real.exp (Real.exp (L / 2))
noncomputable def cutH₄ (L : ℝ) : ℝ := Real.exp (Real.exp L / 10)

theorem scale_endpoint_order {L : ℝ} (hL : 0 < L) (hl : 10 < Real.exp (L/2)) :
    cutH₁ L < cutH₂ L ∧ cutH₂ L < cutH₃ L ∧ cutH₃ L < cutH₄ L := by
  refine ⟨Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (by linarith)), ?_⟩
  refine ⟨Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (by linarith)), ?_⟩
  have hx : Real.exp L = Real.exp (L/2) * Real.exp (L/2) := by
    rw [← Real.exp_add, show L / 2 + L / 2 = L by ring]
  unfold cutH₃ cutH₄
  rw [Real.exp_lt_exp, lt_div_iff₀ (by norm_num : (0 : ℝ) < 10), hx]
  nlinarith [mul_pos (Real.exp_pos (L/2)) (sub_pos.mpr hl)]

theorem endpoint_loglog_first_mass (L : ℝ) :
    Real.log (Real.log (cutH₂ L)) - Real.log (Real.log (cutH₁ L)) = L / 8 := by
  simp only [cutH₂, cutH₁, Real.log_exp]
  ring

theorem endpoint_loglog_second_mass (L : ℝ) :
    Real.log (Real.log (cutH₄ L)) - Real.log (Real.log (cutH₃ L)) = L / 2 - Real.log 10 := by
  rw [cutH₄, cutH₃, Real.log_exp, Real.log_exp,
    Real.log_div (Real.exp_pos L).ne' (by norm_num : (10 : ℝ) ≠ 0)]
  rw [Real.log_exp, Real.log_exp]
  ring

theorem endpoint_log_ratio (L : ℝ) :
    Real.log (cutH₂ L) / Real.log (cutH₃ L) = Real.exp (-L / 4) := by
  simp only [cutH₂, cutH₃, Real.log_exp, ← Real.exp_sub]
  congr 1
  ring

theorem endpoint_stride_budget {L a : ℝ} (ha0 : 0 < a) (ha : a ≤ cutH₂ L) :
    Real.log (a * cutH₄ L) ≤ Real.exp (L / 4) + Real.exp L / 10 := by
  have hx := Real.log_le_log ha0 ha
  have h₄ : 0 < cutH₄ L := Real.exp_pos _
  rw [Real.log_mul ha0.ne' h₄.ne', cutH₄, Real.log_exp]
  rw [cutH₂, Real.log_exp] at hx
  linarith

/-- The prime-uniformity statement uses the real cube ratio for the zero extension. -/
noncomputable def intervalPrimeGowers (k N Q : ℕ) [NeZero Q] (s : ℕ → ℝ) : ℝ :=
  let trunc (u : ℕ → ℝ) (v : ZMod Q) := if 1 ≤ v.val ∧ v.val ≤ N then u v.val else 0
  ((max 0 (localGowersCubeMoment k (trunc s))) /
    localGowersCubeMoment k (trunc fun _ => 1)) ^ ((2 : ℝ) ^ k)⁻¹

noncomputable def cramerPeriod (w : ℝ) : ℕ :=
  ∏ p ∈ (range (⌊w⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < w), p

/-- External input interface for Tao–Teräväinen, JEMS 2025, Theorem 1.4. -/
def JEMSPrimeUniformity (k : ℕ) (γ : ℝ) : Prop :=
  0 < γ ∧ ∃ C : ℝ, 0 < C ∧ ∀ (N Q : ℕ) [NeZero Q] (w : ℝ),
    16 ≤ N → 2 * N < Q → Q.Prime → 2 ≤ w → w ≤ Real.exp ((Real.log N) ^ (1/10 : ℝ)) →
      intervalPrimeGowers k N Q (fun n =>
        ArithmeticFunction.vonMangoldt n - cramerWeight (cramerPeriod w) n)
        ≤ C * ((Real.log (Real.log N)) ^ (-γ) + w ^ (-γ))

noncomputable def primePrefix (x : ℝ) : Finset ℕ :=
  (range (⌊x⌋₊+1)).filter Nat.Prime

/-- External classical prime estimates used in the quantitative argument. -/
def ClassicalMertensEstimate : Prop :=
  ∃ M C : ℝ, 0 < C ∧ ∀ y : ℝ, 3 ≤ y →
    |(∑ p ∈ primePrefix y, (p : ℝ)⁻¹) - (Real.log (Real.log y) + M)| ≤ C / Real.log y

def ClassicalChebyshevEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
    (∑ n ∈ range (N+1), ArithmeticFunction.vonMangoldt n) ≤ C * N

theorem reciprocal_prime_window_error (h : ClassicalMertensEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 3 ≤ a → a ≤ b →
      |(∑ p ∈ primePrefix b \ primePrefix a, (p : ℝ)⁻¹) -
        (Real.log (Real.log b) - Real.log (Real.log a))|
        ≤ C / Real.log a + C / Real.log b := by
  obtain ⟨m, C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  intro a b ha hab
  have hsub : primePrefix a ⊆ primePrefix b :=
    filter_subset_filter _ (range_mono (Nat.succ_le_succ (Nat.floor_mono hab)))
  rw [Finset.sum_sdiff_eq_sub hsub]
  have heq :
      (∑ p ∈ primePrefix b, (p : ℝ)⁻¹) - (∑ p ∈ primePrefix a, (p : ℝ)⁻¹) -
        (Real.log (Real.log b) - Real.log (Real.log a)) =
      ((∑ p ∈ primePrefix b, (p : ℝ)⁻¹) - (Real.log (Real.log b) + m)) -
        ((∑ p ∈ primePrefix a, (p : ℝ)⁻¹) - (Real.log (Real.log a) + m)) := by ring
  rw [heq]
  exact (abs_sub _ _).trans (by linarith [h a ha, h b (ha.trans hab)])

noncomputable def normalizedWindowL1 (F : ℝ → ℝ) (T R : ℝ) : ℝ :=
  (∫ t in T..T+R, |F t|) / R

/-- Closing estimate given numerical bounds for both signed defects and the weight comparison. -/
theorem quantitative_window_of_estimated_defects {F A B : ℝ → ℝ} {T R L γ K : ℝ}
    (hR : 0 < R) (hL : 1 ≤ L) (hK : 0 ≤ K)
    (hF : IntervalIntegrable F volume T (T+R)) (hA : IntervalIntegrable A volume T (T+R))
    (hB : IntervalIntegrable B volume T (T+R))
    (hsingle : normalizedWindowL1 (fun t => F t + A t) T R ≤ K * L ^ (-(1/2 : ℝ)))
    (hdouble : normalizedWindowL1 (fun t => F t - B t) T R ≤ K * L ^ (-(1/2 : ℝ)))
    (hcompare : normalizedWindowL1 (fun t => B t - A t) T R ≤
      K * (L ^ (-(1/2 : ℝ)) + L ^ (-γ))) :
    normalizedWindowL1 F T R ≤ 2 * K * L ^ (-windowDecayExponent γ) := by
  have h := div_le_div_of_nonneg_right
    (opposite_dilation_integral hR.le hF hA hB) hR.le
  simp only [add_div, mul_div_assoc] at h
  have hhalf := Real.rpow_le_rpow_of_exponent_le hL
    (neg_le_neg (show windowDecayExponent γ ≤ (1/2 : ℝ) from min_le_left _ _))
  have hhalf' := mul_le_mul_of_nonneg_left hhalf hK
  have hsum := mul_le_mul_of_nonneg_left (windowDecayExponent_absorbs (γ := γ) hL) hK
  simp only [normalizedWindowL1] at hsingle hdouble hcompare ⊢
  linarith

end ParametersAndMain

section ArithmeticChowla
open scoped Topology
inductive ChowlaWeight where
  | moebius
  | liouville

noncomputable def chowlaValue (w : ChowlaWeight) (n : ℤ) : ℝ :=
  match w with
  | .moebius => (ArithmeticFunction.moebius n.toNat : ℤ)
  | .liouville => (ArithmeticFunction.liouville n.toNat : ℤ)

theorem chowlaValue_abs_le (w : ChowlaWeight) (n : ℤ) : |chowlaValue w n| ≤ 1 := by
  cases w with
  | moebius =>
    unfold chowlaValue
    rcases ArithmeticFunction.moebius_eq_or n.toNat with h | h | h <;> norm_num [h]
  | liouville =>
    unfold chowlaValue
    by_cases h : n.toNat = 0
    · simp [h]
    · simp [ArithmeticFunction.liouville_apply h, abs_pow]

noncomputable def chowlaSummand {k : ℕ} (w : ChowlaWeight) (h : Fin k → ℤ)
    (a n : ℕ) : ℝ :=
  ∏ i : Fin k, chowlaValue w ((n : ℤ) + (a : ℤ) * h i)

theorem chowlaSummand_abs_le {k : ℕ} (w : ChowlaWeight) (h : Fin k → ℤ) (a n : ℕ) :
    |chowlaSummand w h a n| ≤ 1 := by
  rw [chowlaSummand, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => chowlaValue_abs_le w _)

noncomputable def chowlaCorrelation {k : ℕ} (w : ChowlaWeight) (h : Fin k → ℤ) (X : ℝ) : ℝ :=
  normalizedPartialSum (chowlaSummand w h 1) X

/-- The consequence of qualitative uniform logarithmic-window decay for the arithmetic correlation. -/
theorem full_chowla_iff_one_sided_drift {k : ℕ} (w : ChowlaWeight) (h : Fin k → ℤ)
    (hTT19 : UniformWindowSmall (fun t => chowlaCorrelation w h (Real.exp t))) :
    let C := chowlaCorrelation w h
    let Δ : ℝ → ℝ := fun X => C (2 * X) - C X
    (Tendsto C atTop (𝓝 0) ↔ limsup Δ atTop ≤ 0) ∧
      (Tendsto C atTop (𝓝 0) ↔ 0 ≤ liminf Δ atTop) :=
  normalized_full_scale_drift_iff _ (chowlaSummand_abs_le w h 1) hTT19

/-- Dyadic counting with the explicit triply logarithmic conversion supplied by the window rate.
    The premise is the quantitative bound on the corresponding continuous window. -/
theorem bad_dyadic_scales_count {k : ℕ} (w : ChowlaWeight) (h : Fin k → ℤ) (j₀ J : ℕ)
    {ε K γ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hwin : (∫ x in (j₀ : ℝ) * Real.log 2..(j₀ : ℝ) * Real.log 2 + (J : ℝ) * Real.log 2,
      |chowlaCorrelation w h (Real.exp x)|) ≤
      K * J * (Real.log (Real.log J)) ^ (-windowDecayExponent γ)) :
    (((Finset.range J).filter fun j =>
      ε < |chowlaCorrelation w h (↑((2 : ℕ) ^ (j₀ + j)) : ℝ)|).card : ℝ) ≤
    8 * K * J * (Real.log (Real.log J)) ^ (-windowDecayExponent γ) / ε^2 := by
  let s := (Finset.range J).filter fun j =>
    ε < |chowlaCorrelation w h (↑((2 : ℕ) ^ (j₀ + j)) : ℝ)|
  let r := (Finset.range J).filter fun j =>
    ε < |normalizedPartialSum (chowlaSummand w h 1) (↑((2 : ℕ) ^ (j₀ + j)) : ℝ)|
  have hs : s = r := by
    ext j
    simp [s, r, chowlaCorrelation]
  change (s.card : ℝ) ≤ _
  rw [hs]
  have h0 := dyadic_bad_card_of_window_bound
    (chowlaSummand w h 1) (chowlaSummand_abs_le w h 1) hε hε₁ j₀ J hwin
  change (r.card : ℝ) ≤ _ at h0
  simpa only [mul_assoc] using h0

end ArithmeticChowla
end FareyGoldbach.QuantitativeOddChowlaScales

