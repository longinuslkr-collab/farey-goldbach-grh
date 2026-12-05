import Mathlib

/-!
# The finite core of the Poisson–Dirichlet law for Goldbach complements

The reflected analytic estimates are stated as explicit propositions in the final section.
-/


namespace FareyGoldbach.GoldbachComplementsPD1.Bonferroni

open scoped BigOperators

/-- Elementary symmetric sums of an indexed list. Repeated values count at different positions. -/
def elementary : List ℝ → ℕ → ℝ
  | [], 0 => 1
  | [], _ + 1 => 0
  | _ :: _, 0 => 1
  | x :: xs, k + 1 => elementary xs (k + 1) + x * elementary xs k

/-- The product of local avoidance factors. -/
def avoidanceProduct (xs : List ℝ) : ℝ := (xs.map (fun x => 1 - x)).prod

/-- Inclusion–exclusion retaining exactly k terms, starting from degree zero. -/
def truncate : List ℝ → ℕ → ℝ
  | [], 0 => 0
  | [], _ + 1 => 1
  | _ :: _, 0 => 0
  | x :: xs, k + 1 => truncate xs (k + 1) - x * truncate xs k

/-- The difference between the product and the truncation, with the parity sign removed. -/
def signedRemainder (xs : List ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (avoidanceProduct xs - truncate xs k)

theorem elementary_zero (xs : List ℝ) : elementary xs 0 = 1 := by
  cases xs <;> rfl

theorem truncate_zero (xs : List ℝ) : truncate xs 0 = 0 := by
  cases xs <;> rfl

theorem elementary_nonneg (xs : List ℝ) (h : ∀ x ∈ xs, 0 ≤ x) (k : ℕ) :
    0 ≤ elementary xs k := by
  induction xs generalizing k with
  | nil => cases k <;> simp [elementary]
  | cons x xs ih =>
    have hx : 0 ≤ x := h x (List.mem_cons_self)
    have ht : ∀ y ∈ xs, 0 ≤ y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases k with
    | zero => simp [elementary]
    | succ k =>
      exact add_nonneg (ih ht (k + 1)) (mul_nonneg hx (ih ht k))

private theorem truncate_nil_eq_sum (k : ℕ) :
    truncate [] k = ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * elementary [] i := by
  induction k with
  | zero => simp [truncate]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    cases k <;> simp [truncate, elementary]

private theorem signed_sum_cons (x : ℝ) (xs : List ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * elementary (x :: xs) i) =
    (∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * elementary xs i) -
      x * (∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * elementary xs i) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, one_mul, elementary_zero, add_comm _ (1 : ℝ)]
  rw [Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [elementary, pow_succ]
  ring

theorem truncate_eq_sum (xs : List ℝ) (k : ℕ) :
    truncate xs k = ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * elementary xs i := by
  induction xs generalizing k with
  | nil => exact truncate_nil_eq_sum k
  | cons x xs ih =>
    cases k with
    | zero => simp [truncate]
    | succ k =>
      rw [truncate, signed_sum_cons, ih k, ih (k + 1)]

theorem avoidanceProduct_bounds (xs : List ℝ) (h : ∀ x ∈ xs, x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ avoidanceProduct xs ∧ avoidanceProduct xs ≤ 1 := by
  induction xs with
  | nil => simp [avoidanceProduct]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht : ∀ y ∈ xs, y ∈ Set.Icc (0 : ℝ) 1 :=
      fun y hy => h y (List.mem_cons_of_mem _ hy)
    have ht' := ih ht
    have heq : avoidanceProduct (x :: xs) = (1 - x) * avoidanceProduct xs := rfl
    rw [heq]
    constructor
    · exact mul_nonneg (sub_nonneg.mpr hx.2) ht'.1
    · calc
        (1 - x) * avoidanceProduct xs ≤ (1 - x) * 1 :=
          mul_le_mul_of_nonneg_left ht'.2 (sub_nonneg.mpr hx.2)
        _ ≤ 1 := by simpa using sub_le_self (1 : ℝ) hx.1

private theorem signedRemainder_succ_cons (x : ℝ) (xs : List ℝ) (k : ℕ) :
    signedRemainder (x :: xs) (k + 1) =
      signedRemainder xs (k + 1) + x * signedRemainder xs k := by
  simp only [signedRemainder, avoidanceProduct, List.map_cons, List.prod_cons, truncate, pow_succ]
  ring

theorem signedRemainder_bounds (xs : List ℝ)
    (h : ∀ x ∈ xs, x ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    0 ≤ signedRemainder xs k ∧ signedRemainder xs k ≤ elementary xs k := by
  induction xs generalizing k with
  | nil => cases k <;> simp [signedRemainder, avoidanceProduct, truncate, elementary]
  | cons x xs ih =>
    cases k with
    | zero =>
      simpa [signedRemainder, truncate, elementary] using avoidanceProduct_bounds (x :: xs) h
    | succ k =>
      have hx := h x List.mem_cons_self
      have ht : ∀ y ∈ xs, y ∈ Set.Icc (0 : ℝ) 1 :=
        fun y hy => h y (List.mem_cons_of_mem _ hy)
      have h0 := ih ht k
      have h1 := ih ht (k + 1)
      rw [signedRemainder_succ_cons, elementary]
      exact ⟨add_nonneg h1.1 (mul_nonneg hx.1 h0.1),
        add_le_add h1.2 (mul_le_mul_of_nonneg_left h0.2 hx.1)⟩

theorem odd_truncate_upper (xs : List ℝ) (h : ∀ x ∈ xs, x ∈ Set.Icc (0 : ℝ) 1)
    {k : ℕ} (hk : Odd k) :
    avoidanceProduct xs ≤ truncate xs k ∧
      truncate xs k - avoidanceProduct xs ≤ elementary xs k := by
  have hr := signedRemainder_bounds xs h k
  have hs : signedRemainder xs k = truncate xs k - avoidanceProduct xs := by
    rw [signedRemainder, hk.neg_one_pow]
    ring
  rw [hs] at hr
  exact ⟨sub_nonneg.mp hr.1, hr.2⟩

theorem even_truncate_lower (xs : List ℝ) (h : ∀ x ∈ xs, x ∈ Set.Icc (0 : ℝ) 1)
    {k : ℕ} (hk : Even k) :
    truncate xs k ≤ avoidanceProduct xs ∧
      avoidanceProduct xs - truncate xs k ≤ elementary xs k := by
  have hr := signedRemainder_bounds xs h k
  have hs : signedRemainder xs k = avoidanceProduct xs - truncate xs k := by
    rw [signedRemainder, hk.neg_one_pow, one_mul]
  rw [hs] at hr
  exact ⟨sub_nonneg.mp hr.1, hr.2⟩

/-- At a site shared by two weights both avoidance factors reduce to one. -/
theorem mergedAvoidance (θ φ : ℝ) {I : ℝ} (hI : I = 0 ∨ I = 1) :
    (1 - θ * I) * (1 - φ * I) = 1 - (1 - (1 - θ) * (1 - φ)) * I := by
  rcases hI with hI | hI
  · simp [hI]
  · rw [hI]
    ring

theorem mergedParameter_bounds {θ φ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    1 - (1 - θ) * (1 - φ) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · apply sub_nonneg.mpr
    nlinarith [mul_le_mul (show 1 - θ ≤ 1 by linarith [hθ.1])
      (show 1 - φ ≤ 1 by linarith [hφ.1])
      (show 0 ≤ 1 - φ by linarith [hφ.2]) (show (0 : ℝ) ≤ 1 by norm_num)]
  · exact sub_le_self 1 (mul_nonneg (sub_nonneg.mpr hθ.2) (sub_nonneg.mpr hφ.2))

/-- The avoidance bound for a finite set of labeled sites. -/
theorem finset_truncate_bounds {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (h : ∀ i ∈ s, w i ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} :
    (Odd k → (∏ i ∈ s, (1 - w i)) ≤ truncate (s.toList.map w) k) ∧
    (Even k → truncate (s.toList.map w) k ≤ ∏ i ∈ s, (1 - w i)) := by
  have hw : ∀ x ∈ s.toList.map w, x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact h i (Finset.mem_toList.mp hi)
  have hp : avoidanceProduct (s.toList.map w) = ∏ i ∈ s, (1 - w i) := by
    simp [avoidanceProduct, List.map_map, Function.comp_def]
  rw [← hp]
  exact ⟨fun hk => (odd_truncate_upper _ hw hk).1, fun hk => (even_truncate_lower _ hw hk).1⟩

private theorem one_linear_term_le_pow {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (k : ℕ) :
    s ^ (k + 1) + (k + 1 : ℝ) * x * s ^ k ≤ (s + x) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh : 0 ≤ (k + 1 : ℝ) * x * x * s ^ k := by positivity
    calc
      s ^ (k + 1 + 1) + (↑(k + 1) + 1 : ℝ) * x * s ^ (k + 1) ≤
          (s ^ (k + 1) + (k + 1 : ℝ) * x * s ^ k) * (s + x) := by
        push_cast
        simp only [pow_succ s]
        nlinarith only [hh]
      _ ≤ (s + x) ^ (k + 1) * (s + x) :=
        mul_le_mul_of_nonneg_right ih (add_nonneg hs hx)
      _ = (s + x) ^ (k + 1 + 1) := (pow_succ (s + x) (k + 1)).symm

private theorem sum_nonnegative (xs : List ℝ) (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons]
    exact add_nonneg (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Multiplication by k! converts the unordered elementary symmetric sum to the scale
of the full kth power. The bound discards repeated choices in that full power. -/
theorem factorial_mul_elementary_le (xs : List ℝ) (h : ∀ x ∈ xs, 0 ≤ x) (k : ℕ) :
    (k.factorial : ℝ) * elementary xs k ≤ xs.sum ^ k := by
  induction xs generalizing k with
  | nil => cases k <;> simp [elementary]
  | cons x xs ih =>
    have hx : 0 ≤ x := h x List.mem_cons_self
    have ht : ∀ y ∈ xs, 0 ≤ y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hs : 0 ≤ xs.sum := sum_nonnegative xs ht
    cases k with
    | zero => simp [elementary]
    | succ k =>
      have h0 := ih ht k
      have h1 := ih ht (k + 1)
      calc
        ((k + 1).factorial : ℝ) * elementary (x :: xs) (k + 1) =
            ((k + 1).factorial : ℝ) * elementary xs (k + 1) +
            ((k : ℝ) + 1) * x * ((k.factorial : ℝ) * elementary xs k) := by
          rw [elementary]
          rw [Nat.factorial_succ]
          push_cast
          ring
        _ ≤ xs.sum ^ (k + 1) + (k + 1 : ℝ) * x * xs.sum ^ k :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h0 (by positivity))
        _ ≤ (x :: xs).sum ^ (k + 1) := by
          simpa [add_comm] using one_linear_term_le_pow hs hx k

theorem elementary_le_power_div_factorial
    (xs : List ℝ) (h : ∀ x ∈ xs, 0 ≤ x) (k : ℕ) :
    elementary xs k ≤ xs.sum ^ k / (k.factorial : ℝ) := by
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  exact (le_div_iff₀ hfac).mpr (by simpa [mul_comm] using factorial_mul_elementary_le xs h k)

/-- The selected-list coefficients already include their reciprocal masses. -/
theorem weighted_remainder_bound {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (xs : ι → List ℝ) (S : ℝ) (k : ℕ)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hw : ∀ i ∈ s, ∀ x ∈ xs i, x ∈ Set.Icc (0 : ℝ) 1)
    (hS : ∀ i ∈ s, (xs i).sum ≤ S) :
    0 ≤ ∑ i ∈ s, c i * signedRemainder (xs i) k ∧
    (∑ i ∈ s, c i * signedRemainder (xs i) k) ≤
      (∑ i ∈ s, c i) * (S ^ k / (k.factorial : ℝ)) := by
  constructor
  · exact Finset.sum_nonneg fun i hi =>
      mul_nonneg (hc i hi) (signedRemainder_bounds _ (hw i hi) _).1
  · rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hc i hi)
    have hn : ∀ x ∈ xs i, 0 ≤ x := fun x hx => (hw i hi x hx).1
    calc
      signedRemainder (xs i) k ≤ elementary (xs i) k :=
        (signedRemainder_bounds _ (hw i hi) _).2
      _ ≤ (xs i).sum ^ k / (k.factorial : ℝ) :=
        elementary_le_power_div_factorial _ hn _
      _ ≤ S ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (sum_nonnegative _ hn) (hS i hi) k) (by positivity)

/-- An elementary factorial bound, proved by induction using (1 + 1/k)^k ≤ e. -/
theorem factorial_lower_exp (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  have he : 0 < Real.exp 1 := Real.exp_pos _
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hzero : k = 0
    · subst k
      simpa only [zero_add, Nat.cast_one, Nat.factorial_one, pow_one] using
        (div_le_one he).2 (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1))
    have hk : 0 < (k : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hzero
    have hbase : 1 + (k : ℝ)⁻¹ ≤ Real.exp ((k : ℝ)⁻¹) :=
      by simpa [add_comm] using Real.add_one_le_exp ((k : ℝ)⁻¹)
    have hp : (1 + (k : ℝ)⁻¹) ^ k ≤ Real.exp 1 := by
      calc
        _ ≤ Real.exp ((k : ℝ)⁻¹) ^ k := pow_le_pow_left₀ (by positivity) hbase k
        _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]
          simp [hk.ne']
    have hs :
        (( (k : ℝ) + 1) / Real.exp 1) ^ k ≤
          Real.exp 1 * (((k : ℝ) / Real.exp 1) ^ k) := by
      calc
        _ = (1 + (k : ℝ)⁻¹) ^ k * (((k : ℝ) / Real.exp 1) ^ k) := by
          rw [← mul_pow]
          congr 1
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
    calc
      (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) =
          (((k : ℝ) + 1) / Real.exp 1) ^ k *
          (((k : ℝ) + 1) / Real.exp 1) := by rw [Nat.cast_succ, pow_succ]
      _ ≤ (Real.exp 1 * (((k : ℝ) / Real.exp 1) ^ k)) *
          (((k : ℝ) + 1) / Real.exp 1) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ = ((k : ℝ) + 1) * (((k : ℝ) / Real.exp 1) ^ k) := by
        field_simp
      _ ≤ ((k : ℝ) + 1) * (k.factorial : ℝ) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((k + 1).factorial : ℝ) := by rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]

/-- Log-power decay from the finite positive tail. Rounding the cutoff can only
increase k, so the same estimate holds at every k ≥ κ log L. -/
theorem cutoff_decay (L κ S : ℝ) (k : ℕ)
    (hL : 1 < L) (hκ : Real.exp 1 ≤ κ)
    (hS₀ : 0 ≤ S) (hS : S ≤ Real.log L) (hk : κ * Real.log L ≤ k) :
    S ^ k / (k.factorial : ℝ) ≤ L ^ (-κ * Real.log (κ / Real.exp 1)) := by
  have he : 0 < Real.exp 1 := Real.exp_pos _
  have hκ₀ : 0 < κ := he.trans_le hκ
  have hL₀ : 0 < L := zero_lt_one.trans hL
  have hlog : 0 < Real.log L := Real.log_pos hL
  have hk₀ : (0 : ℝ) < k := (mul_pos hκ₀ hlog).trans_le hk
  have hratio : S / ((k : ℝ) / Real.exp 1) ≤ Real.exp 1 / κ := by
    rw [div_div_eq_mul_div]
    rw [div_le_div_iff₀ hk₀ hκ₀]
    calc
      S * Real.exp 1 * κ = (κ * S) * Real.exp 1 := by ring
      _ ≤ (κ * Real.log L) * Real.exp 1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hκ₀.le) he.le
      _ ≤ Real.exp 1 * k := by
        simpa [mul_comm] using mul_le_mul_of_nonneg_right hk he.le
  have hcutpos : 0 < Real.exp 1 / κ := div_pos he hκ₀
  have hcutle : Real.exp 1 / κ ≤ 1 := (div_le_one hκ₀).mpr hκ
  calc
    S ^ k / (k.factorial : ℝ) ≤ S ^ k / (((k : ℝ) / Real.exp 1) ^ k) :=
      div_le_div_of_nonneg_left (pow_nonneg hS₀ _) (pow_pos (div_pos hk₀ he) _)
        (factorial_lower_exp k)
    _ = (S / ((k : ℝ) / Real.exp 1)) ^ k := by simp only [div_pow]
    _ ≤ (Real.exp 1 / κ) ^ k :=
      pow_le_pow_left₀ (div_nonneg hS₀ (div_nonneg hk₀.le he.le)) hratio k
    _ = (Real.exp 1 / κ) ^ (k : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ (Real.exp 1 / κ) ^ (κ * Real.log L) :=
      Real.rpow_le_rpow_of_exponent_ge hcutpos hcutle hk
    _ = L ^ (-κ * Real.log (κ / Real.exp 1)) := by
      rw [Real.rpow_def_of_pos hcutpos, Real.rpow_def_of_pos hL₀]
      rw [Real.log_div he.ne' hκ₀.ne', Real.log_div hκ₀.ne' he.ne']
      congr 1
      ring

theorem ceiling_cutoff_decay (L κ S : ℝ)
    (hL : 1 < L) (hκ : Real.exp 1 ≤ κ)
    (hS₀ : 0 ≤ S) (hS : S ≤ Real.log L) :
    let k := ⌈κ * Real.log L⌉₊ + 1
    S ^ k / (k.factorial : ℝ) ≤ L ^ (-κ * Real.log (κ / Real.exp 1)) := by
  dsimp only
  apply cutoff_decay L κ S _ hL hκ hS₀ hS
  refine (Nat.le_ceil _).trans ?_
  exact_mod_cast Nat.le_succ (⌈κ * Real.log L⌉₊)

/-- The strict margin available to the CRT summation before rounding. -/
theorem compatible_exponents {a β c₀ : ℝ} (_hc₀ : 0 < c₀) (hc : c₀ < min a (1 - β)) :
    c₀ < a ∧ β + c₀ < 1 := by
  exact ⟨lt_of_lt_of_le hc (min_le_left _ _), by linarith [lt_of_lt_of_le hc (min_le_right _ _)]⟩

theorem rounding_margin {a β c₀ ε : ℝ} (hc₀ : 0 < c₀)
    (hc : c₀ < min a (1 - β)) (hε : ε ≤ (1 - (β + c₀)) / 2) :
    β + c₀ + ε < 1 := by
  linarith [(compatible_exponents hc₀ hc).2]

/-- Both the corrected and the original radius are tested over exact rationals. -/
theorem halfPlane_radius :
    (15 / 16 : ℚ) - 1 / 64 = 59 / 64 ∧ (11 / 12 : ℚ) < 59 / 64 ∧
    (15 / 16 : ℚ) - 1 / 32 = 29 / 32 ∧ (29 / 32 : ℚ) < 11 / 12 := by
  norm_num

/-- Identify the recursive coefficients with the sums over unordered subsets of indices. -/
theorem elementary_eq_powersetCard {ι : Type*} [DecidableEq ι] (w : ι → ℝ) (l : List ι)
    (hl : l.Nodup) (k : ℕ) :
    elementary (l.map w) k = ∑ t ∈ l.toFinset.powersetCard k, ∏ i ∈ t, w i := by
  classical
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp [elementary]
    | succ k =>
      have hempty : (∅ : Finset ι).powersetCard (k + 1) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      simp [elementary, hempty]
  | cons i l ih =>
    have hcons := List.nodup_cons.mp hl
    have hi : i ∉ l.toFinset := by simpa using hcons.1
    cases k with
    | zero => simp [elementary]
    | succ k =>
      let small := l.toFinset.powersetCard k
      let big := l.toFinset.powersetCard (k + 1)
      have hn : ∀ t ∈ small, i ∉ t := by
        intro t ht hm
        exact hi ((Finset.mem_powersetCard.mp ht).1 hm)
      have hd : Disjoint big (small.image (insert i)) := by
        refine Finset.disjoint_left.mpr ?_
        intro t ht hu
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
        have hsub : insert i v ⊆ l.toFinset := (Finset.mem_powersetCard.mp ht).1
        exact hi (hsub (Finset.mem_insert_self i v))
      have hj : Set.InjOn (insert i) (↑small : Set (Finset ι)) := by
        intro u hu v hv h
        have heq := congrArg (fun t : Finset ι => t.erase i) h
        simpa [Finset.erase_insert (hn u hu), Finset.erase_insert (hn v hv)] using heq
      rw [List.map_cons, elementary, List.toFinset_cons,
        Finset.powersetCard_succ_insert hi k]
      change elementary (l.map w) (k + 1) + w i * elementary (l.map w) k =
        ∑ t ∈ big ∪ small.image (insert i), ∏ a ∈ t, w a
      rw [Finset.sum_union hd, Finset.sum_image hj]
      rw [ih hcons.2 (k + 1), ih hcons.2 k, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.prod_insert (hn t ht)]

/-- Entrywise Bernoulli weights and deterministic indicators obey the same bounds. -/
theorem marked_sites_bounds {ι : Type*} (s : Finset ι) (θ : ι → ℝ) (I : ι → Bool)
    (hθ : ∀ i ∈ s, θ i ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} :
    let w := fun i => if I i then θ i else 0
    (Odd k → (∏ i ∈ s, (1 - w i)) ≤ truncate (s.toList.map w) k) ∧
    (Even k → truncate (s.toList.map w) k ≤ ∏ i ∈ s, (1 - w i)) := by
  dsimp only
  apply finset_truncate_bounds
  intro i hi
  split
  · exact hθ i hi
  · simp

/-- The two adjacent truncations differ by exactly the first omitted term. -/
theorem successive_truncations_gap (xs : List ℝ) (k : ℕ) :
    truncate xs (k + 1) - truncate xs k = (-1 : ℝ) ^ k * elementary xs k := by
  rw [truncate_eq_sum, Finset.sum_range_succ, ← truncate_eq_sum]
  ring

/-- The positive remainder at the rounded logarithmic cutoff already carries its
reciprocal selected-list weight. -/
theorem weighted_ceiling_cutoff_decay {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (xs : ι → List ℝ) (L κ S : ℝ)
    (hL : 1 < L) (hκ : Real.exp 1 ≤ κ) (hS₀ : 0 ≤ S) (hS : S ≤ Real.log L)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hw : ∀ i ∈ s, ∀ x ∈ xs i, x ∈ Set.Icc (0 : ℝ) 1)
    (hlocal : ∀ i ∈ s, (xs i).sum ≤ S) :
    let k := ⌈κ * Real.log L⌉₊ + 1
    (∑ i ∈ s, c i * signedRemainder (xs i) k) ≤
      (∑ i ∈ s, c i) * L ^ (-κ * Real.log (κ / Real.exp 1)) := by
  dsimp only
  calc
    _ ≤ (∑ i ∈ s, c i) * (S ^ (⌈κ * Real.log L⌉₊ + 1) /
        ((⌈κ * Real.log L⌉₊ + 1).factorial : ℝ)) :=
      (weighted_remainder_bound s c xs S _ hc hw hlocal).2
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (ceiling_cutoff_decay L κ S hL hκ hS₀ hS) (Finset.sum_nonneg hc)

end FareyGoldbach.GoldbachComplementsPD1.Bonferroni

namespace FareyGoldbach.GoldbachComplementsPD1.BoxCRT

open scoped BigOperators

/-- The labeled logarithmic slots of a fixed inner box. -/
structure InnerBox (d : ℕ) where
  lower : Fin d → ℝ
  upper : Fin d → ℝ
  minLower : ℝ
  minLower_pos : 0 < minLower
  minLower_le : ∀ i, minLower ≤ lower i
  lower_lt_upper : ∀ i, lower i < upper i
  sum_upper_lt_one : ∑ i, upper i < 1

namespace InnerBox

variable {d : ℕ} (B : InnerBox d)

lemma lower_pos (i : Fin d) : 0 < B.lower i :=
  B.minLower_pos.trans_le (B.minLower_le i)

lemma upper_lt_one (i : Fin d) : B.upper i < 1 := by
  apply lt_of_le_of_lt _ B.sum_upper_lt_one
  exact Finset.single_le_sum
    (fun j _ ↦ (B.lower_pos j).le.trans (B.lower_lt_upper j).le)
    (Finset.mem_univ i)

end InnerBox

/-- Factors are bounded by the center at the representation level.
For an inner box and center greater than one the upper endpoint is strictly below the center. -/
abbrev Tuple (N d : ℕ) := Fin d → Fin (N + 1)

variable {N d : ℕ}

def tupleProduct (q : Tuple N d) : ℕ :=
  ∏ i, (q i : ℕ)

lemma tupleFactor_dvd (q : Tuple N d) (i : Fin d) : (q i : ℕ) ∣ tupleProduct q :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

lemma tupleProduct_pos {q : Tuple N d} (hp : ∀ i, Nat.Prime (q i : ℕ)) :
    0 < tupleProduct q :=
  Finset.prod_pos fun i _ ↦ (hp i).pos

/-- The prime candidates before imposing distinctness and removing divisors of the center. -/
noncomputable def band (B : InnerBox d) (N : ℕ) (i : Fin d) : Finset (Fin (N + 1)) := by
  classical
  exact Finset.univ.filter fun q ↦
    Nat.Prime (q : ℕ) ∧ (N : ℝ) ^ B.lower i ≤ (q : ℕ) ∧ (q : ℕ) ≤ (N : ℝ) ^ B.upper i

lemma mem_band {B : InnerBox d} {i : Fin d} {q : Fin (N + 1)} :
    q ∈ band B N i ↔
      Nat.Prime (q : ℕ) ∧ (N : ℝ) ^ B.lower i ≤ (q : ℕ) ∧ (q : ℕ) ≤ (N : ℝ) ^ B.upper i := by
  classical
  simp [band]

noncomputable def rawTuples (B : InnerBox d) (N : ℕ) : Finset (Tuple N d) := by
  classical
  exact Finset.univ.filter fun q ↦ Function.Injective q ∧ ∀ i, q i ∈ band B N i

lemma mem_rawTuples {B : InnerBox d} {q : Tuple N d} :
    q ∈ rawTuples B N ↔ Function.Injective q ∧ ∀ i, q i ∈ band B N i := by
  classical
  simp [rawTuples]

/-- Puncturing uses the coprimality condition on the entire squarefree product. -/
noncomputable def puncturedTuples (B : InnerBox d) (N : ℕ) : Finset (Tuple N d) :=
  (rawTuples B N).filter fun q ↦ (tupleProduct q).Coprime N

lemma mem_puncturedTuples {B : InnerBox d} {q : Tuple N d} :
    q ∈ puncturedTuples B N ↔ q ∈ rawTuples B N ∧ (tupleProduct q).Coprime N := by
  simp [puncturedTuples]

lemma rawTuple_prime {B : InnerBox d} {q : Tuple N d} (hq : q ∈ rawTuples B N) (i : Fin d) :
    Nat.Prime (q i : ℕ) :=
  (mem_band.mp ((mem_rawTuples.mp hq).2 i)).1

lemma tupleProduct_coprime_iff {q : Tuple N d} (hp : ∀ i, Nat.Prime (q i : ℕ)) (m : ℕ) :
    (tupleProduct q).Coprime m ↔ ∀ i, ¬ (q i : ℕ) ∣ m := by
  rw [tupleProduct, Nat.coprime_fintype_prod_left_iff]
  exact forall_congr' fun i ↦ (hp i).coprime_iff_not_dvd

lemma tupleProduct_squarefree {q : Tuple N d} (hi : Function.Injective q)
    (hp : ∀ i, Nat.Prime (q i : ℕ)) : Squarefree (tupleProduct q) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i _ j _ hij
    change IsRelPrime (q i : ℕ) (q j : ℕ)
    rw [← Nat.coprime_iff_isRelPrime, (hp i).coprime_iff_not_dvd,
      Nat.prime_dvd_prime_iff_eq (hp i) (hp j)]
    exact fun h ↦ hij (hi (Fin.ext h))
  · intro i _
    exact (hp i).squarefree

lemma orderedInjections_exact (d : ℕ) {α : Type*} (s : Finset α) :
    Fintype.card (Fin d ↪ ↥s) = d.factorial * s.card.choose d := by
  classical
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
    Nat.descFactorial_eq_factorial_mul_choose]

/-- Any restrictions on the tuples may only reduce the number of injections. -/
lemma card_orderedInjections_le {α : Type*} (s : Finset α) (t : Finset (Fin d → α))
    (hinj : ∀ q ∈ t, Function.Injective q) (hmem : ∀ q ∈ t, ∀ i, q i ∈ s) :
    t.card ≤ d.factorial * s.card.choose d := by
  classical
  let f : ↥t → Fin d ↪ ↥s := fun q ↦
    ⟨fun i ↦ ⟨q.val i, hmem q q.property i⟩,
      fun i j h ↦ hinj q q.property (congrArg Subtype.val h)⟩
  have hf : Function.Injective f := by
    intro q r h
    apply Subtype.ext
    funext i
    exact congrArg (fun e : Fin d ↪ ↥s ↦ (e i).val) h
  simpa only [Fintype.card_coe, orderedInjections_exact] using Fintype.card_le_of_injective f hf

/-- The independent-slot bound. For disjoint slots membership already enforces injectivity. -/
lemma card_slotProduct_le {α : Type*} (S : Fin d → Finset α) (t : Finset (Fin d → α))
    (hmem : ∀ q ∈ t, ∀ i, q i ∈ S i) :
    t.card ≤ ∏ i, (S i).card := by
  classical
  let f : ↥t → (i : Fin d) → ↥(S i) := fun q i ↦ ⟨q.val i, hmem q q.property i⟩
  have hf : Function.Injective f := by
    intro q r h
    apply Subtype.ext
    funext i
    exact congrArg (fun a : (j : Fin d) → ↥(S j) ↦ (a i).val) h
  simpa only [Fintype.card_coe, Fintype.card_pi] using Fintype.card_le_of_injective f hf

noncomputable def slotTuples {α : Type*} [Fintype α] (S : Fin d → Finset α) :
    Finset (Fin d → α) := by
  classical
  exact Finset.univ.filter fun q ↦ Function.Injective q ∧ ∀ i, q i ∈ S i

lemma card_disjoint_slots {α : Type*} [Fintype α] (S : Fin d → Finset α)
    (hS : Pairwise fun i j ↦ Disjoint (S i) (S j)) :
    (slotTuples S).card = ∏ i, (S i).card := by
  classical
  unfold slotTuples
  let t : Finset (Fin d → α) := Finset.univ.filter
    (fun q ↦ Function.Injective q ∧ ∀ i, q i ∈ S i)
  change t.card = _
  have hm : ∀ q ∈ t, ∀ i, q i ∈ S i := fun q hq ↦ (Finset.mem_filter.mp hq).2.2
  refine le_antisymm (card_slotProduct_le S t hm) ?_
  let f : ((i : Fin d) → ↥(S i)) → ↥t := fun a ↦
    ⟨fun i ↦ (a i).val, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (fun i j h ↦ by
        by_contra hij
        have hh : (a i).val ∈ S j := by
          change (a i).val = (a j).val at h
          rw [h]
          exact (a j).property
        exact Finset.disjoint_left.mp (hS hij) (a i).property hh),
        fun i ↦ (a i).property⟩⟩
  have hf : Function.Injective f := by
    intro a b h
    funext i
    apply Subtype.ext
    exact congrArg (fun q : ↥t ↦ q.val i) h
  simpa only [Fintype.card_coe, Fintype.card_pi] using Fintype.card_le_of_injective f hf

lemma primeFactors_tupleProduct {q : Tuple N d} (hi : Function.Injective q)
    (hp : ∀ i, Nat.Prime (q i : ℕ)) :
    (tupleProduct q).primeFactors = Finset.univ.image (fun i ↦ (q i : ℕ)) := by
  classical
  let f : Fin d → ℕ := fun i ↦ (q i : ℕ)
  have hf : Function.Injective f := fun _ _ h ↦ hi (Fin.ext h)
  have hprod : (∏ p ∈ Finset.univ.image f, p) = tupleProduct q :=
    Finset.prod_image hf.injOn
  rw [← hprod]
  exact Nat.primeFactors_prod (fun p h ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact hp i)

lemma card_tupleProduct_fiber_le (B : InnerBox d) (N D : ℕ) :
    ((rawTuples B N).filter fun q ↦ tupleProduct q = D).card ≤ d.factorial := by
  classical
  let T := (rawTuples B N).filter fun q ↦ tupleProduct q = D
  change T.card ≤ _
  rcases T.eq_empty_or_nonempty with h | ⟨q₀, hq₀⟩
  · simp [h]
  let S : Finset (Fin (N+1)) := Finset.univ.filter fun (p : Fin (N+1)) ↦
    p.val ∈ D.primeFactors
  have hq := Finset.mem_filter.mp hq₀
  have hqi := (mem_rawTuples.mp hq.1).1
  have hp₀ := rawTuple_prime hq.1
  have hfeatures := primeFactors_tupleProduct hqi hp₀
  rw [hq.2] at hfeatures
  have hS : S = Finset.univ.image q₀ := by
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hfeatures, Finset.mem_image]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, Fin.ext hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, congrArg Fin.val hi⟩
  have hcard : S.card = d := by rw [hS, Finset.card_image_of_injective _ hqi]; simp
  have hbound := card_orderedInjections_le S T
    (fun q hq' ↦ (mem_rawTuples.mp (Finset.mem_filter.mp hq').1).1)
    (fun q hq' i ↦ by
      obtain ⟨hraw, hD⟩ := Finset.mem_filter.mp hq'
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, Nat.mem_primeFactors.mpr ⟨rawTuple_prime hraw i, ?_, ?_⟩⟩
      · rw [← hD]
        exact tupleFactor_dvd q i
      · rw [← hD]
        exact (tupleProduct_pos (rawTuple_prime hraw)).ne')
  simpa [hcard] using hbound

/-- A labeled box count restricted to products coprime to the center. -/
noncomputable def countedTuples (B : InnerBox d) (N u : ℕ) : Finset (Tuple N d) :=
  (puncturedTuples B N).filter fun q ↦ tupleProduct q ∣ u

noncomputable def fStar (B : InnerBox d) (N u : ℕ) : ℕ := (countedTuples B N u).card

noncomputable def Cx (B : InnerBox d) (N : ℕ) : ℝ :=
  ∑ q ∈ rawTuples B N, (tupleProduct q : ℝ)⁻¹

noncomputable def CN (B : InnerBox d) (N : ℕ) : ℝ :=
  ∑ q ∈ puncturedTuples B N, (tupleProduct q : ℝ)⁻¹

noncomputable def GN (B : InnerBox d) (N u : ℕ) : ℝ := (fStar B N u : ℝ) - CN B N

noncomputable def eligibleFactors (B : InnerBox d) (N u : ℕ) : Finset (Fin (N + 1)) := by
  classical
  exact Finset.univ.filter fun p ↦ (p : ℕ) ∣ u ∧ ¬(p : ℕ) ∣ N ∧ ∃ i, p ∈ band B N i

lemma fStar_le_descFactorial (B : InnerBox d) (N u : ℕ) :
    fStar B N u ≤ d.factorial * (eligibleFactors B N u).card.choose d := by
  classical
  unfold fStar
  apply card_orderedInjections_le
  · intro q hq
    exact (mem_rawTuples.mp (mem_puncturedTuples.mp (Finset.mem_filter.mp hq).1).1).1
  · intro q hq i
    obtain ⟨hpun, hdiv⟩ := Finset.mem_filter.mp hq
    obtain ⟨hraw, hcop⟩ := mem_puncturedTuples.mp hpun
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (tupleFactor_dvd q i).trans hdiv,
      (tupleProduct_coprime_iff (rawTuple_prime hraw) N).mp hcop i,
      i, (mem_rawTuples.mp hraw).2 i⟩

lemma fStar_le_slotProduct (B : InnerBox d) (N u : ℕ) :
    fStar B N u ≤ ∏ i, ((band B N i).filter fun (p : Fin (N + 1)) ↦ p.val ∣ u ∧ ¬ p.val ∣ N).card := by
  classical
  unfold fStar
  apply card_slotProduct_le
  intro q hq i
  obtain ⟨hpun, hdiv⟩ := Finset.mem_filter.mp hq
  obtain ⟨hraw, hcop⟩ := mem_puncturedTuples.mp hpun
  exact Finset.mem_filter.mpr ⟨(mem_rawTuples.mp hraw).2 i,
    (tupleFactor_dvd q i).trans hdiv,
    (tupleProduct_coprime_iff (rawTuple_prime hraw) N).mp hcop i⟩

lemma fStar_mul_smallPrime (B : InnerBox d) (N u ℓ : ℕ) (hN : 1 ≤ N) (hℓ : Nat.Prime ℓ)
    (hsmall : (ℓ : ℝ) < (N : ℝ) ^ B.minLower) :
    fStar B N (ℓ * u) = fStar B N u := by
  classical
  unfold fStar
  congr 1
  apply Finset.filter_congr
  intro q hq
  have hraw := (mem_puncturedTuples.mp hq).1
  have hcop : (tupleProduct q).Coprime ℓ := by
    rw [tupleProduct_coprime_iff (rawTuple_prime hraw)]
    intro i hdvd
    have hqi : (N : ℝ) ^ B.lower i ≤ ((q i : ℕ) : ℝ) :=
      (mem_band.mp ((mem_rawTuples.mp hraw).2 i)).2.1
    have hmono : (N : ℝ) ^ B.minLower ≤ (N : ℝ) ^ B.lower i :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (B.minLower_le i)
    have heq : (q i : ℕ) = ℓ := (Nat.prime_dvd_prime_iff_eq (rawTuple_prime hraw i) hℓ).mp hdvd
    rw [heq] at hqi
    exact (not_lt_of_ge (hmono.trans hqi)) hsmall
  exact hcop.dvd_mul_left

noncomputable def clamp (x : ℝ) : ℝ := max (-1) (min 1 x)

lemma clamp_mem_unitInterval (x : ℝ) : clamp x ∈ Set.Icc (-1 : ℝ) 1 := by
  exact ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩

noncomputable def boundedGN (B : InnerBox d) (N u : ℕ) (scale : ℝ) : ℝ :=
  clamp (GN B N u / scale)

lemma boundedGN_mul_smallPrime (B : InnerBox d) (N u ℓ : ℕ) (scale : ℝ)
    (hN : 1 ≤ N) (hℓ : Nat.Prime ℓ) (hsmall : (ℓ : ℝ) < (N : ℝ) ^ B.minLower) :
    boundedGN B N (ℓ * u) scale = boundedGN B N u scale := by
  simp only [boundedGN, GN, fStar_mul_smallPrime B N u ℓ hN hℓ hsmall]

lemma crt_compatible (E r N : ℕ) :
    (∃ u, E ∣ u ∧ u ≡ N [MOD r]) ↔ E.gcd r ∣ N := by
  constructor
  · rintro ⟨u, hu, hN⟩
    apply Nat.modEq_zero_iff_dvd.mp
    exact (hN.of_dvd (Nat.gcd_dvd_right E r)).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr ((Nat.gcd_dvd_left E r).trans hu))
  · intro h
    have hc : 0 ≡ N [MOD E.gcd r] := (Nat.modEq_zero_iff_dvd.mpr h).symm
    exact ⟨Nat.chineseRemainder' hc, Nat.modEq_zero_iff_dvd.mp (Nat.chineseRemainder' hc).property.1,
      (Nat.chineseRemainder' hc).property.2⟩

lemma crt_uniqueClass {E r N v : ℕ} (hv : E ∣ v) (hN : v ≡ N [MOD r]) (u : ℕ) :
    (E ∣ u ∧ u ≡ N [MOD r]) ↔ u ≡ v [MOD E.lcm r] := by
  rw [← Nat.modEq_and_modEq_iff_modEq_lcm]
  have hzero := Nat.modEq_zero_iff_dvd.mpr hv
  constructor
  · rintro ⟨hu, hr⟩
    exact ⟨(Nat.modEq_zero_iff_dvd.mpr hu).trans hzero.symm, hr.trans hN.symm⟩
  · rintro ⟨hu, hr⟩
    exact ⟨Nat.modEq_zero_iff_dvd.mp (hu.trans hzero), hr.trans hN⟩

lemma crt_adjoin_coprime {D M v : ℕ} (hcop : D.Coprime M) :
    ∃ t, ∀ u, (D ∣ u ∧ u ≡ v [MOD M]) ↔ u ≡ t [MOD D * M] := by
  have hc : D.gcd M ∣ v := by simp [show D.gcd M = 1 from hcop]
  obtain ⟨t, htD, htM⟩ := (crt_compatible D M v).mpr hc
  exact ⟨t, fun u ↦ hcop.lcm_eq_mul ▸ crt_uniqueClass htD htM u⟩

lemma crt_density_coprime {D M : ℕ} (hcop : D.Coprime M) :
    ((D.lcm M : ℕ) : ℝ)⁻¹ = (D : ℝ)⁻¹ * (M : ℝ)⁻¹ := by
  simp [hcop.lcm_eq_mul, Nat.cast_mul, mul_inv_rev, mul_comm]

/-- In an incompatible stratum the density is zero on both sides.
In a compatible stratum adjoining a coprime product multiplies the density by its reciprocal. -/
lemma principal_pair_cancellation {ι : Type*} (t : Finset ι) (D : ι → ℕ) (E r N : ℕ)
    (hcop : ∀ q ∈ t, (D q).Coprime (E.lcm r)) :
    (∑ q ∈ t, if E.gcd r ∣ N then (((D q).lcm (E.lcm r) : ℕ) : ℝ)⁻¹ else 0) =
      (∑ q ∈ t, (D q : ℝ)⁻¹) * (if E.gcd r ∣ N then (E.lcm r : ℝ)⁻¹ else 0) := by
  by_cases h : E.gcd r ∣ N
  · simp only [h, ite_true, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q hq ↦ crt_density_coprime (hcop q hq)
  · simp [h]



lemma card_primeSet_le_floor_logBudget {S : Finset ℕ} {m : ℕ} {a budget : ℝ}
    (hN : 1 < N) (hm : m ≠ 0) (hS : S ⊆ m.primeFactors) (ha : 0 < a)
    (hmin : ∀ p ∈ S, (N : ℝ) ^ a ≤ (p : ℝ))
    (hbudget : Real.log (m : ℝ) ≤ budget * Real.log (N : ℝ)) :
    S.card ≤ ⌊budget / a⌋₊ := by
  have hN₁ : (1 : ℝ) < N := by exact_mod_cast hN
  have hN₀ : 0 < (N : ℝ) := zero_lt_one.trans hN₁
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN₁
  have hp (p : ℕ) (h : p ∈ S) := (Nat.mem_primeFactors.mp (hS h)).1
  have hprod_dvd : (∏ p ∈ S, p) ∣ m :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hS).trans (Nat.prod_primeFactors_dvd m)
  have hprodp : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp' ↦ (hp p hp').pos
  have hl : Real.log ((∏ p ∈ S, p : ℕ) : ℝ) ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by exact_mod_cast hprodp) (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hprod_dvd)
  rw [Nat.cast_prod, Real.log_prod (fun p hp' ↦ by exact_mod_cast (hp p hp').ne_zero)] at hl
  have hs (p : ℕ) (h : p ∈ S) : a * Real.log (N : ℝ) ≤ Real.log (p : ℝ) := by
    rw [← Real.log_rpow hN₀]
    exact Real.log_le_log (Real.rpow_pos_of_pos hN₀ a) (hmin p h)
  have hc : (S.card : ℝ) * (a * Real.log (N : ℝ)) ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (fun p h ↦ hs p h)
  apply Nat.le_floor
  apply (le_div_iff₀ ha).2
  apply le_of_mul_le_mul_right _ hlogN
  simpa only [mul_assoc] using hc.trans (hl.trans hbudget)

noncomputable def removedBand (B : InnerBox d) (N : ℕ) (i : Fin d) : Finset (Fin (N+1)) :=
  (band B N i).filter fun p ↦ p.val ∣ N

noncomputable def slotMass (B : InnerBox d) (N : ℕ) (i : Fin d) : ℝ :=
  ∑ p ∈ band B N i, (p.val : ℝ)⁻¹

lemma card_removedBand_le_floor (B : InnerBox d) (N : ℕ) (hN : 1 < N) (i : Fin d) :
    (removedBand B N i).card ≤ ⌊1 / B.lower i⌋₊ := by
  let s := (removedBand B N i).image Fin.val
  have hcard : s.card = (removedBand B N i).card :=
    Finset.card_image_of_injective _ Fin.val_injective
  rw [← hcard]
  refine card_primeSet_le_floor_logBudget hN (by omega : N ≠ 0) ?_ (B.lower_pos i) ?_ ?_
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hqB, hqD⟩ := Finset.mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨(mem_band.mp hqB).1, hqD, by omega⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact (mem_band.mp (Finset.mem_filter.mp hq).1).2.1
  · simp

lemma removedBand_mass_le (B : InnerBox d) (N : ℕ) (hN : 1 < N) (i : Fin d) :
    (∑ p ∈ removedBand B N i, (p.val : ℝ)⁻¹) ≤
      (⌊1 / B.lower i⌋₊ : ℝ) * (N : ℝ) ^ (- B.lower i) := by
  have hN₀ : 0 < (N : ℝ) := by positivity
  rw [Real.rpow_neg hN₀.le]
  calc
    _ ≤ ∑ _p ∈ removedBand B N i, ((N : ℝ) ^ B.lower i)⁻¹ := by
      apply Finset.sum_le_sum
      intro p hp
      have H := mem_band.mp (Finset.mem_filter.mp hp).1
      exact (inv_le_inv₀ (by exact_mod_cast H.1.pos) (Real.rpow_pos_of_pos hN₀ _)).2 H.2.1
    _ = ((removedBand B N i).card : ℝ) * ((N : ℝ) ^ B.lower i)⁻¹ := by
      simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_removedBand_le_floor B N hN i)
      (by positivity)

/-- Counting primes via one logarithmic budget bounds every source support. -/
lemma eligibleFactors_card_le_floor (B : InnerBox d) (N u : ℕ) (hN : 1 < N) (hu : 0 < u)
    (huN : u ≤ N ^ 2) : (eligibleFactors B N u).card ≤ ⌊2 / B.minLower⌋₊ := by
  classical
  let s := (eligibleFactors B N u).image Fin.val
  have hcard : s.card = (eligibleFactors B N u).card :=
    Finset.card_image_of_injective _ Fin.val_injective
  rw [← hcard]
  refine card_primeSet_le_floor_logBudget hN hu.ne' ?_ B.minLower_pos ?_ ?_
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hdiv, _, i, hqi⟩ := (Finset.mem_filter.mp hq).2
    exact Nat.mem_primeFactors.mpr ⟨(mem_band.mp hqi).1, hdiv, hu.ne'⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨_, _, i, hqi⟩ := (Finset.mem_filter.mp hq).2
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) (B.minLower_le i)).trans
      (mem_band.mp hqi).2.1
  · have hl : Real.log (u : ℝ) ≤ Real.log ((N : ℝ) ^ (2 : ℕ)) :=
      Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast huN)
    simpa using hl

private noncomputable def slotWeight (B : InnerBox d) (N : ℕ)
    (i : Fin d) (p : Fin (N+1)) : ℝ :=
  if p ∈ band B N i then (p.val : ℝ)⁻¹ else 0

private noncomputable def removedWeight (B : InnerBox d) (N : ℕ)
    (i : Fin d) (p : Fin (N+1)) : ℝ :=
  if p ∈ removedBand B N i then (p.val : ℝ)⁻¹ else 0

private lemma slotWeight_nonneg (B : InnerBox d) (N : ℕ) (i : Fin d) (p : Fin (N+1)) :
    0 ≤ slotWeight B N i p := by
  unfold slotWeight
  split <;> positivity

private lemma removedWeight_nonneg (B : InnerBox d) (N : ℕ) (i : Fin d) (p : Fin (N+1)) :
    0 ≤ removedWeight B N i p := by
  unfold removedWeight
  split <;> positivity

private lemma rawTuple_mass_prod {B : InnerBox d} {q : Tuple N d} (hq : q ∈ rawTuples B N) :
    (tupleProduct q : ℝ)⁻¹ = ∏ i, slotWeight B N i (q i) := by
  rw [tupleProduct, Nat.cast_prod, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [slotWeight, (mem_rawTuples.mp hq).2 i]

private lemma slotWeight_sum (B : InnerBox d) (N : ℕ) (i : Fin d) :
    (∑ p, slotWeight B N i p) = slotMass B N i := by
  classical
  simp [slotMass, slotWeight]

private lemma removedWeight_sum (B : InnerBox d) (N : ℕ) (i : Fin d) :
    (∑ p, removedWeight B N i p) = ∑ p ∈ removedBand B N i, (p.val : ℝ)⁻¹ := by
  classical
  simp [removedWeight]

private lemma markedSlot_mass (B : InnerBox d) (N : ℕ) (i : Fin d) :
    (∑ q : Tuple N d, ∏ j, if j = i then removedWeight B N j (q j)
                         else slotWeight B N j (q j)) =
      (∑ p ∈ removedBand B N i, (p.val : ℝ)⁻¹) *
        ∏ j ∈ Finset.univ.erase i, slotMass B N j := by
  classical
  let f (j : Fin d) (p : Fin (N+1)) : ℝ :=
    if j = i then removedWeight B N j p else slotWeight B N j p
  change (∑ q : Tuple N d, ∏ j, f j (q j)) = _
  rw [← Fintype.prod_sum f]
  rw [← Finset.prod_erase_mul _ (fun j ↦ ∑ p, f j p) (Finset.mem_univ i), mul_comm]
  congr 1
  · simpa only [f, ite_true] using removedWeight_sum B N i
  · apply Finset.prod_congr rfl
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simpa only [f, hne, ite_false] using slotWeight_sum B N j

lemma CN_le_Cx (B : InnerBox d) (N : ℕ) : CN B N ≤ Cx B N := by
  unfold CN Cx puncturedTuples
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)

lemma deletion_error (B : InnerBox d) (N : ℕ) (hN : 1 < N) :
    0 ≤ Cx B N - CN B N ∧
    Cx B N - CN B N ≤
      ∑ i, (⌊1 / B.lower i⌋₊ : ℝ) * (N : ℝ) ^ (- B.lower i) *
                  ∏ j ∈ Finset.univ.erase i, slotMass B N j := by
  classical
  constructor
  · exact sub_nonneg.mpr (CN_le_Cx B N)
  let removed := (rawTuples B N).filter fun q ↦ ¬ (tupleProduct q).Coprime N
  have hexact : Cx B N - CN B N = ∑ q ∈ removed, (tupleProduct q : ℝ)⁻¹ := by
    have hh := Finset.sum_filter_add_sum_filter_not (s := rawTuples B N)
      (fun q ↦ (tupleProduct q).Coprime N) (fun q ↦ (tupleProduct q : ℝ)⁻¹)
    unfold Cx CN puncturedTuples
    dsimp only [removed]
    linarith
  let w (q : Tuple N d) (i : Fin d) : ℝ := ∏ j,
    if j = i then removedWeight B N j (q j) else slotWeight B N j (q j)
  have hw (q : Tuple N d) (i : Fin d) : 0 ≤ w q i :=
    Finset.prod_nonneg fun j _ ↦ by
      split
      · exact removedWeight_nonneg B N j (q j)
      · exact slotWeight_nonneg B N j (q j)
  have hcover (q : Tuple N d) (hq : q ∈ removed) : (tupleProduct q : ℝ)⁻¹ ≤ ∑ i, w q i := by
    obtain ⟨hqR, hn⟩ := Finset.mem_filter.mp hq
    have H : ¬ ∀ i, ¬ (q i : ℕ) ∣ N := by
      rwa [tupleProduct_coprime_iff (rawTuple_prime hqR)] at hn
    obtain ⟨i, hi⟩ := not_forall.mp H
    have hi := not_not.mp hi
    have hraw := (mem_rawTuples.mp hqR).2
    have hqi : q i ∈ removedBand B N i := Finset.mem_filter.mpr ⟨hraw i, hi⟩
    have heq : (tupleProduct q : ℝ)⁻¹ = w q i := by
      rw [rawTuple_mass_prod hqR]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp [slotWeight, removedWeight, hraw i, hqi]
      · simp [hj]
    rw [heq]
    exact Finset.single_le_sum (fun j _ ↦ hw q j) (Finset.mem_univ i)
  rw [hexact]
  calc
    _ ≤ ∑ q ∈ removed, ∑ i, w q i := Finset.sum_le_sum hcover
    _ ≤ ∑ q : Tuple N d, ∑ i, w q i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ removed)
      exact fun q _ _ ↦ Finset.sum_nonneg fun i _ ↦ hw q i
    _ = ∑ i, (∑ p ∈ removedBand B N i, (p.val : ℝ)⁻¹) *
            ∏ j ∈ Finset.univ.erase i, slotMass B N j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ markedSlot_mass B N i
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right (removedBand_mass_le B N hN i)
      unfold slotMass
      exact Finset.prod_nonneg fun j _ ↦ Finset.sum_nonneg fun p _ ↦ by positivity

lemma marked_prime_reciprocal_loss (P : Finset ℕ) (N : ℕ) (hN : N ≠ 0) (T : ℝ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hcut : ∀ p ∈ P, Real.exp T ≤ (p : ℝ)) :
    (∑ p ∈ P.filter (fun p ↦ p ∣ N), (p : ℝ)⁻¹) ≤
      (N.primeFactors.card : ℝ) * Real.exp (-T) := by
  let S := P.filter fun p ↦ p ∣ N
  have hS : S ⊆ N.primeFactors := fun p h ↦
    Nat.mem_primeFactors.mpr ⟨hp p (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2, hN⟩
  change (∑ p ∈ S, (p : ℝ)⁻¹) ≤ _
  calc
    _ ≤ ∑ _p ∈ S, (Real.exp T)⁻¹ := by
      apply Finset.sum_le_sum
      intro p h
      have hs := (Finset.mem_filter.mp h).1
      exact (inv_le_inv₀ (by exact_mod_cast (hp p hs).pos) (Real.exp_pos T)).2 (hcut p hs)
    _ = (S.card : ℝ) * Real.exp (-T) := by simp [Real.exp_neg, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hS) (by positivity)

/-- A pair of slots sharing one value admits exactly three distinct ordered choices. -/
theorem twoSlotInjection_regression :
    ((Finset.univ : Finset (Fin 2 → Fin 3)).filter
       (fun q ↦ q 0 ∈ ({0, 1} : Finset (Fin 3)) ∧ q 1 ∈ ({1, 2} : Finset (Fin 3)) ∧
         q 0 ≠ q 1)).card = 3 := by
  decide



/-- For a squarefree product the individual divisibility tests suffice. -/
lemma tupleProduct_dvd_iff {q : Tuple N d} (hi : Function.Injective q)
    (hp : ∀ i, Nat.Prime (q i : ℕ)) (u : ℕ) :
    tupleProduct q ∣ u ↔ ∀ i, (q i : ℕ) ∣ u := by
  refine ⟨fun h i ↦ (tupleFactor_dvd q i).trans h, fun h ↦ ?_⟩
  have hpair : Pairwise fun i j ↦ IsCoprime ((q i : ℕ) : ℤ) ((q j : ℕ) : ℤ) := by
    intro i j hij
    apply Nat.Coprime.isCoprime
    rw [(hp i).coprime_iff_not_dvd, Nat.prime_dvd_prime_iff_eq (hp i) (hp j)]
    exact fun hh ↦ hij (hi (Fin.ext hh))
  apply Int.natCast_dvd_natCast.mp
  rw [tupleProduct, Nat.cast_prod]
  exact Fintype.prod_dvd_of_coprime hpair (fun i ↦ Int.natCast_dvd_natCast.mpr (h i))

lemma fStar_eq_slotProduct_of_disjoint (B : InnerBox d) (N u : ℕ)
    (hS : Pairwise fun i j ↦ Disjoint (band B N i) (band B N j)) :
    fStar B N u = ∏ i, ((band B N i).filter fun (p : Fin (N + 1)) ↦
      p.val ∣ u ∧ ¬ p.val ∣ N).card := by
  classical
  let S (i : Fin d) := (band B N i).filter fun (p : Fin (N + 1)) ↦
    p.val ∣ u ∧ ¬ p.val ∣ N
  change fStar B N u = ∏ i, (S i).card
  rw [← card_disjoint_slots S (fun i j hij ↦ (hS hij).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  unfold fStar
  congr 1
  ext q
  change (q ∈ (puncturedTuples B N).filter fun q ↦ tupleProduct q ∣ u) ↔ q ∈ slotTuples S
  simp only [Finset.mem_filter, mem_puncturedTuples, slotTuples, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hR, hC⟩, hD⟩
    exact ⟨(mem_rawTuples.mp hR).1, fun i ↦ Finset.mem_filter.mpr
      ⟨(mem_rawTuples.mp hR).2 i, (tupleFactor_dvd q i).trans hD,
        (tupleProduct_coprime_iff (rawTuple_prime hR) N).mp hC i⟩⟩
  · rintro ⟨hI, hM⟩
    have hR := mem_rawTuples.mpr ⟨hI, fun i ↦ (Finset.mem_filter.mp (hM i)).1⟩
    exact ⟨⟨hR, (tupleProduct_coprime_iff (rawTuple_prime hR) N).mpr
      (fun i ↦ (Finset.mem_filter.mp (hM i)).2.2)⟩,
      (tupleProduct_dvd_iff hI (rawTuple_prime hR) u).mpr
        (fun i ↦ (Finset.mem_filter.mp (hM i)).2.1)⟩

lemma boundedGN_eq_of_abs_le (B : InnerBox d) (N u : ℕ) {scale : ℝ} (hs : 0 < scale)
    (h : |GN B N u| ≤ scale) : boundedGN B N u scale = GN B N u / scale := by
  rw [abs_le] at h
  unfold boundedGN clamp
  rw [min_eq_right ((div_le_iff₀ hs).2 (by simpa using h.2))]
  exact max_eq_right ((le_div_iff₀ hs).2 (by simpa using h.1))

lemma markedPrimeLoss (P : Finset ℕ) (N : ℕ) (hN : N ≠ 0)
    (hp : ∀ p ∈ P, Nat.Prime p)
    (hcut : ∀ p ∈ P, Real.exp (Real.log N ^ (1 / 10 : ℝ)) ≤ (p : ℝ)) :
    (∑ p ∈ P.filter (fun p ↦ p ∣ N), (p : ℝ)⁻¹) ≤
      (N.primeFactors.card : ℝ) * Real.exp (- Real.log N ^ (1 / 10 : ℝ)) :=
  marked_prime_reciprocal_loss P N hN _ hp hcut

end FareyGoldbach.GoldbachComplementsPD1.BoxCRT



namespace FareyGoldbach.GoldbachComplementsPD1.StickDensity

open MeasureTheory Set Filter
open scoped BigOperators Topology

/-- Mass of the coordinates strictly before the given index. -/
def prefixMass {d : ℕ} (t : Fin d → ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin d, if j.val < k then t j else 0

@[simp] theorem prefixMass_zero {d : ℕ} (t : Fin d → ℝ) :
    prefixMass t 0 = 0 := by simp [prefixMass]

@[simp] theorem prefixMass_full {d : ℕ} (t : Fin d → ℝ) :
    prefixMass t d = ∑ j : Fin d, t j := by simp [prefixMass]

theorem prefixMass_cons {d : ℕ} (x : ℝ) (t : Fin d → ℝ) (k : ℕ) :
    prefixMass (Fin.cons x t) (k + 1) = x + prefixMass t k := by
  rw [prefixMass, Fin.sum_univ_succ]
  simp [prefixMass]

theorem prefixMass_mono {d : ℕ} {t : Fin d → ℝ} (ht : ∀ i, 0 ≤ t i) :
    Monotone (prefixMass t) := by
  intro i j hij
  unfold prefixMass
  apply Finset.sum_le_sum
  intro i' _
  split_ifs with ha hb
  · exact le_rfl
  · exact (hb (ha.trans_le hij)).elim
  · exact ht _
  · exact le_rfl

/-- The open simplex with available mass r and no coordinate equal to zero. -/
def OpenSimplex {d : ℕ} (r : ℝ) (t : Fin d → ℝ) : Prop :=
  (∀ i, 0 < t i) ∧ (∑ i : Fin d, t i) < r

theorem openSimplex_cons {d : ℕ} {r x : ℝ} {t : Fin d → ℝ} :
    OpenSimplex r (Fin.cons x t) ↔ 0 < x ∧ OpenSimplex (r - x) t := by
  rw [OpenSimplex, OpenSimplex, Fin.forall_fin_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨⟨hx, ht⟩, h⟩
    exact ⟨hx, ht, by linarith⟩
  · rintro ⟨hx, ht, h⟩
    exact ⟨⟨hx, ht⟩, by linarith⟩

theorem prefixMass_lt_of_openSimplex {d : ℕ} {r : ℝ} {t : Fin d → ℝ}
    (ht : OpenSimplex r t) {k : ℕ} (hk : k ≤ d) :
    prefixMass t k < r := by
  have h := (prefixMass_mono (fun j => (ht.1 j).le)) hk
  rw [prefixMass_full] at h
  exact h.trans_lt ht.2

/-- The probability of a given valid size-biased choice at a single step. -/
noncomputable def sizeBiasWeight {d : ℕ} (r : ℝ) (t : Fin d → ℝ) (i : Fin d) : ℝ :=
  t i / (r - prefixMass t i.val)

/-- The factorial density of the logarithmic prime-factor limit on the simplex. -/
noncomputable def factorialDensity {d : ℕ} (t : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, (t i)⁻¹

/-- The density of successive size-biased choices with initial remaining mass r. -/
noncomputable def density {d : ℕ} (r : ℝ) (t : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, (r - prefixMass t i.val)⁻¹

/-- The factor at each size-biased selection cancels the reciprocal in the
factorial density. This identity only needs each selected mass to be positive. -/
theorem weight_mul_factorialDensity {d : ℕ} (r : ℝ) (t : Fin d → ℝ)
    (ht : ∀ i, 0 < t i) :
    (∏ i : Fin d, sizeBiasWeight r t i) * factorialDensity t = density r t := by
  unfold factorialDensity density
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [sizeBiasWeight, div_eq_mul_inv, mul_comm (t i), mul_assoc,
    mul_inv_cancel₀ (ht i).ne', mul_one]

theorem weight_mul_factorialDensity_unit {d : ℕ} (t : Fin d → ℝ)
    (ht : ∀ i, 0 < t i) (hLast : prefixMass t (d - 1) < 1) :
    (∏ i : Fin d, sizeBiasWeight 1 t i) * factorialDensity t = density 1 t ∧
    (∀ i : Fin d, 0 < 1 - prefixMass t i.val) := by
  refine ⟨weight_mul_factorialDensity 1 t ht, fun i => sub_pos.mpr ?_⟩
  exact ((prefixMass_mono (fun j => (ht j).le)) (by omega : i.val ≤ d - 1)).trans_lt hLast

@[simp] theorem density_zero (r : ℝ) (t : Fin 0 → ℝ) : density r t = 1 := by
  simp [density]

theorem density_cons {d : ℕ} (r x : ℝ) (t : Fin d → ℝ) :
    density r (Fin.cons x t) = r⁻¹ * density (r - x) t := by
  rw [density, Fin.prod_univ_succ]
  simp only [Fin.val_zero, prefixMass_zero, sub_zero, Fin.val_succ, prefixMass_cons]
  congr 1
  unfold density
  exact Finset.prod_congr rfl fun i _ => by rw [← sub_sub]

theorem density_pos {d : ℕ} {r : ℝ} {t : Fin d → ℝ} (ht : OpenSimplex r t) :
    0 < density r t := by
  unfold density
  exact Finset.prod_pos fun i _ => inv_pos.mpr
    (sub_pos.mpr (prefixMass_lt_of_openSimplex ht i.isLt.le))

/-- Iterated Lebesgue integration on a simplex, in coordinate order. Endpoint
choices do not change any one-dimensional Lebesgue integral. -/
noncomputable def simplexIntegral : (d : ℕ) → ℝ → ((Fin d → ℝ) → ℝ) → ℝ
  | 0, _, f => f Fin.elim0
  | d + 1, r, f =>
    ∫ x in (0 : ℝ)..r, simplexIntegral d (r - x) (fun t => f (Fin.cons x t))

theorem simplexIntegral_succ (d : ℕ) (r : ℝ) (f : (Fin (d + 1) → ℝ) → ℝ) :
    simplexIntegral (d + 1) r f =
      ∫ x in (0 : ℝ)..r, simplexIntegral d (r - x) (fun t => f (Fin.cons x t)) := rfl

theorem simplexIntegral_const_mul (d : ℕ) (r a : ℝ) (f : (Fin d → ℝ) → ℝ) :
    simplexIntegral d r (fun t => a * f t) = a * simplexIntegral d r f := by
  induction d generalizing r with
  | zero => rfl
  | succ d ih =>
    rw [simplexIntegral_succ, simplexIntegral_succ, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => ih (r - x) (fun t => f (Fin.cons x t))

/-- The next coordinate's uniform conditional density has mass one. -/
theorem conditionalDensity_integral {r : ℝ} (hr : 0 < r) :
    (∫ _ in (0 : ℝ)..r, r⁻¹) = 1 := by
  rw [intervalIntegral.integral_const]
  simpa only [sub_zero, smul_eq_mul] using mul_inv_cancel₀ hr.ne'

/-- Recursive Lebesgue integration of the density over the open simplex has
mass one at every finite dimension and for every positive remaining mass. -/
theorem simplexIntegral_density (d : ℕ) {r : ℝ} (hr : 0 < r) :
    simplexIntegral d r (density r) = 1 := by
  induction d generalizing r with
  | zero => simp [simplexIntegral]
  | succ d ih =>
    rw [simplexIntegral_succ, ← conditionalDensity_integral hr]
    apply intervalIntegral.integral_congr_Ioo_of_le hr.le
    intro x hx
    change simplexIntegral d (r - x) (fun t => density r (Fin.cons x t)) = r⁻¹
    simp only [density_cons, simplexIntegral_const_mul, ih (sub_pos.mpr hx.2), mul_one]

/-- A coordinate diagonal is a strict linear subspace, and hence Lebesgue null. -/
theorem volume_diagonal {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    (volume : Measure (Fin d → ℝ)) {t | t i = t j} = 0 := by
  classical
  let f : (Fin d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j
  have hker : LinearMap.ker f ≠ ⊤ := by
    intro h
    let t : Fin d → ℝ := fun k => if k = i then 1 else 0
    have hm : t ∈ LinearMap.ker f := by rw [h]; exact Submodule.mem_top
    have hvalue : f t = 0 := LinearMap.mem_ker.mp hm
    simp [f, t, hij.symm] at hvalue
  have heq : {t : Fin d → ℝ | t i = t j} = (LinearMap.ker f : Set (Fin d → ℝ)) := by
    ext t
    simp [f, sub_eq_zero]
  rw [heq]
  exact Measure.addHaar_submodule volume _ hker

/-- Mass in coordinates with index at least m. -/
noncomputable def tailMass (x : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑' n : ℕ, x (n + m)

theorem tailMass_eq (x : ℕ → ℝ) (hx : Summable x) (m : ℕ) :
    tailMass x m = (∑' n, x n) - ∑ i ∈ Finset.range m, x i := by
  have h := hx.sum_add_tsum_nat_add m
  change (∑ i ∈ Finset.range m, x i) + tailMass x m = ∑' n, x n at h
  linarith

theorem tailMass_le_of_prefix_close {x y : ℕ → ℝ} (hx : Summable x) (hy : Summable y)
    (hx₁ : ∑' i, x i = 1) (hy₁ : ∑' i, y i = 1)
    (m : ℕ) {ε : ℝ}
    (hclose : |(∑ i ∈ Finset.range m, x i) - ∑ i ∈ Finset.range m, y i| ≤ ε) :
    tailMass x m ≤ tailMass y m + ε := by
  rw [tailMass_eq x hx m, tailMass_eq y hy m, hx₁, hy₁]
  linarith [neg_le_of_abs_le hclose]


/-- A change in the integrand outside the open simplex cannot affect any of the
iterated Lebesgue integrals. -/
theorem simplexIntegral_congr (d : ℕ) {r : ℝ} (hr : 0 < r)
    {f g : (Fin d → ℝ) → ℝ} (h : ∀ t, OpenSimplex r t → f t = g t) :
    simplexIntegral d r f = simplexIntegral d r g := by
  induction d generalizing r with
  | zero =>
    apply h
    simp [OpenSimplex, hr]
  | succ d ih =>
    rw [simplexIntegral_succ, simplexIntegral_succ]
    apply intervalIntegral.integral_congr_Ioo_of_le hr.le
    intro x hx
    exact ih (sub_pos.mpr hx.2) (fun t ht => h _ (openSimplex_cons.mpr ⟨hx.1, ht⟩))

theorem simplexIntegral_weightedFactorialDensity (d : ℕ) {r : ℝ} (hr : 0 < r) :
    simplexIntegral d r
      (fun t => (∏ i : Fin d, sizeBiasWeight r t i) * factorialDensity t) = 1 := by
  rw [← simplexIntegral_density d hr]
  exact simplexIntegral_congr d hr (fun t ht => weight_mul_factorialDensity r t ht.1)

/-- At each positive residual the outer integrand has bona fide interval
integrability, since it agrees with the constant conditional density off endpoints. -/
theorem density_layer_intervalIntegrable (d : ℕ) {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (fun x =>
      simplexIntegral d (r - x) (fun t => density r (Fin.cons x t))) volume 0 r := by
  refine (intervalIntegrable_const (c := r⁻¹)).congr_uIoo ?_
  rw [Set.uIoo_of_le hr.le]
  intro x hx
  simp only [density_cons, simplexIntegral_const_mul,
    simplexIntegral_density d (sub_pos.mpr hx.2), mul_one]

theorem tailMass_tendsto_zero (x : ℕ → ℝ) (hx : Summable x) :
    Tendsto (tailMass x) atTop (𝓝 0) := by
  have heq : tailMass x = (fun m => (∑' n, x n) - ∑ i ∈ Finset.range m, x i) :=
    funext (tailMass_eq x hx)
  rw [heq]
  simpa only [sub_self] using
    (tendsto_const_nhds (x := ∑' n, x n)).sub hx.hasSum.tendsto_sum_nat

/-- Keep exactly the first m coordinates in the genuine Mathlib ℓ¹ space. -/
noncomputable def l1Truncate (m : ℕ) (x : lp (fun _ : ℕ => ℝ) 1) :
    lp (fun _ : ℕ => ℝ) 1 :=
  ∑ i ∈ Finset.range m, lp.single 1 i (x i)

/-- The truncation depends continuously on the first m coordinates. -/
theorem continuous_l1Truncate (m : ℕ) : Continuous (l1Truncate m) := by
  unfold l1Truncate
  exact continuous_finsetSum _ fun i _ =>
    (lp.isometry_single (p := 1) i).continuous.comp (lp.lipschitzWith_one_eval 1 i).continuous

theorem norm_sub_l1Truncate (m : ℕ) (x : lp (fun _ : ℕ => ℝ) 1)
    (hx : ∀ i, 0 ≤ x i) :
    ‖x - l1Truncate m x‖ = ‖x‖ - ∑ i ∈ Finset.range m, x i := by
  have h := lp.norm_compl_sum_single
    (p := (1 : ENNReal)) (by simp : 0 < (1 : ENNReal).toReal) x (Finset.range m)
  simpa [l1Truncate, Real.norm_of_nonneg (hx _)] using h

theorem norm_sub_l1Truncate_of_mass_one (m : ℕ) (x : lp (fun _ : ℕ => ℝ) 1)
    (hx : ∀ i, 0 ≤ x i) (hMass : ∑' i, x i = 1) :
    ‖x - l1Truncate m x‖ = 1 - ∑ i ∈ Finset.range m, x i := by
  rw [norm_sub_l1Truncate m x hx, ← hMass]
  have h := lp.hasSum_norm (p := (1 : ENNReal)) (by simp : 0 < (1 : ENNReal).toReal) x
  simpa [Real.norm_of_nonneg (hx _)] using congrArg (fun z : ℝ =>
    z - ∑ i ∈ Finset.range m, x i) h.tsum_eq.symm


/-- Put a finite vector into ℓ¹ by filling all later coordinates with zero. -/
noncomputable def l1Extend (m : ℕ) (x : Fin m → ℝ) :
    lp (fun _ : ℕ => ℝ) 1 :=
  ∑ i : Fin m, lp.single 1 i.val (x i)

theorem continuous_l1Extend (m : ℕ) : Continuous (l1Extend m) := by
  unfold l1Extend
  exact continuous_finsetSum _ fun i _ =>
    (lp.isometry_single (p := 1) i.val).continuous.comp (continuous_apply i)

theorem l1Extend_prefix (m : ℕ) (x : lp (fun _ : ℕ => ℝ) 1) :
    l1Extend m (fun i => x i.val) = l1Truncate m x := by
  unfold l1Extend l1Truncate
  exact Fin.sum_univ_eq_sum_range (fun i => lp.single 1 i (x i)) m


theorem prefixMass_succ {d : ℕ} (t : Fin d → ℝ) (i : Fin d) :
    prefixMass t (i.val + 1) = prefixMass t i.val + t i := by
  classical
  unfold prefixMass
  have hi : (∑ j : Fin d, if j = i then t j else 0) = t i := by simp
  rw [← hi, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases hji : j = i
  · subst j
    simp
  · have hv : j.val ≠ i.val := fun h => hji (Fin.ext h)
    have heq : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [heq, hji]

theorem sizeBiasWeight_cons_zero {d : ℕ} (r x : ℝ) (t : Fin d → ℝ) :
    sizeBiasWeight r (Fin.cons x t) 0 = x / r := by
  simp [sizeBiasWeight]

theorem sizeBiasWeight_cons_succ {d : ℕ} (r x : ℝ) (t : Fin d → ℝ) (i : Fin d) :
    sizeBiasWeight r (Fin.cons x t) i.succ = sizeBiasWeight (r - x) t i := by
  simp [sizeBiasWeight, prefixMass_cons, sub_sub]

theorem sizeBiasWeight_mem_Ioo {d : ℕ} {r : ℝ} {t : Fin d → ℝ}
    (ht : OpenSimplex r t) (i : Fin d) :
    sizeBiasWeight r t i ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpos := sub_pos.mpr (prefixMass_lt_of_openSimplex ht i.isLt.le)
  have hnext := prefixMass_lt_of_openSimplex ht (Nat.succ_le_of_lt i.isLt)
  rw [prefixMass_succ t i] at hnext
  exact ⟨div_pos (ht.1 i) hpos, (div_lt_one hpos).mpr (by linarith)⟩

/-- Fold the successive independent proportions into absolute masses. -/
noncomputable def unfoldStick : (d : ℕ) → ℝ → (Fin d → ℝ) → (Fin d → ℝ)
  | 0, _, _ => Fin.elim0
  | d + 1, r, u =>
    Fin.cons (r * u 0) (unfoldStick d (r - r * u 0) (Fin.tail u))

theorem unfoldStick_mem_openSimplex (d : ℕ) {r : ℝ} (hr : 0 < r)
    (u : Fin d → ℝ) (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) :
    OpenSimplex r (unfoldStick d r u) := by
  induction d generalizing r with
  | zero => simp [OpenSimplex, hr]
  | succ d ih =>
    rw [unfoldStick, openSimplex_cons]
    exact ⟨mul_pos hr (hu 0).1,
      ih (sub_pos.mpr (mul_lt_of_lt_one_right hr (hu 0).2)) _ (fun i => hu i.succ)⟩

theorem sizeBiasWeight_unfoldStick (d : ℕ) {r : ℝ} (hr : 0 < r)
    (u : Fin d → ℝ) (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) :
    sizeBiasWeight r (unfoldStick d r u) = u := by
  induction d generalizing r with
  | zero => exact Subsingleton.elim _ _
  | succ d ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [unfoldStick, sizeBiasWeight_cons_zero]
      exact mul_div_cancel_left₀ _ hr.ne'
    · rw [unfoldStick, sizeBiasWeight_cons_succ]
      have h := ih (sub_pos.mpr (mul_lt_of_lt_one_right hr (hu 0).2))
        (Fin.tail u) (fun j => hu j.succ)
      exact congrFun h j

theorem unfoldStick_sizeBiasWeight (d : ℕ) {r : ℝ} (hr : 0 < r)
    (t : Fin d → ℝ) (ht : OpenSimplex r t) :
    unfoldStick d r (sizeBiasWeight r t) = t := by
  induction d generalizing r with
  | zero => exact Subsingleton.elim _ _
  | succ d ih =>
    rw [← Fin.cons_self_tail t] at ht ⊢
    obtain ⟨hhead, htail⟩ := openSimplex_cons.mp ht
    have hpositive : 0 < r - t 0 :=
      lt_of_le_of_lt (Finset.sum_nonneg fun i _ => (htail.1 i).le) htail.2
    have hfirst : r * sizeBiasWeight r (Fin.cons (t 0) (Fin.tail t)) 0 = t 0 := by
      rw [sizeBiasWeight_cons_zero, mul_comm, div_mul_cancel₀ _ hr.ne']
    have hrest : Fin.tail (sizeBiasWeight r (Fin.cons (t 0) (Fin.tail t))) =
        sizeBiasWeight (r - t 0) (Fin.tail t) := by
      funext i
      exact sizeBiasWeight_cons_succ _ _ _ _
    rw [unfoldStick, hfirst, hrest, ih hpositive (Fin.tail t) htail]

/-- The folded stick coordinates give a bijection between the open cube and
the open simplex of available mass r. -/
noncomputable def stickEquiv (d : ℕ) {r : ℝ} (hr : 0 < r) :
    {u : Fin d → ℝ // ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1} ≃
      {t : Fin d → ℝ // OpenSimplex r t} where
  toFun u := ⟨unfoldStick d r u.1, unfoldStick_mem_openSimplex d hr u.1 u.2⟩
  invFun t := ⟨sizeBiasWeight r t.1, sizeBiasWeight_mem_Ioo t.2⟩
  left_inv u := Subtype.ext (sizeBiasWeight_unfoldStick d hr u.1 u.2)
  right_inv t := Subtype.ext (unfoldStick_sizeBiasWeight d hr t.1 t.2)

end FareyGoldbach.GoldbachComplementsPD1.StickDensity

namespace FareyGoldbach.GoldbachComplementsPD1.InnerBoxes

open Filter MeasureTheory
open scoped ENNReal BigOperators Topology BoundedContinuousFunction

/-- The ambient space of decreasing logarithmic factor vectors. -/
abbrev L1 := lp (fun _ : ℕ => ℝ) 1

noncomputable instance : MeasurableSpace L1 := borel L1
instance : BorelSpace L1 := ⟨rfl⟩

private theorem continuous_coordinate (i : ℕ) : Continuous fun x : L1 => x i :=
  (lp.lipschitzWith_one_eval (E := fun _ : ℕ => ℝ) 1 i).continuous

/-- Norm one equals total mass one for a nonnegative vector. -/
def FullMass (x : L1) : Prop := (∀ i, 0 ≤ x i) ∧ ‖x‖ = 1

/-- Keep precisely the first k coordinates, with zeros after k. -/
noncomputable def l1Prefix (k : ℕ) (x : L1) : L1 :=
  ∑ i ∈ Finset.range k, lp.single 1 i (x i)

theorem continuous_prefix (k : ℕ) : Continuous (l1Prefix k) := by
  unfold l1Prefix
  exact continuous_finsetSum _ fun i _ =>
    (lp.singleContinuousLinearMap ℝ _ 1 i).continuous.comp
      (continuous_coordinate i)

theorem prefix_apply_lt (k i : ℕ) (hi : i < k) (x : L1) :
    l1Prefix k x i = x i := by
  classical
  simp only [l1Prefix, lp.coeFn_sum, Finset.sum_apply, lp.single_apply, Pi.single_apply,
    Finset.sum_ite_eq, Finset.mem_range, hi, ite_true]

theorem norm_tail_eq (k : ℕ) {x : L1} (hx : FullMass x) :
    ‖x - l1Prefix k x‖ = 1 - ∑ i ∈ Finset.range k, x i := by
  simpa [l1Prefix, hx.2, Real.norm_eq_abs, abs_of_nonneg (hx.1 _)] using
    (lp.norm_compl_sum_single (p := 1) (by norm_num) x (Finset.range k))

theorem finite_tail_le (k : ℕ) {x y : L1} (hx : FullMass x) (hy : FullMass y) :
    ‖x - l1Prefix k x‖ ≤ ‖y - l1Prefix k y‖ +
      ∑ i ∈ Finset.range k, |x i - y i| := by
  rw [norm_tail_eq k hx, norm_tail_eq k hy]
  have h := Finset.sum_le_sum
    (s := Finset.range k) (f := fun i => y i - x i)
    (g := fun i => |x i - y i|) (fun i _ => by linarith only [neg_le_abs (x i - y i)])
  rw [Finset.sum_sub_distrib] at h
  linarith

private def coordinateMass (k : ℕ) (x : L1) : ℝ := ∑ i ∈ Finset.range k, x i

private theorem continuous_coordinateMass (k : ℕ) : Continuous (coordinateMass k) := by
  exact continuous_finsetSum _ fun i _ => continuous_coordinate i

private theorem continuous_clip : Continuous (fun z : ℝ => 1 - min 1 (max 0 z)) := by
  fun_prop

private noncomputable def tailProbe (k : ℕ) : (BoundedContinuousFunction L1 ℝ) where
  toFun x := 1 - min 1 (max 0 (coordinateMass k x))
  continuous_toFun :=
    continuous_clip.comp (continuous_coordinateMass k)
  map_bounded' := ⟨1, fun x y => by
    simp only [Real.dist_eq, abs_le]
    have H (z : L1) : 0 ≤ min 1 (max 0 (coordinateMass k z)) :=
      le_min (by norm_num) (le_max_left _ _)
    have H' (z : L1) : min 1 (max 0 (coordinateMass k z)) ≤ 1 := min_le_left _ _
    constructor <;> linarith [H x, H y, H' x, H' y]⟩

private theorem tailProbe_bounds (k : ℕ) (x : L1) :
    0 ≤ tailProbe k x ∧ tailProbe k x ≤ 1 := by
  change 0 ≤ 1 - min 1 (max 0 (coordinateMass k x)) ∧
    1 - min 1 (max 0 (coordinateMass k x)) ≤ 1
  exact ⟨sub_nonneg.mpr (min_le_left _ _),
    sub_le_self _ (le_min (by norm_num) (le_max_left _ _))⟩

private theorem tailProbe_prefix (k : ℕ) (x : L1) :
    tailProbe k (l1Prefix k x) = tailProbe k x := by
  change 1 - min 1 (max 0 (coordinateMass k (l1Prefix k x))) =
    1 - min 1 (max 0 (coordinateMass k x))
  have : coordinateMass k (l1Prefix k x) = coordinateMass k x :=
    Finset.sum_congr rfl fun i hi => prefix_apply_lt k i (Finset.mem_range.mp hi) x
  rw [this]

private theorem tailProbe_eq (k : ℕ) {x : L1} (hx : FullMass x) :
    tailProbe k x = ‖x - l1Prefix k x‖ := by
  have hm₀ : 0 ≤ coordinateMass k x := Finset.sum_nonneg fun i _ => hx.1 i
  have hm₁ : coordinateMass k x ≤ 1 := by
    have h := norm_nonneg (x - l1Prefix k x)
    rw [norm_tail_eq k hx] at h
    exact sub_nonneg.mp h
  change 1 - min 1 (max 0 (coordinateMass k x)) = ‖x - l1Prefix k x‖
  rw [max_eq_right hm₀, min_eq_right hm₁, norm_tail_eq k hx]
  rfl

private theorem tendsto_tailProbe (x : L1) (hx : FullMass x) :
    Tendsto (fun k => tailProbe k x) atTop (𝓝 0) := by
  have h : HasSum (fun i : ℕ => x i) 1 := by
    simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (hx.1 _), hx.2] using
      (lp.hasSum_norm (p := 1) (by norm_num) x)
  have hh : Tendsto (coordinateMass · x) atTop (𝓝 1) := h.tendsto_sum_nat
  have hc : Continuous (fun z : ℝ => 1 - min 1 (max 0 z)) := by fun_prop
  have hh' := hc.tendsto 1
  simpa [tailProbe, Function.comp_def] using hh'.comp hh

/-- Fixed-coordinate weak convergence in the canonical zero-padded embeddings. -/
def FiniteDimWeak {ι : Type*} (l : Filter ι)
    (μs : ι → ProbabilityMeasure L1) (μ : ProbabilityMeasure L1) : Prop :=
  ∀ k (f : (BoundedContinuousFunction L1 ℝ)),
    Tendsto (fun i => ∫ x, f (l1Prefix k x) ∂(μs i : Measure L1)) l
      (𝓝 (∫ x, f (l1Prefix k x) ∂(μ : Measure L1)))

private theorem tail_integral_zero (μ : ProbabilityMeasure L1)
    (hμ : ∀ᵐ x ∂(μ : Measure L1), FullMass x) :
    Tendsto (fun k => ∫ x, tailProbe k x ∂(μ : Measure L1)) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence
    (μ := (μ : Measure L1)) (F := fun k x => tailProbe k x) (f := fun _ => 0)
    (fun _ => (1 : ℝ))
    (fun k => (tailProbe k).continuous.measurable.aestronglyMeasurable)
    (integrable_const 1)
    (fun k => Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (tailProbe_bounds k x).1] using
        (tailProbe_bounds k x).2)
    (hμ.mono tendsto_tailProbe)
  simpa using h

private theorem integral_approximation (μ : ProbabilityMeasure L1)
    (hμ : ∀ᵐ x ∂(μ : Measure L1), FullMass x)
    (k : ℕ) (f : (BoundedContinuousFunction L1 ℝ)) {K : NNReal} (hf : LipschitzWith K f) :
    dist (∫ x, f x ∂(μ : Measure L1)) (∫ x, f (l1Prefix k x) ∂(μ : Measure L1))
      ≤ (K : ℝ) * ∫ x, tailProbe k x ∂(μ : Measure L1) := by
  have hi : Integrable (fun x => f x) (μ : Measure L1) := f.integrable _
  have hip : Integrable (fun x => f (l1Prefix k x)) (μ : Measure L1) :=
    (f.compContinuous ⟨l1Prefix k, continuous_prefix k⟩).integrable _
  have hit : Integrable (fun x => (K : ℝ) * tailProbe k x) (μ : Measure L1) :=
    ((tailProbe k).integrable _).const_mul _
  rw [Real.dist_eq, ← integral_sub hi hip, ← integral_const_mul]
  calc
    |∫ x, f x - f (l1Prefix k x) ∂(μ : Measure L1)| ≤
        ∫ x, ‖f x - f (l1Prefix k x)‖ ∂(μ : Measure L1) := by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (μ := (μ : Measure L1))
              (f := fun x => f x - f (l1Prefix k x)))
    _ ≤ _ := integral_mono_ae (hi.sub hip).norm hit (hμ.mono fun x hx => by
      simpa [dist_eq_norm, tailProbe_eq k hx] using hf.dist_le_mul x (l1Prefix k x))

/-- A full-mass finite-coordinate weak limit is weak in the norm topology of ℓ¹. -/
theorem weak_of_finiteDimWeak {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μs : ι → ProbabilityMeasure L1} {μ : ProbabilityMeasure L1}
    (hμs : ∀ i, ∀ᵐ x ∂(μs i : Measure L1), FullMass x)
    (hμ : ∀ᵐ x ∂(μ : Measure L1), FullMass x)
    (hfin : FiniteDimWeak l μs μ) : Tendsto μs l (𝓝 μ) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hfBound hfLip
  obtain ⟨K, hK⟩ := hfLip
  let F : BoundedContinuousFunction L1 ℝ := ⟨⟨f, hK.continuous⟩, hfBound⟩
  change Tendsto (fun i => ∫ x, F x ∂(μs i : Measure L1)) l
    (𝓝 (∫ x, F x ∂(μ : Measure L1)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / (8 * (1 + (K : ℝ)))
  have hKN : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hδ : 0 < δ := by positivity
  have hsmall : (K : ℝ) * δ ≤ ε / 8 := by
    dsimp [δ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (1 + (K : ℝ)))]
    nlinarith
  obtain ⟨k, hk⟩ : ∃ k, (∫ x, tailProbe k x ∂(μ : Measure L1)) < δ := by
    have h := (Metric.tendsto_atTop.1 (tail_integral_zero μ hμ)) δ hδ
    obtain ⟨k, hk⟩ := h
    refine ⟨k, (le_abs_self _).trans_lt ?_⟩
    simpa [Real.dist_eq] using hk k le_rfl
  have ht : Tendsto (fun i => ∫ x, tailProbe k x ∂(μs i : Measure L1)) l
      (𝓝 (∫ x, tailProbe k x ∂(μ : Measure L1))) := by
    simpa only [tailProbe_prefix] using hfin k (tailProbe k)
  filter_upwards [(Metric.tendsto_nhds.1 (hfin k F)) (ε / 4) (by positivity),
    ht.eventually (gt_mem_nhds (by linarith : (∫ x, tailProbe k x ∂(μ : Measure L1)) < 2*δ))]
    with i hi hit
  have h1 := integral_approximation (μs i) (hμs i) k F hK
  have h2 := integral_approximation μ hμ k F hK
  calc
    _ ≤ dist (∫ x, F x ∂(μs i : Measure L1))
          (∫ x, F (l1Prefix k x) ∂(μs i : Measure L1)) +
        dist (∫ x, F (l1Prefix k x) ∂(μs i : Measure L1))
          (∫ x, F (l1Prefix k x) ∂(μ : Measure L1)) +
        dist (∫ x, F (l1Prefix k x) ∂(μ : Measure L1))
          (∫ x, F x ∂(μ : Measure L1)) := dist_triangle4 _ _ _ _
    _ < ε := by
      rw [dist_comm (∫ x, F (l1Prefix k x) ∂(μ : Measure L1))]
      have hK1 := mul_le_mul_of_nonneg_left (le_of_lt hit) hKN
      have hK2 := mul_le_mul_of_nonneg_left (le_of_lt hk) hKN
      linarith


/-- Uniform eventuality over all even centers. -/
def evenCenters : Filter ℕ := atTop ⊓ 𝓟 {N | Even N}

theorem eventually_evenCenters {P : ℕ → Prop} :
    (∀ᶠ N in evenCenters, P N) ↔ ∃ T, ∀ N ≥ T, Even N → P N := by
  rw [evenCenters, Filter.eventually_inf_principal, Filter.eventually_atTop]
  rfl

theorem tendsto_evenCenters_iff {α : Type*} [PseudoMetricSpace α]
    {f : ℕ → α} {a : α} :
    Tendsto f evenCenters (𝓝 a) ↔
      ∀ ε > 0, ∃ T, ∀ N ≥ T, Even N → dist (f N) a < ε := by
  rw [Metric.tendsto_nhds]
  simp only [eventually_evenCenters]

theorem tendsto_comp_even {α : Type*} [TopologicalSpace α] {f : ℕ → α} {a : α}
    (h : Tendsto f evenCenters (𝓝 a)) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (heven : ∀ᶠ k in atTop, Even (N k)) :
    Tendsto (fun k => f (N k)) atTop (𝓝 a) := by
  apply h.comp
  rw [evenCenters, tendsto_inf, tendsto_principal]
  exact ⟨hN, heven⟩

/-- This rate includes the factor proportional to the reciprocal roughness exponent. -/
noncomputable def sieveRate (h : ℕ) : ℝ :=
  (4 * (2 * ((h : ℝ) + 1)) + 3) * Real.exp (-(2 * ((h : ℝ) + 1)))

theorem sieveRate_tendsto_zero : Tendsto sieveRate atTop (𝓝 0) := by
  have hi : Tendsto (fun h : ℕ => 2 * ((h : ℝ) + 1)) atTop atTop := by
    refine tendsto_atTop_mono (fun h => ?_) (tendsto_natCast_atTop_atTop : Tendsto
      (fun h : ℕ => (h : ℝ)) atTop atTop)
    linarith [Nat.cast_nonneg (α := ℝ) h]
  have h₁ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hi
  have h₀ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hi
  convert (h₁.const_mul 4).add (h₀.const_mul 3) using 1
  · ext h
    dsimp [sieveRate, Function.comp_def]
    simp only [pow_one, pow_zero, one_mul]
    ring
  · norm_num

/-- The variance-to-error cost of b + 1 independently marked systems. -/
noncomputable def markRate (b : ℕ) : ℝ := Real.sqrt (((b : ℝ) + 1)⁻¹)

theorem markRate_tendsto_zero : Tendsto markRate atTop (𝓝 0) := by
  have h : Tendsto (fun b : ℕ => (b : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun b => by linarith) tendsto_natCast_atTop_atTop
  have hi := tendsto_inv_atTop_zero.comp h
  unfold markRate
  simpa only [Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hi

/-- Error ledger after block sieving, marked de-weighting and endpoint removal. -/
structure FourStageBounds
    (unweighted : ℕ → ℝ) (interior : ℝ → ℕ → ℝ)
    (marked : ℝ → ℕ → ℕ → ℕ → ℝ) : Prop where
  strips : ∃ C : ℝ, 0 ≤ C ∧ ∀ η, 0 < η → η < 1/4 → ∀ δ > 0,
    ∀ᶠ N in evenCenters, |unweighted N - interior η N| ≤ C * η + δ
  sieve : ∃ C : ℝ, 0 ≤ C ∧ ∀ η, 0 < η → η < 1/4 → ∀ h b : ℕ, ∀ δ > 0,
    ∀ᶠ N in evenCenters, |marked η h b N| ≤ C * sieveRate h + δ
  variance : ∀ η, 0 < η → η < 1/4 → ∀ h : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ b : ℕ, ∀ δ > 0, ∀ᶠ N in evenCenters,
      |interior η N - marked η h b N| ≤ C * markRate b + δ

/-- The threshold is chosen after η, depth h and bank count b. The bound holds at every
even N beyond that threshold. The coefficient of the variance loss may depend on h. -/
theorem fourStage_tendsto {unweighted : ℕ → ℝ} {interior : ℝ → ℕ → ℝ}
    {marked : ℝ → ℕ → ℕ → ℕ → ℝ} (H : FourStageBounds unweighted interior marked) :
    Tendsto unweighted evenCenters (𝓝 0) := by
  obtain ⟨C, hC, hstrip⟩ := H.strips
  obtain ⟨D, _hD, hsieve⟩ := H.sieve
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let η : ℝ := min (1/8) (δ / (C + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hη' : η < 1/4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hCη : C * η ≤ δ := by
    have hh := mul_le_mul_of_nonneg_left
      (min_le_right (1/8 : ℝ) (δ / (C + 1))) hC
    have hh' : C * (δ / (C + 1)) ≤ δ := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < C + 1)]
      nlinarith
    exact hh.trans hh'
  have hS : Tendsto (fun h => D * sieveRate h) atTop (𝓝 0) := by
    simpa using sieveRate_tendsto_zero.const_mul D
  obtain ⟨h, hh⟩ := (Metric.tendsto_atTop.1 hS) δ hδ
  have hh' : D * sieveRate h ≤ δ := (le_abs_self _).trans
    (by simpa [Real.dist_eq] using (hh h le_rfl).le)
  obtain ⟨C', _, hvar⟩ := H.variance η hη hη' h
  have hV : Tendsto (fun b => C' * markRate b) atTop (𝓝 0) := by
    simpa using markRate_tendsto_zero.const_mul C'
  obtain ⟨b, hb⟩ := (Metric.tendsto_atTop.1 hV) δ hδ
  have hb' : C' * markRate b ≤ δ := (le_abs_self _).trans
    (by simpa [Real.dist_eq] using (hb b le_rfl).le)
  filter_upwards [hstrip η hη hη' δ hδ, hsieve η hη hη' h b δ hδ, hvar b δ hδ]
    with N h₁ h₂ h₃
  simp only [Real.dist_eq, sub_zero]
  have htri := abs_add_le (unweighted N - interior η N)
    ((interior η N - marked η h b N) + marked η h b N)
  have htri' := abs_add_le (interior η N - marked η h b N) (marked η h b N)
  have heq : unweighted N - interior η N +
      (interior η N - marked η h b N + marked η h b N) = unweighted N := by ring
  rw [heq] at htri
  have hrel : δ = ε / 8 := rfl
  linarith [htri, htri', hCη, hh', hb']

/-- Finite Cauchy--Schwarz for removal of a mark, with the square moment retained. -/
theorem finite_deweight {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f W : ι → ℝ) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ i ∈ s, |f i| ≤ B) :
    |𝔼 i ∈ s, f i * (W i - 1)| ≤ B * Real.sqrt (𝔼 i ∈ s, (W i - 1)^2) := by
  have hF : (𝔼 i ∈ s, f i ^ 2) ≤ B ^ 2 := by
    rw [← Finset.expect_const (s := s) hs (B ^ 2)]
    apply Finset.expect_le_expect
    intro i hi
    nlinarith [abs_nonneg (f i), sq_abs (f i), hf i hi,
      mul_nonneg (sub_nonneg.mpr (hf i hi)) (add_nonneg (abs_nonneg (f i)) hB)]
  have hW : 0 ≤ (𝔼 i ∈ s, (W i - 1) ^ 2) :=
    Finset.expect_nonneg fun i _ => sq_nonneg _
  have hcs := Finset.expect_mul_sq_le_sq_mul_sq s f (fun i => W i - 1)
  have hh := hcs.trans (mul_le_mul_of_nonneg_right hF hW)
  have hr := Real.sq_sqrt hW
  have hp : 0 ≤ B * Real.sqrt (𝔼 i ∈ s, (W i - 1)^2) :=
    mul_nonneg hB (Real.sqrt_nonneg _)
  rw [abs_le]
  apply abs_le_of_sq_le_sq' ?_ hp
  rwa [mul_pow, hr]

/-- Uniform laws about endpoint strips of the prime sample. -/
def PrimeNumberTheoremStrip (stripMass : ℝ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ η, 0 < η → η < 1/4 → ∀ δ > 0,
    ∀ᶠ N in evenCenters, stripMass η N ≤ C * η + δ

/-- The primitive Dirichlet L-function assertion, with the principal pole excluded. -/
def ZeroFreeHalfPlaneInput (σ : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ s : ℂ, σ < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0

/-- The graph and block-sieve input at the marked, centered-reflection stage.
The two analytic assertions used here are the marked correlation error and the
variance error after transfer from the prime-group model. -/
structure ReflectedGraphInputs
    (σ : ℝ) (interior : ℝ → ℕ → ℝ) (marked : ℝ → ℕ → ℕ → ℕ → ℝ) : Prop where
  markedEstimate : ZeroFreeHalfPlaneInput σ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η, 0 < η → η < 1/4 → ∀ h b : ℕ, ∀ δ > 0,
    ∀ᶠ N in evenCenters, |marked η h b N| ≤ C * sieveRate h + δ
  varianceEstimate : ∀ η, 0 < η → η < 1/4 → ∀ h : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ b : ℕ, ∀ δ > 0, ∀ᶠ N in evenCenters,
      |interior η N - marked η h b N| ≤ C * markRate b + δ

theorem centered_limit_of_reflection
    {σ : ℝ} {f : ℕ → ℝ} {interior stripMass : ℝ → ℕ → ℝ}
    {marked : ℝ → ℕ → ℕ → ℕ → ℝ}
    (hσ : ZeroFreeHalfPlaneInput σ) (hGraph : ReflectedGraphInputs σ interior marked)
    (hPNT : PrimeNumberTheoremStrip stripMass) {B : ℝ} (hB : 0 ≤ B)
    (hCutoff : ∀ η, 0 < η → η < 1/4 → ∀ᶠ N in evenCenters,
      |f N - interior η N| ≤ B * stripMass η N) :
    Tendsto f evenCenters (𝓝 0) := by
  apply fourStage_tendsto (interior := interior) (marked := marked)
  refine ⟨?_, hGraph.markedEstimate hσ, hGraph.varianceEstimate⟩
  obtain ⟨C, hC, hPNT⟩ := hPNT
  refine ⟨B * C, mul_nonneg hB hC, fun η hη hη' δ hδ => ?_⟩
  have hdel : 0 < δ / (B + 1) := by positivity
  filter_upwards [hCutoff η hη hη', hPNT η hη hη' (δ / (B + 1)) hdel] with N h1 h2
  have hh := h1.trans (mul_le_mul_of_nonneg_left h2 hB)
  have hb : B * (δ / (B + 1)) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < B + 1)]
    nlinarith
  linarith


/-- The primes strictly below the center. -/
def primeSample (N : ℕ) : Finset ℕ := (Finset.range N).filter Nat.Prime

theorem mem_primeSample {N p : ℕ} :
    p ∈ primeSample N ↔ p < N ∧ Nat.Prime p := by simp [primeSample]

theorem primeSample_nonempty {N : ℕ} (hN : 2 < N) : (primeSample N).Nonempty :=
  ⟨2, mem_primeSample.mpr ⟨hN, Nat.prime_two⟩⟩

/-- The descending prime factors, with the conventional padding by one. -/
def factorAt (u i : ℕ) : ℕ := u.primeFactorsList.reverse.getD i 1

theorem factorAt_pos (u i : ℕ) : 0 < factorAt u i := by
  unfold factorAt
  by_cases hi : i < u.primeFactorsList.reverse.length
  · rw [List.getD_eq_getElem _ 1 hi]
    exact Nat.pos_of_mem_primeFactorsList (n := u) (List.mem_reverse.mp (List.getElem_mem hi))
  · rw [List.getD_eq_default _ 1 (Nat.le_of_not_gt hi)]
    omega

theorem antitone_factorAt (u : ℕ) : Antitone (factorAt u) := by
  intro i j hij
  unfold factorAt
  by_cases hj : j < u.primeFactorsList.reverse.length
  · have hi : i < u.primeFactorsList.reverse.length := hij.trans_lt hj
    have hp := (Nat.primeFactorsList_sorted u).pairwise
    have hpr : u.primeFactorsList.reverse.Pairwise (· ≥ ·) :=
      List.pairwise_reverse.mpr hp
    rw [List.getD_eq_getElem _ 1 hi, List.getD_eq_getElem _ 1 hj]
    rcases hij.eq_or_lt with h | h
    · subst j
      rfl
    · exact List.pairwise_iff_getElem.mp hpr _ _ hi hj h
  · rw [List.getD_eq_default _ 1 (Nat.le_of_not_gt hj)]
    exact factorAt_pos u i

/-- The unnormalized sum of the logarithmic factors as a finitely supported ℓ¹ vector. -/
noncomputable def factorLogs (u : ℕ) : L1 :=
  ∑ i ∈ Finset.range u.primeFactorsList.length, lp.single 1 i (Real.log (factorAt u i))

theorem factorLogs_apply (u i : ℕ) :
    factorLogs u i = Real.log (factorAt u i) := by
  classical
  by_cases hi : i < u.primeFactorsList.length
  · simp only [factorLogs, lp.coeFn_sum, Finset.sum_apply, lp.single_apply, Pi.single_apply,
      Finset.sum_ite_eq, Finset.mem_range, hi, ite_true]
  · have hi' : u.primeFactorsList.reverse.length ≤ i := by
      simpa using Nat.le_of_not_gt hi
    simp only [factorLogs, lp.coeFn_sum, Finset.sum_apply, lp.single_apply, Pi.single_apply,
      Finset.sum_ite_eq, Finset.mem_range, hi, ite_false, factorAt, List.getD_eq_default _ 1 hi',
      Nat.cast_one, Real.log_one]

theorem factorLogs_nonneg (u i : ℕ) : 0 ≤ factorLogs u i := by
  rw [factorLogs_apply]
  exact Real.log_natCast_nonneg _

theorem antitone_factorLogs (u : ℕ) : Antitone (fun i => factorLogs u i) := by
  intro i j hij
  simp only [factorLogs_apply]
  exact Real.log_le_log (by exact_mod_cast factorAt_pos u j) (by exact_mod_cast antitone_factorAt u hij)

theorem factorLogs_norm (u : ℕ) (hu : u ≠ 0) : ‖factorLogs u‖ = Real.log u := by
  let l := u.primeFactorsList.reverse
  have hprod : (l.map (fun q : ℕ => (q : ℝ))).prod = (u : ℝ) := by
    have h (t : List ℕ) : (t.map (fun q : ℕ => (q : ℝ))).prod = (t.prod : ℝ) := by
      induction t with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.prod_cons, Nat.cast_mul, ih]
    rw [h, show l.prod = u by simpa [l] using Nat.prod_primeFactorsList hu]
  have hnz : ∀ x ∈ l.map (fun q : ℕ => (q : ℝ)), x ≠ 0 := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    have hp : 0 < q := Nat.pos_of_mem_primeFactorsList (n := u) (List.mem_reverse.mp hq)
    exact_mod_cast hp.ne'
  have hlog := Real.log_list_prod hnz
  rw [hprod, List.map_map] at hlog
  simp only [Function.comp_def] at hlog
  have hsum :
      ∑ i ∈ Finset.range u.primeFactorsList.length, Real.log (factorAt u i) =
        (l.map (fun q : ℕ => Real.log (q : ℝ))).sum := by
    rw [show u.primeFactorsList.length = l.length by simp [l], ← Fin.sum_univ_eq_sum_range]
    have H := congrArg List.sum
      (List.ofFn_getElem_eq_map l (fun q : ℕ => Real.log (q : ℝ)))
    rw [List.sum_ofFn] at H
    rw [← H]
    refine Finset.sum_congr rfl fun i _ => ?_
    change Real.log (l.getD (↑i : ℕ) 1 : ℝ) = _
    rw [List.getD_eq_getElem l 1 i.isLt]
  rw [← hsum] at hlog
  rw [factorLogs]
  have H := lp.norm_sum_single (p := 1) (by norm_num)
    (fun i : ℕ => Real.log (factorAt u i)) (Finset.range u.primeFactorsList.length)
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_natCast_nonneg (factorAt u _)), ← hlog] using H

/-- The full-mass normalization, including the one-atom convention at u ≤ 1. -/
noncomputable def fullFactorVector (u : ℕ) : L1 :=
  if 1 < u then (Real.log (u : ℝ))⁻¹ • factorLogs u else lp.single 1 0 1

/-- The log-center normalization appearing in the statement of the theorem. -/
noncomputable def goldbachVector (N p : ℕ) : L1 :=
  (Real.log (N : ℝ))⁻¹ • factorLogs (N - p)

theorem fullFactorVector_fullMass (u : ℕ) : FullMass (fullFactorVector u) := by
  unfold fullFactorVector
  split_ifs with hu
  · have hlog : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast hu)
    constructor
    · intro i
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hlog.le) (factorLogs_nonneg u i)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hlog.le),
        factorLogs_norm u (by omega), inv_mul_cancel₀ hlog.ne']
  · constructor
    · intro i
      simp only [lp.single_apply, Pi.single_apply]
      split <;> norm_num
    · simp [lp.norm_single (show (0 : ℝ≥0∞) < 1 by norm_num)]

theorem fullFactorVector_antitone (u : ℕ) : Antitone (fun i => fullFactorVector u i) := by
  intro i j hij
  unfold fullFactorVector
  split_ifs with hu
  · simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (antitone_factorLogs u hij)
      (inv_nonneg.mpr (Real.log_natCast_nonneg _))
  · simp only [lp.single_apply, Pi.single_apply]
    split_ifs <;> norm_num
    omega

theorem goldbachVector_apply (N p i : ℕ) :
    goldbachVector N p i = Real.log (factorAt (N-p) i) / Real.log (N : ℝ) := by
  rw [goldbachVector, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, factorLogs_apply, div_eq_mul_inv, mul_comm]

theorem goldbachVector_scale {N p : ℕ} (hp : p < N) :
    goldbachVector N p =
      (Real.log ((N-p : ℕ) : ℝ) / Real.log (N : ℝ)) • fullFactorVector (N-p) := by
  unfold goldbachVector fullFactorVector
  split_ifs with hu
  · have hl : 0 < Real.log ((N-p : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast hu)
    rw [smul_smul]
    congr 1
    field_simp
  · have hh : N-p = 1 := by omega
    simp [hh, factorLogs]

theorem goldbachVector_dist {N p : ℕ} (hN : 1 < N) (hp : p < N) :
    dist (goldbachVector N p) (fullFactorVector (N-p)) =
      1 - Real.log ((N-p : ℕ) : ℝ) / Real.log (N : ℝ) := by
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hle : Real.log ((N-p : ℕ) : ℝ) / Real.log (N : ℝ) ≤ 1 := by
    apply (div_le_one hl).mpr
    exact Real.log_le_log (by exact_mod_cast Nat.sub_pos_of_lt hp) (by exact_mod_cast Nat.sub_le N p)
  let c := Real.log ((N-p : ℕ) : ℝ) / Real.log (N : ℝ)
  let y := fullFactorVector (N-p)
  have hsub : c • y - y = (c - 1) • y := by rw [sub_smul, one_smul]
  rw [dist_eq_norm, goldbachVector_scale hp]
  change ‖c • y - y‖ = 1 - c
  rw [hsub, norm_smul, (fullFactorVector_fullMass _).2, mul_one, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hle)]
  ring

end FareyGoldbach.GoldbachComplementsPD1.InnerBoxes


namespace FareyGoldbach.GoldbachComplementsPD1.BoxCRT

open scoped BigOperators

noncomputable def occurrenceBoxes {ι : Type*} [Fintype ι] {d : ℕ}
    (test : Fin d → ι → Prop) : Finset (Fin d ↪ ι) := by
  classical
  exact Finset.univ.filter fun e ↦ ∀ i, test i (e i)

lemma fStar_le_occurrenceBoxes {d : ℕ} (B : InnerBox d) (N u : ℕ) (hu : u ≠ 0)
    (L : List ℕ) (hL : L.Perm u.primeFactorsList)
    (test : Fin d → Fin L.length → Prop)
    (hslot : ∀ i (p : Fin (N+1)), p ∈ band B N i →
      ∀ j, L.get j = p.val → test i j) :
    fStar B N u ≤ (occurrenceBoxes test).card := by
  classical
  let A := countedTuples B N u
  have raw (q : ↥A) : q.val ∈ rawTuples B N :=
    (mem_puncturedTuples.mp (Finset.mem_filter.mp q.property).1).1
  have find (q : ↥A) (i : Fin d) : ∃ j : Fin L.length, L.get j = (q.val i).val := by
    apply List.mem_iff_get.mp
    apply hL.mem_iff.mpr
    apply (Nat.mem_primeFactorsList_iff_dvd hu (rawTuple_prime (raw q) i)).mpr
    exact (tupleFactor_dvd q.val i).trans (Finset.mem_filter.mp q.property).2
  let index (q : ↥A) (i : Fin d) := Classical.choose (find q i)
  have index_eq (q : ↥A) (i : Fin d) : L.get (index q i) = (q.val i).val :=
    Classical.choose_spec (find q i)
  let emb (q : ↥A) : Fin d ↪ Fin L.length :=
    ⟨index q, fun i j hij ↦ (mem_rawTuples.mp (raw q)).1
      (Fin.ext ((index_eq q i).symm.trans ((congrArg L.get hij).trans (index_eq q j))))⟩
  let f (q : ↥A) : ↥(occurrenceBoxes test) := ⟨emb q, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun i ↦ hslot i (q.val i) ((mem_rawTuples.mp (raw q)).2 i)
      (index q i) (index_eq q i)⟩⟩
  refine Finset.card_le_card_of_injective (f := f) ?_
  intro q r h
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact (index_eq q i).symm.trans ((congrArg (fun b : ↥(occurrenceBoxes test) ↦
    L.get (b.val i)) h).trans (index_eq r i))

noncomputable def puncturedBand {d : ℕ} (B : InnerBox d) (N : ℕ) (i : Fin d) :
    Finset (Fin (N+1)) := (band B N i).filter fun p ↦ ¬p.val ∣ N

lemma CN_eq_puncturedBand_prod {d : ℕ} (B : InnerBox d) (N : ℕ)
    (hS : Pairwise fun i j ↦ Disjoint (band B N i) (band B N j)) :
    CN B N = ∏ i, ∑ p ∈ puncturedBand B N i, (p.val : ℝ)⁻¹ := by
  classical
  let W (i : Fin d) (p : Fin (N+1)) : ℝ :=
    if p ∈ puncturedBand B N i then (p.val : ℝ)⁻¹ else 0
  have ht : ∀ q : Tuple N d, q ∈ puncturedTuples B N ↔ ∀ i, q i ∈ puncturedBand B N i := by
    intro q
    constructor
    · intro hq i
      obtain ⟨hR,hC⟩ := mem_puncturedTuples.mp hq
      exact Finset.mem_filter.mpr ⟨(mem_rawTuples.mp hR).2 i,
        (tupleProduct_coprime_iff (rawTuple_prime hR) N).mp hC i⟩
    · intro hq
      have hs (i : Fin d) := (Finset.mem_filter.mp (hq i)).1
      have hinj : Function.Injective q := by
        intro i j h
        by_contra hne
        exact Finset.disjoint_left.mp (hS hne) (hs i) (h ▸ hs j)
      have hR := mem_rawTuples.mpr ⟨hinj, hs⟩
      exact mem_puncturedTuples.mpr ⟨hR,
        (tupleProduct_coprime_iff (rawTuple_prime hR) N).mpr
          (fun i ↦ (Finset.mem_filter.mp (hq i)).2)⟩
  have hp : ∀ q, (if q ∈ puncturedTuples B N then (tupleProduct q : ℝ)⁻¹ else 0) =
      ∏ i, W i (q i) := by
    intro q
    by_cases hq : q ∈ puncturedTuples B N
    · rw [ite_eq_left hq, tupleProduct, Nat.cast_prod, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [W,(ht q).mp hq i]
    · rw [ite_eq_right hq]
      obtain ⟨i, hi⟩ := not_forall.mp (fun hh ↦ hq ((ht q).mpr hh))
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [W,hi])).symm
  calc
    CN B N = ∑ q : Tuple N d, if q ∈ puncturedTuples B N then (tupleProduct q : ℝ)⁻¹ else 0 := by
      simp [CN]
    _ = ∑ q : Tuple N d, ∏ i, W i (q i) := Finset.sum_congr rfl fun q _ ↦ hp q
    _ = ∏ i, ∑ p ∈ puncturedBand B N i, (p.val : ℝ)⁻¹ := by
      rw [← Fintype.prod_sum W]
      simp [W]



/-- Positive integers up to N divisible by a square with base in [Q,Q+m). -/
def squareMultipleUnion (N Q m : ℕ) : Finset ℕ :=
  (Finset.range m).biUnion fun i ↦ (Finset.range (N+1)).filter fun u ↦
    u ≠ 0 ∧ (Q+i)^2 ∣ u

lemma squareMultipleUnion_mem {N Q m q u : ℕ} (hq : Q ≤ q) (hqm : q < Q + m)
    (hu : 0 < u) (huN : u ≤ N) (hdvd : q^2 ∣ u) :
    u ∈ squareMultipleUnion N Q m := by
  apply Finset.mem_biUnion.mpr
  refine ⟨q-Q, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨?_, hu.ne', ?_⟩⟩
  · exact Finset.mem_range.mpr (by omega)
  · simpa only [Nat.add_sub_of_le hq] using hdvd

lemma squareMultipleUnion_card_le (N Q m : ℕ) (hQ : 2 ≤ Q) :
    ((squareMultipleUnion N Q m).card : ℝ) ≤ (N : ℝ) / ((Q-1 : ℕ) : ℝ) := by
  have hc : (squareMultipleUnion N Q m).card ≤ ∑ i ∈ Finset.range m, N / (Q+i)^2 := by
    unfold squareMultipleUnion
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ (Nat.card_multiples' N ((Q+i)^2)).le)
  have hT : ∑ i ∈ Finset.range m, (((Q+i : ℕ) : ℝ)^2)⁻¹ ≤ ((Q-1 : ℕ) : ℝ)⁻¹ := by
    let f (i : ℕ) : ℝ := ((Q-1+i : ℕ) : ℝ)⁻¹
    have hpoint (i : ℕ) : (((Q+i : ℕ) : ℝ)^2)⁻¹ ≤ f i - f (i+1) := by
      let x : ℝ := (Q-1+i : ℕ)
      have hx : 0 < x := by
        dsimp [x]
        exact_mod_cast (show 0 < Q-1+i by omega)
      have hxi : ((Q+i : ℕ) : ℝ) = x+1 := by
        dsimp [x]
        exact_mod_cast (show Q+i = (Q-1+i)+1 by omega)
      have hxj : ((Q-1+(i+1) : ℕ) : ℝ) = x+1 := by
        simp only [x, Nat.cast_add, Nat.cast_one]
        ring
      change (((Q+i : ℕ) : ℝ)^2)⁻¹ ≤ x⁻¹ - ((Q-1+(i+1) : ℕ) : ℝ)⁻¹
      rw [hxi, hxj, pow_two, mul_inv_rev]
      calc
        _ ≤ x⁻¹ * (x+1)⁻¹ := mul_le_mul_of_nonneg_right
          ((inv_le_inv₀ (by positivity) hx).mpr (by linarith)) (by positivity)
        _ = _ := by
          field_simp
          ring
    calc
      _ ≤ ∑ i ∈ Finset.range m, (f i - f (i+1)) := Finset.sum_le_sum fun i _ ↦ hpoint i
      _ = f 0 - f m := Finset.sum_range_sub' f m
      _ ≤ _ := by
        have h0 : f 0 = ((Q-1 : ℕ) : ℝ)⁻¹ := by simp [f]
        rw [h0]
        exact sub_le_self _ (by dsimp [f]; positivity)
  calc
    _ ≤ ((∑ i ∈ Finset.range m, N / (Q+i)^2 : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ i ∈ Finset.range m, (N : ℝ) * (((Q+i : ℕ) : ℝ)^2)⁻¹ := by
      rw [Nat.cast_sum]
      apply Finset.sum_le_sum
      intro i _
      simpa only [div_eq_mul_inv, Nat.cast_pow] using (Nat.cast_div_le : ((N/(Q+i)^2 : ℕ) : ℝ) ≤ _)
    _ ≤ _ := by
      rw [← Finset.mul_sum, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hT (by positivity)



lemma countedTuples_eq_unpunctured_of_prime_not_dvd {d N p : ℕ} (B : InnerBox d)
    (hp : Nat.Prime p) (hpN : p ≤ N) (hnD : ¬ p ∣ N) :
    countedTuples B N (N-p) = (rawTuples B N).filter (fun q ↦ tupleProduct q ∣ N-p) := by
  ext q
  simp only [countedTuples, Finset.mem_filter, mem_puncturedTuples]
  constructor
  · rintro ⟨⟨hR, _⟩, hD⟩
    exact ⟨hR, hD⟩
  · rintro ⟨hR, hD⟩
    refine ⟨⟨hR, (tupleProduct_coprime_iff (rawTuple_prime hR) N).mpr ?_⟩, hD⟩
    intro i hNi
    have hc : (q i : ℕ) ∣ N-p := (tupleFactor_dvd q i).trans hD
    have hpi : (q i : ℕ) ∣ p := by
      rw [← show N-(N-p) = p by omega]
      exact Nat.dvd_sub hNi hc
    have heq := (Nat.prime_dvd_prime_iff_eq (rawTuple_prime hR i) hp).mp hpi
    exact hnD (heq ▸ hNi)

lemma reflectedDeletion_exceptionCount_le {d N : ℕ} (B : InnerBox d) (hN : N ≠ 0) :
    ((N.primesBelow).filter (fun p ↦
      countedTuples B N (N-p) ≠ (rawTuples B N).filter
        (fun q ↦ tupleProduct q ∣ N-p))).card ≤ N.primeFactors.card := by
  classical
  apply Finset.card_le_card
  intro p h
  obtain ⟨hm, hn⟩ := Finset.mem_filter.mp h
  obtain ⟨hpN, hP⟩ := Nat.mem_primesBelow.mp hm
  refine Nat.mem_primeFactors.mpr ⟨hP, ?_, hN⟩
  by_contra hnD
  exact hn (countedTuples_eq_unpunctured_of_prime_not_dvd B hP hpN.le hnD)

end FareyGoldbach.GoldbachComplementsPD1.BoxCRT


namespace FareyGoldbach.GoldbachComplementsPD1.InnerBoxes
open Filter MeasureTheory
open scoped ENNReal BigOperators Topology BoundedContinuousFunction

/-- The empirical measure retains repeated values when distinct primes give the same vector. -/
noncomputable def sampleMeasure {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (f : ι → α) : Measure α :=
  (s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, Measure.dirac (f i)

theorem sampleMeasure_probability {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → α) : IsProbabilityMeasure (sampleMeasure s f) where
  measure_univ := by
    simp only [sampleMeasure, smul_apply, sum_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul,
      mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (a := (s.card : ℝ≥0∞))
      (by exact_mod_cast hs.card_ne_zero) (by simp)

theorem integral_sampleMeasure {ι α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (s : Finset ι) (f : ι → α) (g : α → ℝ) :
    (∫ x, g x ∂(sampleMeasure s f)) = (𝔼 i ∈ s, g (f i)) := by
  rw [sampleMeasure, integral_smul_measure, integral_finsetSum_measure]
  · simp [Finset.expect, NNRat.smul_def]
  · exact fun _ _ => integrable_dirac (by simp)

theorem ae_sampleMeasure {ι α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (s : Finset ι) (f : ι → α) {P : α → Prop} (h : ∀ i ∈ s, P (f i)) :
    ∀ᵐ x ∂(sampleMeasure s f), P x := by
  classical
  rw [ae_iff, sampleMeasure, smul_apply, sum_apply]
  have hzero : ∑ i ∈ s, Measure.dirac (f i) {x | ¬P x} = 0 := by
    exact Finset.sum_eq_zero fun i hi => by simp [Measure.dirac_apply, h i hi]
  rw [hzero, smul_zero]

/-- Uniform prime sampling, with a harmless default at the finitely many empty centers. -/
noncomputable def primeLaw (N : ℕ) (f : ℕ → L1) : ProbabilityMeasure L1 :=
  if h : (primeSample N).Nonempty then
    ⟨sampleMeasure (primeSample N) f, sampleMeasure_probability _ h f⟩
  else
    ⟨sampleMeasure ({0} : Finset ℕ) f, sampleMeasure_probability _ (by simp) f⟩

noncomputable def goldbachLaw (N : ℕ) : ProbabilityMeasure L1 :=
  primeLaw N (goldbachVector N)

noncomputable def normalizedLaw (N : ℕ) : ProbabilityMeasure L1 :=
  primeLaw N (fun p => fullFactorVector (N-p))

theorem integral_primeLaw {N : ℕ} (hN : 2 < N) (f : ℕ → L1) (g : L1 → ℝ) :
    (∫ x, g x ∂(primeLaw N f : Measure L1)) = (𝔼 p ∈ primeSample N, g (f p)) := by
  have heq : (primeLaw N f : Measure L1) = sampleMeasure (primeSample N) f := by
    simp [primeLaw, primeSample_nonempty hN]
  rw [heq, integral_sampleMeasure]

theorem normalizedLaw_support (N : ℕ) :
    ∀ᵐ x ∂(normalizedLaw N : Measure L1), FullMass x ∧ Antitone (fun i => x i) := by
  let f := fun p => fullFactorVector (N-p)
  change ∀ᵐ x ∂(primeLaw N f : Measure L1), _
  by_cases hN : (primeSample N).Nonempty
  · have heq : (primeLaw N f : Measure L1) = sampleMeasure (primeSample N) f := by
      simp [primeLaw, hN]
    rw [heq]
    exact ae_sampleMeasure _ _ fun p _ =>
      ⟨fullFactorVector_fullMass _, fullFactorVector_antitone _⟩
  · have heq : (primeLaw N f : Measure L1) = sampleMeasure ({0} : Finset ℕ) f := by
      simp [primeLaw, hN]
    rw [heq]
    exact ae_sampleMeasure _ _ fun p _ =>
      ⟨fullFactorVector_fullMass _, fullFactorVector_antitone _⟩

/-- Indicator of the two endpoint strips in the prime variable. -/
noncomputable def stripIndicator (η : ℝ) (N p : ℕ) : ℝ :=
  if (p : ℝ) < η * N ∨ ((N-p : ℕ) : ℝ) < η * N then 1 else 0

noncomputable def primeStripMass (η : ℝ) (N : ℕ) : ℝ :=
  𝔼 p ∈ primeSample N, stripIndicator η N p

noncomputable def meanScaleError (N : ℕ) : ℝ :=
  𝔼 p ∈ primeSample N, dist (goldbachVector N p) (fullFactorVector (N-p))

theorem meanScaleError_nonneg (N : ℕ) : 0 ≤ meanScaleError N :=
  Finset.expect_nonneg fun _ _ => dist_nonneg

theorem meanScaleError_le {N : ℕ} (hN : 2 < N) {η : ℝ} (hη : 0 < η)
    (hη₁ : η ≤ 1) :
    meanScaleError N ≤ primeStripMass η N + (-Real.log η) / Real.log (N : ℝ) := by
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hηlog : 0 ≤ -Real.log η := neg_nonneg.mpr (Real.log_nonpos hη.le hη₁)
  unfold meanScaleError primeStripMass
  rw [← Finset.expect_const (s := primeSample N) (primeSample_nonempty hN)
    ((-Real.log η) / Real.log (N : ℝ)), ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro p hp
  have hp' := (mem_primeSample.mp hp).1
  rw [goldbachVector_dist (by omega) hp']
  unfold stripIndicator
  split_ifs with h
  · linarith [div_nonneg (Real.log_natCast_nonneg (N-p)) hlogN.le,
      div_nonneg hηlog hlogN.le]
  · have hηN : 0 < η * (N : ℝ) := mul_pos hη (by exact_mod_cast (by omega : 0 < N))
    have hlow : η * (N : ℝ) ≤ ((N-p : ℕ) : ℝ) :=
      le_of_not_gt (fun H => h (.inr H))
    have hil := Real.log_le_log hηN hlow
    rw [Real.log_mul hη.ne' (by exact_mod_cast (by omega : N ≠ 0))] at hil
    rw [zero_add]
    calc
      _ = (Real.log (N : ℝ) - Real.log ((N-p : ℕ) : ℝ)) / Real.log (N : ℝ) := by
        rw [sub_div, div_self hlogN.ne']
      _ ≤ _ := (div_le_div_iff_of_pos_right hlogN).2 (by linarith)

theorem meanScaleError_tendsto (hPNT : PrimeNumberTheoremStrip primeStripMass) :
    Tendsto meanScaleError evenCenters (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := hPNT
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε/5
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let η : ℝ := min (1/8) (δ / (C+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hη' : η < 1/4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hCη : C * η ≤ δ := by
    have A := mul_le_mul_of_nonneg_left (min_le_right (1/8 : ℝ) (δ/(C+1))) hC
    have B : C * (δ/(C+1)) ≤ δ := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < C + 1)]
      nlinarith
    exact A.trans B
  have Hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have H : Tendsto (fun N : ℕ => (-Real.log η) / Real.log (N : ℝ)) atTop (𝓝 0) := by
    exact Hlog.const_div_atTop (-Real.log η)
  filter_upwards [h η hη hη' δ hδ,
    (H.eventually (gt_mem_nhds hδ)).filter_mono inf_le_left,
    (eventually_gt_atTop (2 : ℕ)).filter_mono inf_le_left] with N h1 h2 hN
  have hu := meanScaleError_le hN hη (by linarith)
  have hrel : δ = ε/5 := rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (meanScaleError_nonneg N)]
  linarith

instance : evenCenters.IsCountablyGenerated := by
  unfold evenCenters
  infer_instance

/-- A uniform endpoint estimate suffices to remove the full-mass normalization. -/
theorem weak_goldbachLaw_of_normalizedLaw {ν : ProbabilityMeasure L1}
    (hPNT : PrimeNumberTheoremStrip primeStripMass)
    (hν : Tendsto normalizedLaw evenCenters (𝓝 ν)) :
    Tendsto goldbachLaw evenCenters (𝓝 ν) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hbound hl
  obtain ⟨K, hK⟩ := hl
  have hnorm := tendsto_iff_forall_lipschitz_integral_tendsto.mp hν f hbound ⟨K,hK⟩
  have hdist : ∀ᶠ N in evenCenters,
      dist (∫ x, f x ∂(goldbachLaw N : Measure L1))
           (∫ x, f x ∂(normalizedLaw N : Measure L1)) ≤ (K : ℝ) * meanScaleError N := by
    filter_upwards [(eventually_gt_atTop (2 : ℕ)).filter_mono inf_le_left] with N hN
    unfold goldbachLaw normalizedLaw meanScaleError
    rw [integral_primeLaw hN, integral_primeLaw hN, Real.dist_eq,
      ← Finset.expect_sub_distrib, Finset.mul_expect]
    exact (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun p _ => by
      simpa only [Real.dist_eq] using hK.dist_le_mul (goldbachVector N p) (fullFactorVector (N-p)))
  have hm : Tendsto (fun N => (K : ℝ) * meanScaleError N) evenCenters (𝓝 0) := by
    simpa using (meanScaleError_tendsto hPNT).const_mul (K : ℝ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hdist, hm.eventually (gt_mem_nhds (by positivity : 0 < ε/2)),
    (Metric.tendsto_nhds.1 hnorm) (ε/2) (by positivity)]
    with N h1 h2 h3
  have h4 := dist_triangle
    (∫ x, f x ∂(goldbachLaw N : Measure L1))
    (∫ x, f x ∂(normalizedLaw N : Measure L1))
    (∫ x, f x ∂(ν : Measure L1))
  linarith

end FareyGoldbach.GoldbachComplementsPD1.InnerBoxes


namespace FareyGoldbach.GoldbachComplementsPD1.InnerBoxes
open Filter MeasureTheory
open scoped ENNReal BigOperators Topology BoundedContinuousFunction

open BoxCRT

/-- The disjoint closed boxes to which the distributional criterion is applied. -/
def Separated {d : ℕ} (B : InnerBox d) : Prop :=
  Pairwise fun i j => B.upper i < B.lower j ∨ B.upper j < B.lower i

noncomputable def boxDensity {d : ℕ} (B : InnerBox d) : ℝ :=
  ∏ i, Real.log (B.upper i / B.lower i)

abbrev BoxOccurrences {d : ℕ} (B : InnerBox d) (x : L1) :=
  {e : Fin d ↪ ℕ // ∀ i, B.lower i ≤ x (e i) ∧ x (e i) ≤ B.upper i}

/-- Ordered factorial count of distinct positions, including repeated prime values. -/
noncomputable def boxMoment {d : ℕ} (B : InnerBox d) (x : L1) : ℝ :=
  Nat.card (BoxOccurrences B x)

theorem boxMoment_nonneg {d : ℕ} (B : InnerBox d) (x : L1) : 0 ≤ boxMoment B x := by
  unfold boxMoment
  positivity

private theorem finite_boxOccurrences {d : ℕ} (B : InnerBox d) (x : L1)
    (m : ℕ) (hm : ∀ j ≥ m, x j = 0) : Finite (BoxOccurrences B x) := by
  have hb (v : BoxOccurrences B x) (i : Fin d) : v.val i < m := by
    by_contra h
    have hx := hm (v.val i) (Nat.le_of_not_gt h)
    have hi := (v.property i).1
    rw [hx] at hi
    exact (B.lower_pos i).not_ge hi
  let F (v : BoxOccurrences B x) (i : Fin d) : Fin m := ⟨v.val i,hb v i⟩
  exact Finite.of_injective F fun v w h => Subtype.ext
    (Function.Embedding.ext fun i => congrArg (fun f : Fin d → Fin m => (f i).val) h)

private theorem fullVector_eventually_zero (u : ℕ) :
    ∃ m, ∀ j ≥ m, fullFactorVector u j = 0 := by
  unfold fullFactorVector
  split_ifs with h
  · refine ⟨u.primeFactorsList.length, fun j hj => ?_⟩
    have hr : u.primeFactorsList.reverse.length ≤ j := by simpa using hj
    rw [lp.coeFn_smul, Pi.smul_apply, factorLogs_apply, factorAt,
      List.getD_eq_default _ 1 hr]
    simp
  · exact ⟨1, fun j hj => by simp [lp.single_apply, show j ≠ 0 by omega]⟩

private theorem occurrenceBoxes_le_moment {d m : ℕ} (B : InnerBox d) (u : ℕ)
    (test : Fin d → Fin m → Prop)
    (ht : ∀ i j, test i j → B.lower i ≤ fullFactorVector u j.val ∧
      fullFactorVector u j.val ≤ B.upper i) :
    ((occurrenceBoxes test).card : ℝ) ≤ boxMoment B (fullFactorVector u) := by
  classical
  obtain ⟨k, hk⟩ := fullVector_eventually_zero u
  let : Finite (BoxOccurrences B (fullFactorVector u)) :=
    finite_boxOccurrences B _ k hk
  let F (v : ↥(occurrenceBoxes test)) : BoxOccurrences B (fullFactorVector u) :=
    ⟨⟨fun i => (v.val i).val, fun _ _ hij => v.val.injective (Fin.ext hij)⟩,
      fun i => ht i (v.val i) ((Finset.mem_filter.mp v.property).2 i)⟩
  have hF : Function.Injective F := by
    intro v w h
    exact Subtype.ext (Function.Embedding.ext fun i =>
      Fin.ext (by
        change (F v).val i = (F w).val i
        exact congrArg (fun a : BoxOccurrences B (fullFactorVector u) => a.val i) h))
  have h := Nat.card_le_card_of_injective F hF
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h
  unfold boxMoment
  exact_mod_cast h

private theorem band_log_bounds {d N : ℕ} {B : InnerBox d} (hN : 1 < N)
    {i : Fin d} {q : Fin (N+1)} (hq : q ∈ band B N i) :
    B.lower i ≤ Real.log (q.val : ℝ) / Real.log (N : ℝ) ∧
    Real.log (q.val : ℝ) / Real.log (N : ℝ) ≤ B.upper i := by
  obtain ⟨hqp, h1, h2⟩ := mem_band.mp hq
  have hn : 0 < (N : ℝ) := by positivity
  have hnlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hq' : 0 < (q.val : ℝ) := by exact_mod_cast hqp.pos
  constructor
  · apply (le_div_iff₀ hnlog).2
    have H := Real.log_le_log (Real.rpow_pos_of_pos hn _) h1
    rw [Real.log_rpow hn] at H
    exact H
  · apply (div_le_iff₀ hnlog).2
    have H := Real.log_le_log hq' h2
    rw [Real.log_rpow hn] at H
    exact H

/-- Every surviving distinct prime tuple has an occurrence tuple in the outer box.
The condition on the scaling error comes only from the shrink of the upper endpoints. -/
theorem fStar_le_moment_of_scale {d N p : ℕ} (B B' : InnerBox d)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hlow : ∀ i, B.lower i ≤ B'.lower i) (hup : ∀ i, B'.upper i ≤ B.upper i - ρ)
    (hN : 2 < N) (hp : p < N)
    (hscale : dist (goldbachVector N p) (fullFactorVector (N-p)) < ρ) :
    (fStar B' N (N-p) : ℝ) ≤ boxMoment B (fullFactorVector (N-p)) := by
  let u := N-p
  have hu₀ : 0 < u := Nat.sub_pos_of_lt hp
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [goldbachVector_dist (by omega) hp] at hscale
  change 1 - Real.log (u : ℝ) / Real.log (N : ℝ) < ρ at hscale
  have hu : 1 < u := by
    by_contra hh
    have eq : u = 1 := by omega
    simp [eq] at hscale
    linarith
  have hlogu : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast hu)
  let c := Real.log (u : ℝ) / Real.log (N : ℝ)
  have hc : 0 < c := div_pos hlogu hlogN
  have hc₁ : c ≤ 1 := (div_le_one hlogN).2
    (Real.log_le_log (by exact_mod_cast hu₀) (by exact_mod_cast Nat.sub_le N p))
  have hcρ : 1 - ρ ≤ c := by dsimp [c]; linarith
  let L := u.primeFactorsList.reverse
  let test (i : Fin d) (j : Fin L.length) := B.lower i ≤ fullFactorVector u j.val ∧
    fullFactorVector u j.val ≤ B.upper i
  have hcard := fStar_le_occurrenceBoxes B' N u hu₀.ne' L (List.reverse_perm _) test ?_
  · exact (show (fStar B' N u : ℝ) ≤ (occurrenceBoxes test).card by exact_mod_cast hcard).trans
      (occurrenceBoxes_le_moment B u test (fun _ _ h => h))
  · intro i q hq j hj
    have hlog := band_log_bounds (by omega : 1 < N) hq
    have huv : fullFactorVector u j.val = (Real.log (q.val : ℝ) / Real.log (N : ℝ)) / c := by
      unfold fullFactorVector
      rw [ite_eq_left hu, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, factorLogs_apply]
      have hq' : factorAt u j.val = q.val :=
        (List.getD_eq_get L 1 j).trans hj
      rw [hq']
      dsimp [c]
      field_simp
    change B.lower i ≤ fullFactorVector u j.val ∧ fullFactorVector u j.val ≤ B.upper i
    rw [huv]
    constructor
    · exact (le_div_iff₀ hc).2 ((mul_le_of_le_one_right (B.lower_pos i).le hc₁).trans
          ((hlow i).trans hlog.1))
    · apply (div_le_iff₀ hc).2
      have hB₀ : 0 ≤ B.upper i := ((B.lower_pos i).trans (B.lower_lt_upper i)).le
      have hm := mul_le_mul_of_nonneg_left hcρ hB₀
      have hρB := mul_le_mul_of_nonneg_left (B.upper_lt_one i).le hρ.le
      linarith [hlog.2, hup i]

end FareyGoldbach.GoldbachComplementsPD1.InnerBoxes


namespace FareyGoldbach.GoldbachComplementsPD1.InnerBoxes
open Filter MeasureTheory
open scoped ENNReal BigOperators Topology BoundedContinuousFunction
open BoxCRT

/-- The harmonic prime-band asymptotic used with the strip form of the prime number theorem. -/
def PrimeBandInput : Prop :=
  ∀ (d : ℕ) (B : InnerBox d) (i : Fin d),
    Tendsto (fun N => ∑ q ∈ band B N i, (q.val : ℝ)⁻¹) atTop
      (𝓝 (Real.log (B.upper i / B.lower i)))

private lemma band_disjoint_of_separated {d N : ℕ} (B : InnerBox d) (hN : 1 < N)
    (i j : Fin d) (h : B.upper i < B.lower j ∨ B.upper j < B.lower i) :
    Disjoint (band B N i) (band B N j) := by
  apply Finset.disjoint_left.mpr
  intro p hpi hpj
  have hi := (mem_band.mp hpi).2
  have hj := (mem_band.mp hpj).2
  have hb : (1 : ℝ) < N := by exact_mod_cast hN
  rcases h with h | h
  · exact (not_lt_of_ge (hj.1.trans hi.2)) (Real.rpow_lt_rpow_of_exponent_lt hb h)
  · exact (not_lt_of_ge (hi.1.trans hj.2)) (Real.rpow_lt_rpow_of_exponent_lt hb h)

private theorem removedBand_tendsto_zero {d : ℕ} (B : InnerBox d) (i : Fin d) :
    Tendsto (fun N => ∑ q ∈ removedBand B N i, (q.val : ℝ)⁻¹) atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun N : ℕ => (⌊1 / B.lower i⌋₊ : ℝ) * (N : ℝ) ^ (-B.lower i))
    (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => by positivity)
    ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
    exact removedBand_mass_le B N hN i
  · simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (B.lower_pos i)).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)).const_mul
      (⌊1 / B.lower i⌋₊ : ℝ)

theorem CN_tendsto_boxDensity (H : PrimeBandInput) {d : ℕ} (B : InnerBox d) (hB : Separated B) :
    Tendsto (CN B) evenCenters (𝓝 (boxDensity B)) := by
  have hterm (i : Fin d) : Tendsto (fun N => ∑ q ∈ puncturedBand B N i, (q.val : ℝ)⁻¹)
      atTop (𝓝 (Real.log (B.upper i / B.lower i))) := by
    have H' := (H d B i).sub (removedBand_tendsto_zero B i)
    simp only [sub_zero] at H'
    refine H'.congr (fun N => ?_)
    have he := Finset.sum_filter_add_sum_filter_not (band B N i)
      (fun q : Fin (N+1) => q.val ∣ N) (fun q => (q.val : ℝ)⁻¹)
    simp only [puncturedBand, removedBand] at *
    linarith
  have hprod : Tendsto (fun N => ∏ i, ∑ q ∈ puncturedBand B N i, (q.val : ℝ)⁻¹)
      atTop (𝓝 (boxDensity B)) := tendsto_finsetProd _ fun i _ => hterm i
  refine (hprod.mono_left inf_le_left).congr' ?_
  filter_upwards [(eventually_gt_atTop (1 : ℕ)).filter_mono inf_le_left] with N hN
  exact (CN_eq_puncturedBand_prod B N fun i j hij =>
    band_disjoint_of_separated B hN i j (hB hij)).symm

set_option maxHeartbeats 1000000 in
private theorem shrink_outer_box {d : ℕ} (B : InnerBox d) (hB : Separated B)
    {e : ℝ} (he : 0 < e) :
    ∃ (ρ : ℝ) (B' : InnerBox d), 0 < ρ ∧ ρ ≤ 1 ∧ Separated B' ∧
      (∀ i, B.lower i ≤ B'.lower i) ∧ (∀ i, B'.upper i ≤ B.upper i - ρ) ∧
      boxDensity B - e < boxDensity B' := by
  let g (t : ℝ) := ∏ i, Real.log ((B.upper i - t) / B.lower i)
  have hg : ContinuousAt g 0 := by
    change Tendsto g (𝓝 0) (𝓝 (g 0))
    apply tendsto_finsetProd
    intro i _
    have hne : (B.upper i - 0) / B.lower i ≠ 0 := by
      rw [sub_zero]
      exact div_ne_zero ((B.lower_pos i).trans (B.lower_lt_upper i)).ne' (B.lower_pos i).ne'
    have hc : Continuous (fun t : ℝ => (B.upper i - t) / B.lower i) :=
      (continuous_const.sub continuous_id).div_const _
    have hc₀ : Tendsto (fun t : ℝ => (B.upper i - t) / B.lower i) (𝓝 0)
        (𝓝 ((B.upper i - 0) / B.lower i)) := hc.continuousAt
    exact (Real.continuousAt_log hne).tendsto.comp hc₀
  have hvalid : ∀ᶠ t : ℝ in 𝓝 0, ∀ i : Fin d, B.lower i < B.upper i - t := by
    apply eventually_all.mpr
    intro i
    have h : Continuous (fun t : ℝ => B.upper i - t) := continuous_const.sub continuous_id
    exact h.continuousAt.eventually (lt_mem_nhds (by simpa using B.lower_lt_upper i))
  have hdensity : ∀ᶠ t : ℝ in 𝓝 0, boxDensity B - e < g t :=
    hg.eventually (lt_mem_nhds (by simpa [g, boxDensity] using (sub_lt_self (g 0) he)))
  have hboth : {t : ℝ | (∀ i : Fin d, B.lower i < B.upper i - t) ∧
      boxDensity B - e < g t} ∈ 𝓝 (0 : ℝ) := hvalid.and hdensity
  obtain ⟨r, hr, hm⟩ := Metric.mem_nhds_iff.mp hboth
  let ρ : ℝ := min (1/2) (r/2)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ₁ : ρ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hρr : ρ < r := (min_le_right _ _).trans_lt (by linarith)
  have Hv := hm (show ρ ∈ Metric.ball (0 : ℝ) r by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hρ])
  let B' : InnerBox d :=
    { lower := B.lower
      upper := fun i => B.upper i - ρ
      minLower := B.minLower
      minLower_pos := B.minLower_pos
      minLower_le := B.minLower_le
      lower_lt_upper := Hv.1
      sum_upper_lt_one := lt_of_le_of_lt
        (Finset.sum_le_sum fun _ _ => sub_le_self _ hρ.le) B.sum_upper_lt_one }
  refine ⟨ρ, B', hρ, hρ₁, ?_, fun _ => le_rfl, fun _ => le_rfl, Hv.2⟩
  intro i j hij
  rcases hB hij with hi | hj
  · exact .inl ((sub_le_self _ hρ.le).trans_lt hi)
  · exact .inr ((sub_le_self _ hρ.le).trans_lt hj)

noncomputable def centeredAverage {d : ℕ} (B : InnerBox d) (N : ℕ) : ℝ :=
  𝔼 p ∈ primeSample N, GN B N (N-p)

noncomputable def boxPrimeAverage {d : ℕ} (B : InnerBox d) (N : ℕ) : ℝ :=
  𝔼 p ∈ primeSample N, (fStar B N (N-p) : ℝ)

theorem boxPrimeAverage_eq {d N : ℕ} (B : InnerBox d) (hN : 2 < N) :
    boxPrimeAverage B N = centeredAverage B N + CN B N := by
  unfold centeredAverage boxPrimeAverage GN
  rw [Finset.expect_sub_distrib, Finset.expect_const (primeSample_nonempty hN)]
  ring

/-- One instance of the external marked reflected estimate for each fixed arithmetic box. -/
def ReflectedBoxFamily (σ : ℝ) : Prop :=
  ∀ (d : ℕ) (B : InnerBox d), Separated B →
    ∃ (interior : ℝ → ℕ → ℝ) (marked : ℝ → ℕ → ℕ → ℕ → ℝ) (C : ℝ), 0 ≤ C ∧
      ReflectedGraphInputs σ interior marked ∧
      ∀ η, 0 < η → η < 1/4 → ∀ᶠ N in evenCenters,
        |centeredAverage B N - interior η N| ≤ C * primeStripMass η N

theorem boxPrimeAverage_tendsto (σ : ℝ) (hzero : ZeroFreeHalfPlaneInput σ)
    (hGraph : ReflectedBoxFamily σ) (hPNT : PrimeNumberTheoremStrip primeStripMass)
    (hBand : PrimeBandInput) {d : ℕ} (B : InnerBox d) (hB : Separated B) :
    Tendsto (boxPrimeAverage B) evenCenters (𝓝 (boxDensity B)) := by
  obtain ⟨interior, marked, C, hC, hgraphs, hCutoff⟩ := hGraph d B hB
  have h := (centered_limit_of_reflection hzero hgraphs hPNT hC hCutoff).add
    (CN_tendsto_boxDensity hBand B hB)
  simp only [zero_add] at h
  refine h.congr' ?_
  filter_upwards [(eventually_gt_atTop (2 : ℕ)).filter_mono inf_le_left] with N hN
  exact (boxPrimeAverage_eq B hN).symm

private noncomputable def boxCap {d : ℕ} (B : InnerBox d) : ℕ :=
  d.factorial * (⌊2 / B.minLower⌋₊).choose d

private theorem fStar_le_boxCap {d N u : ℕ} (B : InnerBox d)
    (hN : 1 < N) (hu : 0 < u) (huN : u ≤ N^2) :
    fStar B N u ≤ boxCap B :=
  (fStar_le_descFactorial B N u).trans (Nat.mul_le_mul_left _
    (Nat.choose_le_choose d (eligibleFactors_card_le_floor B N u hN hu huN)))

/-- A scale-error term accounts for the exceptional complements, while the
inequality on the good complements preserves all tuple occurrences. -/
theorem boxPrimeAverage_le_normalizedMoment {d N : ℕ} (B B' : InnerBox d)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hN : 2 < N)
    (hlow : ∀ i, B.lower i ≤ B'.lower i) (hup : ∀ i, B'.upper i ≤ B.upper i - ρ) :
    boxPrimeAverage B' N ≤
      (∫ x, boxMoment B x ∂(normalizedLaw N : Measure L1)) +
        (boxCap B' : ℝ) / ρ * meanScaleError N := by
  unfold normalizedLaw boxPrimeAverage meanScaleError
  rw [integral_primeLaw hN, Finset.mul_expect, ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro p hp
  have hp' := (mem_primeSample.mp hp).1
  by_cases h : dist (goldbachVector N p) (fullFactorVector (N-p)) < ρ
  · have H := fStar_le_moment_of_scale B B' hρ hρ₁ hlow hup hN hp' h
    exact H.trans (le_add_of_nonneg_right (by positivity))
  · have hcap : (fStar B' N (N-p) : ℝ) ≤ boxCap B' := by
      exact_mod_cast fStar_le_boxCap B' (by omega : 1 < N) (Nat.sub_pos_of_lt hp')
        (by nlinarith [Nat.sub_le N p] : N-p ≤ N^2)
    have hbound : (boxCap B' : ℝ) ≤ (boxCap B' : ℝ) / ρ *
        dist (goldbachVector N p) (fullFactorVector (N-p)) := by
      calc
        (boxCap B' : ℝ) = ((boxCap B' : ℝ) / ρ) * ρ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt h) (by positivity)
    linarith [boxMoment_nonneg B (fullFactorVector (N-p))]

/-- The box inequalities in the Arratia–Kochman–Miller criterion, as used by
Bharadwaj and Rodgers. The eventual form is the lower-limit inequality. -/
def BoxLower (μs : ℕ → ProbabilityMeasure L1) : Prop :=
  ∀ (d : ℕ) (B : InnerBox d), Separated B → ∀ ε > 0,
    ∀ᶠ N in evenCenters, boxDensity B - ε ≤ ∫ x, boxMoment B x ∂(μs N : Measure L1)

theorem normalizedLaw_boxLower (σ : ℝ) (hzero : ZeroFreeHalfPlaneInput σ)
    (hGraph : ReflectedBoxFamily σ) (hPNT : PrimeNumberTheoremStrip primeStripMass)
    (hBand : PrimeBandInput) : BoxLower normalizedLaw := by
  intro d B hB ε hε
  obtain ⟨ρ, B', hr, hr₁, hsep, hl, hu, hd⟩ :=
    shrink_outer_box B hB (show 0 < ε / 4 by positivity)
  have hmean := boxPrimeAverage_tendsto σ hzero hGraph hPNT hBand B' hsep
  have herr := (meanScaleError_tendsto hPNT).const_mul ((boxCap B' : ℝ) / ρ)
  simp only [mul_zero] at herr
  filter_upwards [hmean.eventually (lt_mem_nhds (sub_lt_self (boxDensity B')
    (show 0 < ε/4 by positivity))), herr.eventually (gt_mem_nhds
    (show 0 < ε/4 by positivity)),
    (eventually_gt_atTop (2 : ℕ)).filter_mono inf_le_left] with N ha hb hN
  have hc := boxPrimeAverage_le_normalizedMoment B B' hr hr₁ hN hl hu
  linarith

/-- The mass-one decreasing law with the Poisson–Dirichlet factorial moments. -/
structure PD1Law (μ : ProbabilityMeasure L1) : Prop where
  support : ∀ᵐ x ∂(μ : Measure L1), FullMass x ∧ Antitone (fun i => x i)
  factorialMoments : ∀ (d : ℕ) (B : InnerBox d), Separated B →
    (∫ x, boxMoment B x ∂(μ : Measure L1)) = boxDensity B

/-- Bharadwaj–Rodgers v4, Lemma 13, with its conclusion stated on each finite
prefix. The target law is supplied by its PD(1) moment characterization. -/
def BharadwajRodgersCriterion (μ : ProbabilityMeasure L1) : Prop :=
  ∀ (μs : ℕ → ProbabilityMeasure L1), PD1Law μ →
    (∀ N, ∀ᵐ x ∂(μs N : Measure L1), FullMass x ∧ Antitone (fun i => x i)) →
    BoxLower μs → FiniteDimWeak evenCenters μs μ

/-- Conditional Goldbach-complements theorem in the actual weak topology of ℓ¹.
The prime inputs assert the strip estimate and the harmonic prime-band form.
The reflected hypotheses concern only marked centered arithmetic averages. -/
theorem goldbach_complements_pd1 (σ : ℝ) (hzero : ZeroFreeHalfPlaneInput σ)
    (hGraph : ReflectedBoxFamily σ) (hPNT : PrimeNumberTheoremStrip primeStripMass)
    (hBand : PrimeBandInput) (μ : ProbabilityMeasure L1)
    (hPD : PD1Law μ) (hBR : BharadwajRodgersCriterion μ) :
    Tendsto goldbachLaw evenCenters (𝓝 μ) := by
  apply weak_goldbachLaw_of_normalizedLaw hPNT
  apply weak_of_finiteDimWeak (fun N => (normalizedLaw_support N).mono fun _ hx => hx.1)
    (hPD.support.mono fun _ hx => hx.1)
  exact hBR normalizedLaw hPD normalizedLaw_support
    (normalizedLaw_boxLower σ hzero hGraph hPNT hBand)

/-- The same theorem along every sequence of even centers tending to infinity. -/
theorem goldbach_complements_pd1_along (σ : ℝ) (hzero : ZeroFreeHalfPlaneInput σ)
    (hGraph : ReflectedBoxFamily σ) (hPNT : PrimeNumberTheoremStrip primeStripMass)
    (hBand : PrimeBandInput) (μ : ProbabilityMeasure L1)
    (hPD : PD1Law μ) (hBR : BharadwajRodgersCriterion μ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (heven : ∀ᶠ n in atTop, Even (N n)) :
    Tendsto (fun n => goldbachLaw (N n)) atTop (𝓝 μ) :=
  tendsto_comp_even (goldbach_complements_pd1 σ hzero hGraph hPNT hBand μ hPD hBR) hN heven

end FareyGoldbach.GoldbachComplementsPD1.InnerBoxes

