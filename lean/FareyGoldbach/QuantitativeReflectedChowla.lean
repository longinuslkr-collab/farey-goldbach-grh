import Mathlib

set_option warningAsError true

/-!
# Quantitative reflected Chowla

Finite identities and parameter allocation for Paper 29. The final assembly has
explicit hypotheses for the zero-free region and the analytic estimates.
-/

open scoped BigOperators
noncomputable section
namespace FareyGoldbach.QuantitativeReflectedChowla

open ArithmeticFunction

local notation "λ₀" => ArithmeticFunction.liouville
local notation "μ₀" => ArithmeticFunction.moebius

/-! ## Finite reflection and divisor layers -/

/-- The reduced representatives strictly between zero and the modulus. -/
def primitiveResidues (T : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 T).filter (fun u => u.Coprime T)

private theorem gcd_factors {n N : ℕ} (hN : 0 < N) :
    let g := n.gcd N
    g * (n / g) = n ∧ g * (N / g) = N ∧ 0 < g := by
  dsimp
  exact ⟨by rw [mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left n N)],
    by rw [mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right n N)], Nat.gcd_pos_of_pos_right n hN⟩

private theorem layer_forward {n N : ℕ} (hn : n ∈ Finset.Ioo 0 N) :
    let g := n.gcd N
    (⟨N / g, n / g⟩ : Sigma fun _ : ℕ => ℕ) ∈ N.divisors.sigma primitiveResidues := by
  obtain ⟨hn0, hnN⟩ := Finset.mem_Ioo.mp hn
  have hN := hn0.trans hnN
  obtain ⟨ha, hb, hg⟩ := gcd_factors (n := n) hN
  refine Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hN.ne'⟩, ?_⟩
  · exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right n N)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd hn0 (Nat.gcd_dvd_left n N)) hg
    · exact Nat.lt_of_mul_lt_mul_left (by rw [ha, hb]; exact hnN)
    · exact Nat.coprime_div_gcd_div_gcd hg

private theorem layer_backward {N : ℕ} {x : Sigma fun _ : ℕ => ℕ}
    (hx : x ∈ N.divisors.sigma primitiveResidues) :
    (N / x.1) * x.2 ∈ Finset.Ioo 0 N := by
  obtain ⟨hT, hu⟩ := Finset.mem_sigma.mp hx
  obtain ⟨hdvd, hN⟩ := Nat.mem_divisors.mp hT
  obtain ⟨huI, _⟩ := Finset.mem_filter.mp hu
  obtain ⟨hu0, huT⟩ := Finset.mem_Ioo.mp huI
  have hT0 := hu0.trans huT
  have hg : 0 < N / x.1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd) hT0
  refine Finset.mem_Ioo.mpr ⟨Nat.mul_pos hg hu0, ?_⟩
  simpa only [Nat.div_mul_cancel hdvd] using (Nat.mul_lt_mul_left hg).mpr huT

private theorem layer_left_inverse {n N : ℕ} (hn : n ∈ Finset.Ioo 0 N) :
    (N / (N / n.gcd N)) * (n / n.gcd N) = n := by
  have hN := (Finset.mem_Ioo.mp hn).1.trans (Finset.mem_Ioo.mp hn).2
  rw [Nat.div_div_self (Nat.gcd_dvd_right n N) hN.ne']
  exact (gcd_factors (n := n) hN).1

private theorem layer_right_inverse {N : ℕ} {x : Sigma fun _ : ℕ => ℕ}
    (hx : x ∈ N.divisors.sigma primitiveResidues) :
    let n := (N / x.1) * x.2
    (⟨N / n.gcd N, n / n.gcd N⟩ : Sigma fun _ : ℕ => ℕ) = x := by
  obtain ⟨T, u⟩ := x
  obtain ⟨hT, hu⟩ := Finset.mem_sigma.mp hx
  obtain ⟨hdvd, hN⟩ := Nat.mem_divisors.mp hT
  obtain ⟨huI, hcop⟩ := Finset.mem_filter.mp hu
  obtain ⟨hu0, huT⟩ := Finset.mem_Ioo.mp huI
  have hg : 0 < N / T := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd) (hu0.trans huT)
  have hG : ((N / T) * u).gcd N = N / T := by
    calc
      _ = ((N / T) * u).gcd ((N / T) * T) :=
        congrArg (((N / T) * u).gcd) (Nat.div_mul_cancel hdvd).symm
      _ = N / T := by rw [Nat.gcd_mul_left, (show u.gcd T = 1 from hcop), mul_one]
  dsimp
  rw [hG, Nat.div_div_self hdvd hN, Nat.mul_div_cancel_left _ hg]

/-- The gcd-layer map and multiplication are inverse bijections on the finite domains. -/
def divisorLayerEquiv (N : ℕ) :
    {n : ℕ // n ∈ Finset.Ioo 0 N} ≃
      {x : Sigma fun _ : ℕ => ℕ // x ∈ N.divisors.sigma primitiveResidues} where
  toFun n := ⟨⟨N / n.val.gcd N, n.val / n.val.gcd N⟩, layer_forward n.property⟩
  invFun x := ⟨(N / x.val.1) * x.val.2, layer_backward x.property⟩
  left_inv n := Subtype.ext (layer_left_inverse n.property)
  right_inv x := Subtype.ext (layer_right_inverse x.property)

/-- Exact reindexing by the gcd and the reduced representative. -/
theorem sum_divisor_layers {A : Type*} [AddCommMonoid A] (N : ℕ)
    (W : ℕ → ℕ → ℕ → A) :
    (∑ n ∈ Finset.Ioo 0 N, W (n.gcd N) (N / n.gcd N) (n / n.gcd N)) =
      ∑ T ∈ N.divisors, ∑ u ∈ primitiveResidues T, W (N / T) T u := by
  rw [← Finset.sum_sigma N.divisors primitiveResidues
    (fun x : Sigma fun _ : ℕ => ℕ => W (N / x.1) x.1 x.2)]
  refine Finset.sum_bij' (fun n _ => ⟨N / n.gcd N, n / n.gcd N⟩)
    (fun x _ => (N / x.1) * x.2) (fun _ hn => layer_forward hn)
    (fun _ hx => layer_backward hx) (fun _ hn => layer_left_inverse hn)
    (fun _ hx => layer_right_inverse hx) ?_
  intro n hn
  have hN := (Finset.mem_Ioo.mp hn).1.trans (Finset.mem_Ioo.mp hn).2
  simp only [Nat.div_div_self (Nat.gcd_dvd_right n N) hN.ne']

private theorem liouville_sq {n : ℕ} (hn : n ≠ 0) : λ₀ n ^ 2 = 1 := by
  rw [liouville_apply hn, ← pow_mul, mul_comm, pow_mul]
  norm_num

private theorem moebius_mul_mask (g u : ℕ) :
    μ₀ (g * u) = if g.Coprime u then μ₀ g * μ₀ u else 0 := by
  by_cases h : g.Coprime u
  · rw [ite_eq_left h]
    exact isMultiplicative_moebius.map_mul_of_coprime h
  · rw [ite_eq_right h]
    apply moebius_eq_zero_of_not_squarefree
    intro hs
    exact h (Nat.coprime_of_squarefree_mul hs)

private theorem reflection_factors {n N : ℕ} (hN : 0 < N) :
    let g := n.gcd N
    g * (N / g - n / g) = N - n := by
  dsimp
  obtain ⟨ha, hb, _⟩ := gcd_factors (n := n) hN
  rw [Nat.mul_sub, ha, hb]

/-- Exact reduction of arbitrary reflected functions to divisor layers. -/
theorem reflected_sum_layers {A : Type*} [AddCommMonoid A] (N : ℕ) (F : ℕ → ℕ → A) :
    (∑ n ∈ Finset.Ioo 0 N, F n (N - n)) =
      ∑ T ∈ N.divisors, ∑ u ∈ primitiveResidues T,
        F ((N / T) * u) ((N / T) * (T - u)) := by
  rw [← sum_divisor_layers N (fun g T u => F (g * u) (g * (T - u)))]
  apply Finset.sum_congr rfl
  intro n hn
  have hN := (Finset.mem_Ioo.mp hn).1.trans (Finset.mem_Ioo.mp hn).2
  rw [(gcd_factors (n := n) hN).1, reflection_factors hN]

/-- The completely multiplicative reflected Liouville splice. -/
theorem liouville_reflection_layers (N : ℕ) :
    (∑ n ∈ Finset.Ioo 0 N, λ₀ n * λ₀ (N - n)) =
      ∑ T ∈ N.divisors, ∑ u ∈ primitiveResidues T, λ₀ u * λ₀ (T - u) := by
  rw [reflected_sum_layers N (fun n v => λ₀ n * λ₀ v)]
  refine Finset.sum_congr rfl (fun T hT => Finset.sum_congr rfl (fun u hu => ?_))
  have hTd := Nat.mem_divisors.mp hT
  have hT0 : 0 < T := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).1.trans
    (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).2
  have hG := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hTd.2) hTd.1) hT0
  simp only [liouville_apply_mul]
  calc
    _ = λ₀ (N / T) ^ 2 * (λ₀ u * λ₀ (T - u)) := by ring
    _ = _ := by rw [liouville_sq hG.ne', one_mul]

/-- Möbius reflection retains an exact coprimality mask on both factors. -/
theorem moebius_reflection_layers (N : ℕ) :
    (∑ n ∈ Finset.Ioo 0 N, μ₀ n * μ₀ (N - n)) =
      ∑ T ∈ N.divisors, ∑ u ∈ primitiveResidues T,
        if (N / T).Coprime (u * (T - u)) then
          μ₀ (N / T) ^ 2 * (μ₀ u * μ₀ (T - u)) else 0 := by
  rw [reflected_sum_layers N (fun n v => μ₀ n * μ₀ v)]
  refine Finset.sum_congr rfl (fun T _ => Finset.sum_congr rfl (fun u _ => ?_))
  simp only [moebius_mul_mask, Nat.coprime_mul_iff_right]
  by_cases hu : (N / T).Coprime u
  · by_cases hv : (N / T).Coprime (T - u)
    · rw [ite_eq_left hu, ite_eq_left hv, ite_eq_left (And.intro hu hv)]
      ring
    · rw [ite_eq_left hu, ite_eq_right hv, ite_eq_right (fun h => hv h.2), mul_zero]
  · rw [ite_eq_right hu, zero_mul, ite_eq_right (fun h => hu h.1)]

/-- The mixed reflection retains the mask on the Möbius argument. -/
theorem mixed_reflection_layers (N : ℕ) :
    (∑ n ∈ Finset.Ioo 0 N, λ₀ n * μ₀ (N - n)) =
      ∑ T ∈ N.divisors, ∑ u ∈ primitiveResidues T,
        if (N / T).Coprime (T - u) then
          (λ₀ (N / T) * μ₀ (N / T)) * (λ₀ u * μ₀ (T - u)) else 0 := by
  rw [reflected_sum_layers N (fun n v => λ₀ n * μ₀ v)]
  refine Finset.sum_congr rfl (fun T _ => Finset.sum_congr rfl (fun u _ => ?_))
  simp only [liouville_apply_mul, moebius_mul_mask]
  by_cases h : (N / T).Coprime (T - u)
  · rw [ite_eq_left h, ite_eq_left h]
    ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- The affine sum is the ordinary reflected sum on a divisibility class. -/
theorem affine_reflection_reduce {a : ℕ} (ha : 0 < a) (N : ℕ) :
    (∑ n ∈ (Finset.Ioo 0 N).filter (fun n => a * n < N), λ₀ n * λ₀ (N - a * n)) =
      λ₀ a * ∑ m ∈ (Finset.Ioo 0 N).filter (fun m => a ∣ m), λ₀ m * λ₀ (N - m) := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij' (fun n _ => a * n) (fun m _ => m / a) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hnI, hnN⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr
      ⟨Nat.mul_pos ha (Finset.mem_Ioo.mp hnI).1, hnN⟩, dvd_mul_right a n⟩
  · intro m hm
    obtain ⟨hmI, hma⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm0, hmN⟩ := Finset.mem_Ioo.mp hmI
    have heq : a * (m / a) = m := by rw [mul_comm, Nat.div_mul_cancel hma]
    have hdiv := Nat.div_pos (Nat.le_of_dvd hm0 hma) ha
    have hdiv_le : m / a ≤ m := Nat.div_le_self m a
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hdiv, hdiv_le.trans_lt hmN⟩,
      by rw [heq]; exact hmN⟩
  · intro n _
    exact Nat.mul_div_cancel_left n ha
  · intro m hm
    rw [mul_comm, Nat.div_mul_cancel (Finset.mem_filter.mp hm).2]
  · intro n _
    simp only [liouville_apply_mul]
    calc
      _ = 1 * (λ₀ n * λ₀ (N - a * n)) := by rw [one_mul]
      _ = _ := by rw [← liouville_sq ha.ne']; ring

/-- In the layer with common divisor `g`, the affine mask has modulus `a / gcd a g`. -/
theorem affine_divisor_mask {a : ℕ} (ha : 0 < a) (g u : ℕ) :
    a ∣ g * u ↔ a / a.gcd g ∣ u := by
  let d := a.gcd g
  have hd : 0 < d := by
    dsimp [d]
    rw [Nat.gcd_comm]
    exact Nat.gcd_pos_of_pos_right g ha
  have hA : d * (a / d) = a := by
    rw [mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left a g)]
  have hg : d * (g / d) = g := by
    rw [mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right a g)]
  calc
    _ ↔ d * (a / d) ∣ d * ((g / d) * u) := by rw [← Nat.mul_assoc, hA, hg]
    _ ↔ a / d ∣ (g / d) * u := Nat.mul_dvd_mul_iff_left hd
    _ ↔ _ := (Nat.coprime_div_gcd_div_gcd hd).dvd_mul_left

private theorem liouville_sign {n : ℕ} (hn : n ≠ 0) : λ₀ n = -1 ∨ λ₀ n = 1 := by
  have h : (λ₀ n - 1) * (λ₀ n + 1) = 0 := by nlinarith [liouville_sq hn]
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

private theorem reflection_first_moment (N : ℕ) :
    (∑ n ∈ Finset.Ioo 0 N, λ₀ (N - n)) = ∑ n ∈ Finset.Ioo 0 N, λ₀ n := by
  refine Finset.sum_bij' (fun n _ => N - n) (fun n _ => N - n) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    have h := Finset.mem_Ioo.mp hn
    exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
  · intro n hn
    have h := Finset.mem_Ioo.mp hn
    exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
  · intro n hn
    have h := Finset.mem_Ioo.mp hn
    omega
  · intro n hn
    have h := Finset.mem_Ioo.mp hn
    omega
  · intros
    rfl

/-- The exact algebraic four-symbol identity, before applying any analytic estimates. -/
theorem four_symbol_identity (N : ℕ) (σ τ : ℤ) (hσ : σ = -1 ∨ σ = 1)
    (hτ : τ = -1 ∨ τ = 1) :
    4 * (((Finset.Ioo 0 N).filter (fun n => λ₀ n = σ ∧ λ₀ (N - n) = τ)).card : ℤ) =
      ((N - 1 : ℕ) : ℤ) + (σ + τ) * (∑ n ∈ Finset.Ioo 0 N, λ₀ n) +
        (σ * τ) * ∑ n ∈ Finset.Ioo 0 N, λ₀ n * λ₀ (N - n) := by
  have hLocal (n : ℕ) (hn : n ∈ Finset.Ioo 0 N) :
      (if λ₀ n = σ ∧ λ₀ (N - n) = τ then (4 : ℤ) else 0) =
        1 + σ * λ₀ n + τ * λ₀ (N - n) + (σ * τ) * (λ₀ n * λ₀ (N - n)) := by
    obtain ⟨h0, hN⟩ := Finset.mem_Ioo.mp hn
    rcases liouville_sign h0.ne' with h₁ | h₁ <;>
      rcases liouville_sign (show N - n ≠ 0 by omega) with h₂ | h₂ <;>
      rcases hσ with hσ | hσ <;> rcases hτ with hτ | hτ <;> norm_num [h₁, h₂, hσ, hτ]
  calc
    _ = ∑ n ∈ Finset.Ioo 0 N, if λ₀ n = σ ∧ λ₀ (N - n) = τ then (4 : ℤ) else 0 := by
      rw [← Finset.sum_filter]
      simp [mul_comm]
    _ = _ := by
      simp_rw [Finset.sum_congr rfl hLocal, Finset.sum_add_distrib, ← Finset.mul_sum,
        reflection_first_moment, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioo,
        Nat.sub_zero]
      ring

/-! ## Strict interior window parameters -/

/-- Window and trace exponents. -/
structure WindowParams where
  alpha : ℝ
  beta : ℝ
  jmath : ℝ
  rho : ℝ
  gamma : ℝ

/-- The strict inequalities needed by the expanded-window parameter chain. -/
structure WindowInterior (p : WindowParams) : Prop where
  alpha_pos : 0 < p.alpha
  alpha_lt_beta : p.alpha < p.beta
  jmath_pos : 0 < p.jmath
  trace_lower : p.beta + p.jmath < p.rho
  trace_upper : p.rho < 1 - p.beta - p.jmath
  beta_lt_gamma : p.beta < p.gamma
  gamma_lt_one : p.gamma < 1

/-- Every strict double-sieve saving has a feasible parameter allocation. -/
theorem exists_double_window {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∃ p : WindowParams, WindowInterior p ∧ c < 2 * (p.beta - p.alpha) := by
  let e := 1 - c
  refine ⟨⟨e / 8, 1 / 2 - e / 8, e / 32, 1 / 2, 3 / 4 - e / 16⟩, ?_, ?_⟩
  · constructor <;> dsimp [e] <;> linarith
  · dsimp [e]
    linarith

/-- Every strict single-sieve saving has a feasible parameter allocation. -/
theorem exists_single_window {c : ℝ} (hc : 0 < c) (hc' : c < 1 / 2) :
    ∃ p : WindowParams, WindowInterior p ∧ c < p.beta - p.alpha := by
  obtain ⟨p, hp, hw⟩ := exists_double_window (c := 2 * c) (by linarith) (by linarith)
  exact ⟨p, hp, by linarith⟩

/-! ## Rough Vaughan decomposition -/

/-- Rough support includes the integer one. -/
def Rough (z n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → z < p

/-- A product is rough precisely when both factors are rough. -/
theorem rough_mul (z m n : ℕ) : Rough z (m * n) ↔ Rough z m ∧ Rough z n := by
  constructor
  · intro h
    exact ⟨fun p hp hd => h p hp (hd.trans (dvd_mul_right m n)),
      fun p hp hd => h p hp (hd.trans (dvd_mul_left n m))⟩
  · rintro ⟨hm, hn⟩ p hp hd
    exact (hp.dvd_mul.mp hd).elim (hm p hp) (hn p hp)

private def restrictTo (f : ArithmeticFunction ℝ) (P : ℕ → Prop) [DecidablePred P] : ArithmeticFunction ℝ :=
  ⟨fun n => if P n then f n else 0, by by_cases h : P 0 <;> simp [h]⟩

/-- Restriction to the support of the rough indicator. -/
def onRough (z : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ := by
  classical
  exact restrictTo f (Rough z)

/-- Lower truncation for an arithmetic function. -/
def cutoffLE (f : ArithmeticFunction ℝ) (U : ℕ) : ArithmeticFunction ℝ :=
  restrictTo f (fun n => n ≤ U)

/-- Upper truncation for an arithmetic function. -/
def cutoffGT (f : ArithmeticFunction ℝ) (U : ℕ) : ArithmeticFunction ℝ :=
  restrictTo f (fun n => U < n)

private theorem cutoff_partition (f : ArithmeticFunction ℝ) (U : ℕ) :
    cutoffLE f U + cutoffGT f U = f := by
  ext n
  change (if n ≤ U then f n else 0) + (if U < n then f n else 0) = f n
  by_cases h : n ≤ U
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h), add_zero]
  · rw [ite_eq_right h, ite_eq_left (Nat.lt_of_not_ge h), zero_add]

private theorem onRough_mul (z : ℕ) (f g : ArithmeticFunction ℝ) :
    onRough z (f * g) = onRough z f * onRough z g := by
  classical
  ext n
  rw [ArithmeticFunction.mul_apply (f := onRough z f) (g := onRough z g)]
  change (if Rough z n then (f * g) n else 0) =
    ∑ x ∈ n.divisorsAntidiagonal,
      (if Rough z x.1 then f x.1 else 0) * (if Rough z x.2 then g x.2 else 0)
  by_cases hn : Rough z n
  · rw [ite_eq_left hn, ArithmeticFunction.mul_apply]
    apply Finset.sum_congr rfl
    intro x hx
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hprod' : Rough z (x.1 * x.2) := by rwa [hprod]
    obtain ⟨h₁, h₂⟩ := (rough_mul z x.1 x.2).mp hprod'
    rw [ite_eq_left h₁, ite_eq_left h₂]
  · rw [ite_eq_right hn]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hx).1
    by_cases h₁ : Rough z x.1
    · have h₂ : ¬ Rough z x.2 := fun h₂ => hn (hprod ▸ (rough_mul z x.1 x.2).mpr ⟨h₁, h₂⟩)
      rw [ite_eq_right h₂, mul_zero]
    · rw [ite_eq_right h₁, zero_mul]

private theorem onRough_one (z : ℕ) : onRough z (1 : ArithmeticFunction ℝ) = 1 := by
  classical
  ext n
  change (if Rough z n then (1 : ArithmeticFunction ℝ) n else 0) =
    (1 : ArithmeticFunction ℝ) n
  by_cases h : n = 1
  · subst n
    have hr : Rough z 1 := by
      intro p hp hd
      exact (hp.ne_one (Nat.dvd_one.mp hd)).elim
    rw [ite_eq_left hr]
  · simp [h]

/-- The rough indicator, viewed as an arithmetic function. -/
def roughOne (z : ℕ) : ArithmeticFunction ℝ :=
  onRough z (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

/-- Möbius restricted to rough integers. -/
def roughMoebius (z : ℕ) : ArithmeticFunction ℝ := onRough z (μ₀ : ArithmeticFunction ℝ)

/-- Von Mangoldt restricted to rough integers. -/
def roughMangoldt (z : ℕ) : ArithmeticFunction ℝ := onRough z ArithmeticFunction.vonMangoldt

/-- The logarithm restricted to rough integers. -/
def roughLog (z : ℕ) : ArithmeticFunction ℝ := onRough z ArithmeticFunction.log

/-- The rough Möbius coefficient is the Dirichlet inverse of the rough indicator. -/
theorem rough_inverse (z : ℕ) : roughMoebius z * roughOne z = 1 := by
  rw [roughMoebius, roughOne, ← onRough_mul, coe_moebius_mul_coe_zeta, onRough_one]

/-- Convolution with the rough indicator sends rough von Mangoldt to the rough logarithm. -/
theorem rough_mangoldt_mul (z : ℕ) : roughMangoldt z * roughOne z = roughLog z := by
  rw [roughMangoldt, roughOne, roughLog, ← onRough_mul, vonMangoldt_mul_zeta]

/-- Exact rough Vaughan identity at arbitrary positive or zero cutoffs. -/
theorem rough_vaughan (z U V : ℕ) :
    roughMangoldt z = cutoffLE (roughMangoldt z) V +
      cutoffLE (roughMoebius z) U * roughLog z -
      (cutoffLE (roughMoebius z) U * cutoffLE (roughMangoldt z) V) * roughOne z +
      cutoffGT (roughMoebius z) U * (cutoffGT (roughMangoldt z) V * roughOne z) := by
  let G := roughMangoldt z
  let ν := roughMoebius z
  let R := roughOne z
  have hG := cutoff_partition G V
  have hν := cutoff_partition ν U
  have hR : ν * R = 1 := rough_inverse z
  have hLog : roughLog z = (cutoffLE G V + cutoffGT G V) * R := by
    rw [hG]
    exact (rough_mangoldt_mul z).symm
  change G = cutoffLE G V + cutoffLE ν U * roughLog z -
    (cutoffLE ν U * cutoffLE G V) * R + cutoffGT ν U * (cutoffGT G V * R)
  calc
    G = cutoffLE G V + cutoffGT G V := hG.symm
    _ = cutoffLE G V + (ν * R) * cutoffGT G V := by rw [hR, one_mul]
    _ = cutoffLE G V + ((cutoffLE ν U + cutoffGT ν U) * R) * cutoffGT G V := by rw [hν]
    _ = _ := by rw [hLog]; ring

/-- The two Type I coefficient cutoffs, with the convolution length bounded by the product. -/
theorem vaughan_type_I_support (z U V q : ℕ) :
    (U < q → cutoffLE (roughMoebius z) U q = 0) ∧
    (U * V < q → (cutoffLE (roughMoebius z) U * cutoffLE (roughMangoldt z) V) q = 0) := by
  constructor
  · intro h
    change (if q ≤ U then roughMoebius z q else 0) = 0
    rw [ite_eq_right (not_le_of_gt h)]
  · intro h
    rw [ArithmeticFunction.mul_apply]
    apply Finset.sum_eq_zero
    intro x hx
    have hp := (Nat.mem_divisorsAntidiagonal.mp hx).1
    change (if x.1 ≤ U then roughMoebius z x.1 else 0) *
      (if x.2 ≤ V then roughMangoldt z x.2 else 0) = 0
    by_cases h₁ : x.1 ≤ U
    · have h₂ : ¬ x.2 ≤ V := fun h₂ =>
        (not_le_of_gt h) (hp ▸ Nat.mul_le_mul h₁ h₂)
      rw [ite_eq_right h₂, mul_zero]
    · rw [ite_eq_right h₁, zero_mul]

/-- The Type II factors vanish at and below their respective cutoffs. -/
theorem vaughan_type_II_support (z U V m n : ℕ) :
    (m ≤ U → cutoffGT (roughMoebius z) U m = 0) ∧
    (n ≤ V → (cutoffGT (roughMangoldt z) V * roughOne z) n = 0) := by
  constructor
  · intro h
    change (if U < m then roughMoebius z m else 0) = 0
    rw [ite_eq_right (not_lt_of_ge h)]
  · intro h
    rw [ArithmeticFunction.mul_apply]
    apply Finset.sum_eq_zero
    intro x hx
    have h₁ := Nat.mem_divisorsAntidiagonal.mp hx
    have hdiv : x.1 ∣ n := ⟨x.2, h₁.1.symm⟩
    have hle := (Nat.le_of_dvd (Nat.pos_of_ne_zero h₁.2) hdiv).trans h
    change (if V < x.1 then roughMangoldt z x.1 else 0) * roughOne z x.2 = 0
    rw [ite_eq_right (not_lt_of_ge hle), zero_mul]

/-- Both Type II coefficients are supported on rough integers. -/
theorem vaughan_type_II_rough (z U V m n : ℕ) :
    (¬ Rough z m → cutoffGT (roughMoebius z) U m = 0) ∧
    (¬ Rough z n → (cutoffGT (roughMangoldt z) V * roughOne z) n = 0) := by
  classical
  constructor
  · intro hm
    change (if U < m then if Rough z m then (μ₀ m : ℝ) else 0 else 0) = 0
    rw [ite_eq_right hm]
    split <;> rfl
  · intro hn
    rw [ArithmeticFunction.mul_apply]
    apply Finset.sum_eq_zero
    intro x hx
    have hp := (Nat.mem_divisorsAntidiagonal.mp hx).1
    change (if V < x.1 then if Rough z x.1 then ArithmeticFunction.vonMangoldt x.1 else 0 else 0) *
      (if Rough z x.2 then (ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.2 else 0) = 0
    by_cases h₁ : Rough z x.1
    · have h₂ : ¬ Rough z x.2 := fun h₂ => hn (hp ▸ (rough_mul z x.1 x.2).mpr ⟨h₁, h₂⟩)
      rw [ite_eq_right h₂, mul_zero]
    · rw [ite_eq_right h₁]
      split <;> exact zero_mul _

/-! ## Assembly with explicit analytic inputs -/

/-- The sole zero-free input used by the analytic argument. -/
def DirichletSevenEighths : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    7 / 8 < s.re → ¬ (χ = 1 ∧ s = 1) → χ.LFunction s ≠ 0

/-- A real-valued reflected correlation with a two-variable kernel. -/
def reflected (F : ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioo 0 N, F n (N - n)

/-- The actual contribution of one divisor layer. -/
def reflectedLayer (F : ℕ → ℕ → ℝ) (N T : ℕ) : ℝ :=
  ∑ u ∈ primitiveResidues T, F ((N / T) * u) ((N / T) * (T - u))

private def llKernel (n v : ℕ) : ℝ := (λ₀ n : ℝ) * (λ₀ v : ℝ)

private def mmKernel (n v : ℕ) : ℝ := (μ₀ n : ℝ) * (μ₀ v : ℝ)

private def lmKernel (n v : ℕ) : ℝ := (λ₀ n : ℝ) * (μ₀ v : ℝ)

private def affineKernel (a n v : ℕ) : ℝ := if a ∣ n then llKernel n v else 0

/-- Sum of the four absolute layer contributions, with the affine residue restriction. -/
def convolutionLayerNorm (a N T : ℕ) : ℝ :=
  |reflectedLayer llKernel N T| + |reflectedLayer mmKernel N T| +
    |reflectedLayer lmKernel N T| + |reflectedLayer (affineKernel a) N T|

/-- Sum of the absolute values of the four correlations in Theorem 1. -/
def convolutionNorm (a N : ℕ) : ℝ :=
  |reflected llKernel N| + |reflected mmKernel N| + |reflected lmKernel N| +
    |∑ n ∈ (Finset.Ioo 0 N).filter (fun n => a * n < N), llKernel n (N - a * n)|

/-- Logarithmic gain evaluated at the original total. -/
def logGain (c : ℝ) (N : ℕ) : ℝ := Real.rpow (Real.log (N : ℝ)) (-c)

private theorem affine_abs (a N : ℕ) (ha : 0 < a) :
    |∑ n ∈ (Finset.Ioo 0 N).filter (fun n => a * n < N), llKernel n (N - a * n)| =
      |reflected (affineKernel a) N| := by
  have h := congrArg (fun x : ℤ => (x : ℝ)) (affine_reflection_reduce ha N)
  push_cast at h
  have hLam : |(λ₀ a : ℝ)| = 1 := by
    rcases liouville_sign ha.ne' with h | h <;> norm_num [h]
  unfold reflected affineKernel
  rw [← Finset.sum_filter]
  change |∑ n ∈ (Finset.Ioo 0 N).filter (fun n => a * n < N),
      (λ₀ n : ℝ) * (λ₀ (N - a * n) : ℝ)| =
    |∑ m ∈ (Finset.Ioo 0 N).filter (fun m => a ∣ m),
      (λ₀ m : ℝ) * (λ₀ (N - m) : ℝ)|
  rw [h, abs_mul, hLam, one_mul]

private theorem reflected_abs_bound (F : ℕ → ℕ → ℝ) (N : ℕ) :
    |reflected F N| ≤ ∑ T ∈ N.divisors, |reflectedLayer F N T| := by
  rw [reflected, reflected_sum_layers N F]
  exact Finset.abs_sum_le_sum_abs _ _

/-- The analytic layer bounds combine using the totient weights and the exact splice. -/
theorem assemble_layer_bound (a N : ℕ) (ha : 0 < a) (C w : ℝ) (err : ℕ → ℝ)
    (h : ∀ T ∈ N.divisors, convolutionLayerNorm a N T ≤ C * (T.totient : ℝ) * w + err T) :
    convolutionNorm a N ≤ C * (N : ℝ) * w + ∑ T ∈ N.divisors, err T := by
  unfold convolutionNorm
  rw [affine_abs a N ha]
  calc
    _ ≤ ∑ T ∈ N.divisors, convolutionLayerNorm a N T := by
      simp only [convolutionLayerNorm, Finset.sum_add_distrib]
      exact add_le_add (add_le_add (add_le_add (reflected_abs_bound llKernel N)
        (reflected_abs_bound mmKernel N)) (reflected_abs_bound lmKernel N))
        (reflected_abs_bound (affineKernel a) N)
    _ ≤ ∑ T ∈ N.divisors, (C * (T.totient : ℝ) * w + err T) := Finset.sum_le_sum h
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      have ht : (∑ T ∈ N.divisors, (T.totient : ℝ)) = (N : ℝ) := by
        exact_mod_cast Nat.sum_totient N
      rw [ht]

private def primeReflection (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioo 0 N).filter Nat.Prime, f (N - p)

private def weightedPrimeReflection (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioo 0 N).filter Nat.Prime, Real.log (p : ℝ) * f (N - p)

/-- The prime correlations in Theorem 2. -/
def primeReflectionNorm (N : ℕ) : ℝ :=
  |primeReflection (fun n => (λ₀ n : ℝ)) N| + |primeReflection (fun n => (μ₀ n : ℝ)) N|

/-- Normalized weighted-prime estimates supplied by the analytic argument. -/
def normalizedWeightedPrimeNorm (N : ℕ) : ℝ :=
  |weightedPrimeReflection (fun n => (λ₀ n : ℝ)) N / Real.log (N : ℝ)| +
    |weightedPrimeReflection (fun n => (μ₀ n : ℝ)) N / Real.log (N : ℝ)|

/-- Error for replacing each normalized prime log weight by one. -/
def primeDeweightingError (N : ℕ) : ℝ :=
  |primeReflection (fun n => (λ₀ n : ℝ)) N -
    weightedPrimeReflection (fun n => (λ₀ n : ℝ)) N / Real.log (N : ℝ)| +
  |primeReflection (fun n => (μ₀ n : ℝ)) N -
    weightedPrimeReflection (fun n => (μ₀ n : ℝ)) N / Real.log (N : ℝ)|

/-- Analytic estimates used by the finite assembly. The layer bound includes the
small-divisor and mask-truncation budget in `err`. No analytic estimate is asserted
by the kernel-checked identity modules. -/
structure Paper29Inputs : Prop where
  zero_free : DirichletSevenEighths
  layer_estimate : DirichletSevenEighths → ∀ a : ℕ, 0 < a → ∀ c : ℝ, 0 < c → c < 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 3 ≤ N → ∃ err : ℕ → ℝ,
      (∀ T ∈ N.divisors, convolutionLayerNorm a N T ≤ C * (T.totient : ℝ) * logGain c N + err T) ∧
      (∑ T ∈ N.divisors, err T) ≤ C * (N : ℝ) * logGain c N
  prime_estimate : DirichletSevenEighths → ∀ c : ℝ, 0 < c → c < 1 / 2 →
    ∃ Nmin : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, Nmin ≤ N →
      normalizedWeightedPrimeNorm N + primeDeweightingError N ≤ C * (N : ℝ) * logGain (1 + c) N
  liouville_mean : DirichletSevenEighths → ∀ c : ℝ, 0 < c → c < 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 3 ≤ N →
      |∑ n ∈ Finset.Ioo 0 N, (λ₀ n : ℝ)| ≤ C * (N : ℝ) * logGain c N

set_option maxHeartbeats 1000000 in
/-- Formal assembly of Theorem 1 from the stated analytic layer estimate. -/
theorem convolution_theorem (input : Paper29Inputs) (a : ℕ) (ha : 0 < a) (c : ℝ)
    (hc : 0 < c) (hc' : c < 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 3 ≤ N →
      convolutionNorm a N ≤ C * (N : ℝ) * logGain c N := by
  obtain ⟨C, hC, h⟩ := input.layer_estimate input.zero_free a ha c hc hc'
  refine ⟨2 * C, by linarith, ?_⟩
  intro N hN
  obtain ⟨err, hl, he⟩ := h N hN
  calc
    _ ≤ C * (N : ℝ) * logGain c N + ∑ T ∈ N.divisors, err T :=
      assemble_layer_bound a N ha C (logGain c N) err hl
    _ ≤ C * (N : ℝ) * logGain c N + C * (N : ℝ) * logGain c N := add_le_add le_rfl he
    _ = _ := by rw [two_mul, add_mul, add_mul]

/-- Formal deweighting assembly for all sufficiently large totals, with no parity hypothesis. -/
theorem prime_reflection_theorem (input : Paper29Inputs) (c : ℝ) (hc : 0 < c)
    (hc' : c < 1 / 2) : ∃ Nmin : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, Nmin ≤ N →
      primeReflectionNorm N ≤ C * (N : ℝ) * logGain (1 + c) N := by
  obtain ⟨Nmin, C, hC, h⟩ := input.prime_estimate input.zero_free c hc hc'
  refine ⟨Nmin, C, hC, ?_⟩
  intro N hN
  have tri (x y : ℝ) : |x| ≤ |y| + |x - y| := by
    calc
      |x| = |(x - y) + y| := by rw [sub_add_cancel]
      _ ≤ |x - y| + |y| := abs_add_le _ _
      _ = _ := add_comm _ _
  let wLam := weightedPrimeReflection (fun n => (λ₀ n : ℝ)) N / Real.log (N : ℝ)
  let wMu := weightedPrimeReflection (fun n => (μ₀ n : ℝ)) N / Real.log (N : ℝ)
  unfold primeReflectionNorm
  calc
    _ ≤ (|wLam| + |primeReflection (fun n => (λ₀ n : ℝ)) N - wLam|) +
        (|wMu| + |primeReflection (fun n => (μ₀ n : ℝ)) N - wMu|) :=
      add_le_add (tri _ wLam) (tri _ wMu)
    _ = normalizedWeightedPrimeNorm N + primeDeweightingError N := by
      unfold normalizedWeightedPrimeNorm primeDeweightingError
      dsimp [wLam, wMu]
      ring
    _ ≤ _ := h N hN

/-- Formal assembly of the Corrádi–Kátai four-symbol asymptotic. -/
theorem four_symbol_theorem (input : Paper29Inputs) (c : ℝ) (hc : 0 < c) (hc' : c < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (_ : 3 ≤ N) (σ τ : ℤ), (σ = -1 ∨ σ = 1) →
      (τ = -1 ∨ τ = 1) →
      |(((Finset.Ioo 0 N).filter (fun n => λ₀ n = σ ∧ λ₀ (N - n) = τ)).card : ℝ) -
        ((N - 1 : ℕ) : ℝ) / 4| ≤ C * (N : ℝ) * logGain c N := by
  obtain ⟨C, hC, hCbound⟩ := convolution_theorem input 1 Nat.one_pos c hc hc'
  obtain ⟨D, hD, hDbound⟩ := input.liouville_mean input.zero_free c hc hc'
  refine ⟨(2 * D + C) / 4, by linarith, ?_⟩
  intro N hN σ τ hσ hτ
  have hconv : |reflected llKernel N| ≤ C * (N : ℝ) * logGain c N := by
    apply le_trans _ (hCbound N hN)
    unfold convolutionNorm
    exact le_trans (le_add_of_nonneg_right (abs_nonneg _))
      (le_trans (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_right (abs_nonneg _)))
  have hmean := hDbound N hN
  have hsum : |(σ : ℝ) + (τ : ℝ)| ≤ 2 := by
    rcases hσ with hσ | hσ <;> rcases hτ with hτ | hτ <;> norm_num [hσ, hτ]
  have hprod : |(σ : ℝ) * (τ : ℝ)| = 1 := by
    rcases hσ with hσ | hσ <;> rcases hτ with hτ | hτ <;> norm_num [hσ, hτ]
  have hcount := congrArg (fun n : ℤ => (n : ℝ)) (four_symbol_identity N σ τ hσ hτ)
  push_cast at hcount
  let A : ℝ := (((Finset.Ioo 0 N).filter (fun n => λ₀ n = σ ∧ λ₀ (N - n) = τ)).card : ℝ)
  let S : ℝ := ∑ n ∈ Finset.Ioo 0 N, (λ₀ n : ℝ)
  change 4 * A = ((N - 1 : ℕ) : ℝ) + ((σ : ℝ) + (τ : ℝ)) * S +
    ((σ : ℝ) * (τ : ℝ)) * reflected llKernel N at hcount
  change |A - ((N - 1 : ℕ) : ℝ) / 4| ≤ _
  have heq : (A - ((N - 1 : ℕ) : ℝ) / 4) =
      (((σ : ℝ) + (τ : ℝ)) * S + ((σ : ℝ) * (τ : ℝ)) * reflected llKernel N) / 4 := by
    linarith only [hcount]
  rw [heq, abs_div, abs_of_nonneg (by norm_num : 0 ≤ (4 : ℝ))]
  apply (div_le_iff₀ (by norm_num : 0 < (4 : ℝ))).2
  calc
    _ ≤ |((σ : ℝ) + (τ : ℝ)) * S| + |((σ : ℝ) * (τ : ℝ)) * reflected llKernel N| :=
      abs_add_le _ _
    _ ≤ 2 * |S| + |reflected llKernel N| := by
      rw [abs_mul, abs_mul, hprod, one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hsum (abs_nonneg S)) le_rfl
    _ ≤ 2 * (D * (N : ℝ) * logGain c N) + C * (N : ℝ) * logGain c N :=
      add_le_add (mul_le_mul_of_nonneg_left hmean (by norm_num)) hconv
    _ = _ := by ring

/-- The arithmetic totient weights in the divisor splice sum to the total. -/
theorem totient_divisor_sum (N : ℕ) : (∑ T ∈ N.divisors, T.totient) = N :=
  Nat.sum_totient N

/-! ## Finite phase on the unit side -/

/-- The character coefficient of the phase on units, with the other argument unrestricted. -/
def omegaPhase {q : ℕ} [NeZero q] (c n : ZMod q) (χ : DirichletCharacter ℂ q) : ℂ :=
  (q.totient : ℂ)⁻¹ * ∑ t : (ZMod q)ˣ,
    ZMod.stdAddChar (c * n * (t : ZMod q)) * χ ((t : ZMod q)⁻¹)

theorem omegaPhase_expansion {q : ℕ} [NeZero q] (c n : ZMod q) (u : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, omegaPhase c n χ * χ (u : ZMod q)) =
      ZMod.stdAddChar (c * n * (u : ZMod q)) := by
  classical
  let F (t : (ZMod q)ˣ) : ℂ := ZMod.stdAddChar (c * n * (t : ZMod q))
  have hq : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  calc
    _ = (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, ∑ t : (ZMod q)ˣ,
        F t * (χ ((t : ZMod q)⁻¹) * χ (u : ZMod q)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      unfold omegaPhase
      rw [mul_assoc, Finset.sum_mul]
      simp only [F, mul_assoc]
    _ = (q.totient : ℂ)⁻¹ * ∑ t : (ZMod q)ˣ,
        if t = u then F t * (q.totient : ℂ) else 0 := by
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ t.isUnit]
      simp [Units.val_inj]
    _ = F u := by
      simp [mul_comm (F u), hq]

theorem norm_omegaPhase_le_one {q : ℕ} [NeZero q] (c n : ZMod q)
    (χ : DirichletCharacter ℂ q) : ‖omegaPhase c n χ‖ ≤ 1 := by
  classical
  have hp : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hsum : ‖∑ t : (ZMod q)ˣ,
      ZMod.stdAddChar (c * n * (t : ZMod q)) * χ ((t : ZMod q)⁻¹)‖ ≤ q.totient := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _t : (ZMod q)ˣ, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro t _
        rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
        exact χ.norm_le_one _
      _ = _ := by simp [ZMod.card_units_eq_totient]
  rw [omegaPhase, norm_mul, norm_inv, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hp.le)).trans (by simp [hp.ne'])

section Births

variable {D B : Type*} [Fintype D] [DecidableEq D]

/-- Number of cycles including singleton cycles at all fixed performed addresses. -/
def birthCycleCount (σ : Equiv.Perm D) : ℕ :=
  Fintype.card D - σ.cycleType.sum + σ.cycleType.card

/-- Number of independent value equalities prescribed by the cycles. -/
def birthRank (σ : Equiv.Perm D) : ℕ :=
  Fintype.card D - birthCycleCount σ

private theorem birthCardLeSum (s : Multiset ℕ) (hs : ∀ x ∈ s, 1 ≤ x) :
    s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons n s ih =>
    have hn := hs n (by simp)
    have h := ih fun x hx => hs x (by simp [hx])
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

theorem birthRank_eq_sum_sub_card (σ : Equiv.Perm D) :
    birthRank σ = σ.cycleType.sum - σ.cycleType.card := by
  unfold birthRank birthCycleCount
  have h := σ.sum_cycleType_le
  omega

theorem birth_sign_eq_rank (σ : Equiv.Perm D) :
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^ birthRank σ := by
  rw [Equiv.Perm.sign_of_cycleType, birthRank_eq_sum_sub_card]
  have h := birthCardLeSum σ.cycleType
    (fun _ hx => (by have := Equiv.Perm.two_le_of_mem_cycleType hx; omega))
  have he : σ.cycleType.sum + σ.cycleType.card =
      σ.cycleType.sum - σ.cycleType.card + 2 * σ.cycleType.card := by omega
  rw [he, pow_add, pow_mul]
  simp

/-- The signed indicator that a permutation preserves the performed birth values. -/
noncomputable def birthPermutationWeight (b : D → B) (σ : Equiv.Perm D) : ℤ := by
  classical
  exact if ∀ x, b (σ x) = b x then ↑(Equiv.Perm.sign σ) else 0

theorem birth_signed_sum_eq_distinct (b : D → B) :
    ∑ σ : Equiv.Perm D, birthPermutationWeight b σ =
      @ite ℤ (Function.Injective b) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases h : Function.Injective b
  · simp only [h, ite_true]
    rw [Finset.sum_eq_single (1 : Equiv.Perm D)]
    · simp [birthPermutationWeight]
    · intro σ _ hσ
      have hp : ¬ ∀ x, b (σ x) = b x := by
        intro ht
        exact hσ (Equiv.ext fun x => h (ht x))
      simp [birthPermutationWeight, hp]
    · simp
  · simp only [h, ite_false]
    have hex : ∃ x y, b x = b y ∧ x ≠ y := by
      by_contra nh
      apply h
      intro x y hxy
      by_contra hne
      exact nh ⟨x, y, hxy, hne⟩
    obtain ⟨x, y, hxy, hne⟩ := hex
    let τ : Equiv.Perm D := Equiv.swap x y
    have hτ (z : D) : b (τ z) = b z := by
      change b (Equiv.swap x y z) = b z
      rw [Equiv.swap_apply_def]
      split_ifs with ha hb
      · simpa [ha] using hxy.symm
      · simpa [hb] using hxy
      · rfl
    have hswap (σ : Equiv.Perm D) : birthPermutationWeight b (τ * σ) =
        -birthPermutationWeight b σ := by
      have hs : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hne
      by_cases hp : ∀ z, b (σ z) = b z
      · simp [birthPermutationWeight, hp, hτ, Equiv.Perm.sign_mul, hs]
      · simp [birthPermutationWeight, hp, hτ]
    have he : (∑ σ : Equiv.Perm D, birthPermutationWeight b σ) =
        ∑ σ : Equiv.Perm D, -birthPermutationWeight b σ := by
      exact Fintype.sum_equiv (Equiv.mulLeft τ).symm _ _
        (fun σ => by
          rw [← hswap]
          congr 1
          simp)
    rw [Finset.sum_neg_distrib] at he
    omega

/-- Potential addresses whose birth actually occurred. -/
abbrev PerformedBirth {A C : Type*} (b : A → Option C) :=
  {a : A // b a ≠ none}

/-- Absent birth addresses are not included in the permutation domain. -/
theorem birth_signed_sum_on_performed {A C : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq C] (b : A → Option C) :
    ∑ σ : Equiv.Perm (PerformedBirth b), birthPermutationWeight (fun x => b x.val) σ =
      @ite ℤ (Function.Injective (fun x : PerformedBirth b => b x.val))
        (Classical.propDecidable _) 1 0 := by
  classical
  exact birth_signed_sum_eq_distinct (D := PerformedBirth b) (B := Option C) _

end Births

private def fixtureCycleCount (p : List ℕ) : ℕ :=
  (List.range p.length).countP fun i =>
    (List.range p.length).all fun k =>
      decide (i ≤ ((fun j => p[j]?.getD j)^[k]) i)

private def fixtureInversionCount (p : List ℕ) : ℕ :=
  ((List.range p.length).map fun i =>
    (List.range i).countP fun j => decide (p[i]?.getD i < p[j]?.getD j)).sum

private def fixtureInserts (x : ℕ) : List ℕ → List (List ℕ)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (fixtureInserts x ys).map (y :: ·)

private def fixturePermutations : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: xs => (fixturePermutations xs).flatMap (fixtureInserts x)

private def fixtureRankHistogram (births : List (Option ℕ)) (ranks : ℕ) : List ℚ :=
  let tags := births.filterMap id
  let addresses := List.range tags.length
  let perms := (fixturePermutations addresses).filter fun p =>
    addresses.all fun i => tags[p[i]?.getD i]? == tags[i]?
  (List.range ranks).map fun r =>
    (perms.filter fun p => p.length - fixtureCycleCount p == r).foldl
      (fun s p => s + (-1 : ℚ) ^ fixtureInversionCount p) 0

theorem double_birth_rank_fixture :
    fixtureRankHistogram [some 3, none, none, none, some 5, some 3, some 5, none] 3 =
      [1, -2, 1] := by decide +kernel

theorem triple_birth_rank_fixture :
    fixtureRankHistogram [some 3, none, none, none, some 5, some 3, some 5, some 3] 4 =
      [1, -4, 5, -2] := by decide +kernel

private def parityCompletions (a b : Fin 2) : Finset (Fin 2 × Fin 2) :=
  Finset.univ.filter fun cd =>
    (a.val * cd.2.val + b.val * cd.1.val) % 2 = 1

theorem parity_completion_count_odd_odd : (parityCompletions 1 1).card = 2 := by
  decide +kernel

theorem parity_completion_count_odd_even : (parityCompletions 1 0).card = 2 := by
  decide +kernel

private def oddFirstRootCompletions : Finset (Fin 2 × (Fin 2 × Fin 2)) :=
  Finset.univ.filter fun root => root.2 ∈ parityCompletions 1 root.1

/-- The two completion classes are distinguished by the second first-column entry. -/
theorem parity_completion_count_union : oddFirstRootCompletions.card = 4 := by
  decide +kernel

end FareyGoldbach.QuantitativeReflectedChowla
