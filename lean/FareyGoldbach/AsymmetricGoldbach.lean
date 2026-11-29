import FareyGoldbach.Defs
import FareyGoldbach.VoronoiCells
import FareyGoldbach.SharpRankin
import FareyGoldbach.AdditiveLargeSieve
import FareyGoldbach.MidscaleLocalizedParity

/-!
# Paper 7: asymmetric Goldbach reductions

This module proves the stated reductions. The analytic estimates used in the
asymptotic theorems are explicit hypotheses with their own domains and uniformity.
-/

open Filter MeasureTheory
open scoped BigOperators Topology

namespace FareyGoldbach.AsymmetricGoldbach

noncomputable section

/-! ## Major- and minor-arc geometry -/

/-- The inverse image in ℝ of a closed major arc on ℝ/ℤ. -/
def majorArc (M W : ℝ) (c : RatCenter) : Set ℝ :=
  {α | |wrap (α - c.val)| ≤ W / ((c.q : ℝ) * M)}

/-- Distinct reduced centers give disjoint torus major arcs. -/
theorem arc_disjoint {M W : ℝ} {Q : ℕ} {c₁ c₂ : RatCenter}
    (hM : 0 < M) (hW : 0 < W) (hc₁ : c₁.q ≤ Q) (hc₂ : c₂.q ≤ Q)
    (hne : c₁ ≠ c₂) (hguard : 2 * W * (Q : ℝ) < M) :
    Disjoint (majorArc M W c₁) (majorArc M W c₂) := by
  apply Set.disjoint_left.mpr
  intro α hα₁ hα₂
  have hq₁ : (0 : ℝ) < c₁.q := Nat.cast_pos.mpr c₁.q_pos
  have hq₂ : (0 : ℝ) < c₂.q := Nat.cast_pos.mpr c₂.q_pos
  have hsum : (c₁.q : ℝ) + c₂.q ≤ 2 * (Q : ℝ) := by
    have hc₁' : (c₁.q : ℝ) ≤ Q := Nat.cast_le.mpr hc₁
    have hc₂' : (c₂.q : ℝ) ≤ Q := Nat.cast_le.mpr hc₂
    linarith
  have hshort : W * ((c₁.q : ℝ) + c₂.q) < M := by
    calc
      W * ((c₁.q : ℝ) + c₂.q) ≤ W * (2 * (Q : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum hW.le
      _ = 2 * W * (Q : ℝ) := by ring
      _ < M := hguard
  have hrad :
      W / ((c₁.q : ℝ) * M) + W / ((c₂.q : ℝ) * M) <
        1 / ((c₁.q : ℝ) * (c₂.q : ℝ)) := by
    calc
      _ = W * ((c₁.q : ℝ) + c₂.q) / ((c₁.q : ℝ) * (c₂.q : ℝ) * M) := by
        field_simp
        ring
      _ < M / ((c₁.q : ℝ) * (c₂.q : ℝ) * M) :=
        div_lt_div_of_pos_right hshort (by positivity)
      _ = _ := by field_simp
  change |wrap (α - c₁.val)| ≤ W / ((c₁.q : ℝ) * M) at hα₁
  change |wrap (α - c₂.val)| ≤ W / ((c₂.q : ℝ) * M) at hα₂
  have ht := abs_wrap_triangle c₁.val α c₂.val
  rw [abs_wrap_sub_comm c₁.val α] at ht
  exact (ratCenter_separation hne).not_gt ((ht.trans (add_le_add hα₁ hα₂)).trans_lt hrad)

/-- Dirichlet approximation on the minor arcs, including the stronger ceiling bound. -/
theorem dirichlet_minor_rep {M W α : ℝ} {Q : ℕ}
    (hM : 0 < M) (hW : 0 < W)
    (hminor : α ∉ ⋃ c ∈ centers Q, majorArc M W c) :
    let K : ℕ := ⌈M / W⌉₊
    ∃ c : RatCenter, Q < c.q ∧ c.q ≤ K ∧
      |wrap (α - c.val)| ≤ 1 / ((c.q : ℝ) * K) ∧
      |wrap (α - c.val)| ≤ W / ((c.q : ℝ) * M) := by
  dsimp only
  let K : ℕ := ⌈M / W⌉₊
  have hMK : M / W ≤ (K : ℝ) := Nat.le_ceil _
  have hK : 0 < K := Nat.cast_pos.mp ((div_pos hM hW).trans_le hMK)
  obtain ⟨c, hc, happrox⟩ := exists_center_weighted_le K hK α
  have hq : (0 : ℝ) < c.q := Nat.cast_pos.mpr c.q_pos
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hstrong : |wrap (α - c.val)| ≤ 1 / ((c.q : ℝ) * K) := by
    rw [mul_comm, ← div_div, le_div_iff₀ hq, mul_comm]
    exact happrox
  have hrad : 1 / ((c.q : ℝ) * K) ≤ W / ((c.q : ℝ) * M) := by
    apply (div_le_div_iff₀ (mul_pos hq hKR) (mul_pos hq hM)).2
    have hMW : M ≤ (K : ℝ) * W := (div_le_iff₀ hW).1 hMK
    simpa only [one_mul, mul_one, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hMW hq.le
  refine ⟨c, ?_, mem_centers_iff.mp hc, hstrong, hstrong.trans hrad⟩
  by_contra! hqQ
  apply hminor
  exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨mem_centers_iff.mpr hqQ, hstrong.trans hrad⟩⟩

/-- The two variable terms in the short-end budget have geometric mean `D / √M`. -/
theorem balance_proxy_lower {M W D : ℝ} (hM : 0 < M) (hW : 0 < W) (_hD : 0 ≤ D) :
    2 * (D / Real.sqrt M) ≤ W / M + D ^ 2 / W := by
  set S := Real.sqrt M
  have hs : 0 < S := Real.sqrt_pos.2 hM
  have hs2 : S ^ 2 = M := Real.sq_sqrt hM.le
  have hsq : 2 * D * S * W ≤ W ^ 2 + D ^ 2 * M := by
    rw [← hs2]
    nlinarith [sq_nonneg (W - D * S)]
  apply le_of_mul_le_mul_right _ (mul_pos hM hW)
  calc
    2 * (D / S) * (M * W) = 2 * D * S * W := by
      rw [← hs2]
      field_simp
    _ ≤ W ^ 2 + D ^ 2 * M := hsq
    _ = (W / M + D ^ 2 / W) * (M * W) := by
      field_simp

private theorem mul_sq_ceiling_bound {M D q : ℝ} (hM : 0 < M) (hD : 0 < D)
    (hsize : 16 * D ≤ Real.sqrt M)
    (hq : q ≤ M / (Real.sqrt M * D / 8) + 1) :
    q * D ^ 2 ≤ (8 + 1 / 16) * Real.sqrt M * D := by
  set S := Real.sqrt M
  have hS : 0 < S := Real.sqrt_pos.2 hM
  have hs2 : S ^ 2 = M := Real.sq_sqrt hM.le
  have hm : M / (S * D / 8) = 8 * S / D := by
    rw [← hs2]
    field_simp
  rw [hm] at hq
  calc
    q * D ^ 2 ≤ (8 * S / D + 1) * D ^ 2 :=
      mul_le_mul_of_nonneg_right hq (sq_nonneg _)
    _ = 8 * S * D + D ^ 2 := by field_simp
    _ ≤ (8 + 1 / 16) * S * D := by
      nlinarith [mul_le_mul_of_nonneg_right hsize hD.le]

/-- Explicit short-end parameter bounds for the common major/minor-arc estimates. -/
theorem balance_short_budget {M D : ℝ} {Q : ℕ} (hM : 0 < M) (hD : 1 ≤ D)
    (hfloor : 2 ≤ ⌊Real.sqrt M / (8 * D)⌋₊)
    (hQ : Q ≤ ⌊Real.sqrt M / (8 * D)⌋₊) :
    let W := Real.sqrt M * D / 8
    0 < W ∧ W < M / 4 ∧ 2 * W * (Q : ℝ) < M ∧
    Q ≤ ⌈M / W⌉₊ ∧
    (((M / W + 1) * D ^ 2 + W) / M ≤ 9 * D / Real.sqrt M) ∧
    (∀ (q : ℕ) (β : ℝ), q ≤ ⌈M / W⌉₊ → (q : ℝ) * M * |β| ≤ W →
      (q : ℝ) * (1 + M * |β|) ≤ q + W ∧
      (q : ℝ) * D ^ 2 ≤ 9 * Real.sqrt M * D) ∧
    (∀ η : ℝ, (Q : ℝ) ≤ η * Real.sqrt M / (8 * D) →
      (Q : ℝ) / W ≤ η / D ^ 2) := by
  dsimp only
  let S := Real.sqrt M
  let W := S * D / 8
  have hS : 0 < S := Real.sqrt_pos.2 hM
  have hs2 : S ^ 2 = M := Real.sq_sqrt hM.le
  have hD' : 0 < D := by linarith
  have h8 : 0 < 8 * D := by positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hfloor' : (2 : ℝ) ≤ S / (8 * D) := by
    exact_mod_cast (Nat.le_floor_iff' (by decide : (2 : ℕ) ≠ 0)).1 hfloor
  have hsize : 16 * D ≤ S := by
    nlinarith [(le_div_iff₀ h8).1 hfloor']
  have hQr : (Q : ℝ) ≤ S / (8 * D) :=
    (Nat.cast_le.mpr hQ).trans (Nat.floor_le (by positivity))
  have hQm : (Q : ℝ) * (8 * D) ≤ S := (le_div_iff₀ h8).1 hQr
  have hW64 : W ≤ M / 128 := by
    have hp := mul_le_mul_of_nonneg_right hsize hS.le
    dsimp [W]
    nlinarith [hp, hs2]
  have hWlt : W < M / 4 := by linarith
  have hQmul : 2 * W * (Q : ℝ) ≤ M / 32 := by
    have hp := mul_le_mul_of_nonneg_right hQm hS.le
    dsimp [W]
    nlinarith [hp, hs2]
  have hQlt : 2 * W * (Q : ℝ) < M := by linarith
  have hdiv : (Q : ℝ) ≤ M / W := by
    apply (le_div_iff₀ hW).2
    nlinarith [mul_nonneg hW.le (Nat.cast_nonneg Q)]
  have hQceil : Q ≤ ⌈M / W⌉₊ := Nat.cast_le.mp (hdiv.trans (Nat.le_ceil _))
  refine ⟨hW, hWlt, hQlt, hQceil, ?_, ?_, ?_⟩
  · have hbound := mul_sq_ceiling_bound hM hD' hsize
      (le_rfl : M / W + 1 ≤ M / W + 1)
    apply (div_le_iff₀ hM).2
    have hDS : 9 * D / S * M = 9 * S * D := by
      rw [← hs2]
      field_simp
    change (M / W + 1) * D ^ 2 + W ≤ 9 * D / S * M
    rw [hDS]
    have hWeq : W = S * D / 8 := rfl
    nlinarith [hWeq, mul_nonneg hS.le hD'.le]
  · intro q β hq hβ
    have hceil : (⌈M / W⌉₊ : ℝ) ≤ M / W + 1 := by
      have h1 : ⌈M / W⌉₊ ≤ ⌊M / W⌋₊ + 1 := Nat.ceil_le_floor_add_one _
      exact (by exact_mod_cast h1 : (⌈M / W⌉₊ : ℝ) ≤ (⌊M / W⌋₊ : ℝ) + 1).trans
        (by linarith [Nat.floor_le (div_nonneg hM.le hW.le)])
    have hq' : (q : ℝ) ≤ M / W + 1 := (Nat.cast_le.mpr hq).trans hceil
    have hbound : (q : ℝ) * D ^ 2 ≤ (8 + 1 / 16) * S * D :=
      mul_sq_ceiling_bound hM hD' hsize hq'
    exact ⟨by nlinarith, by nlinarith [mul_nonneg hS.le hD'.le]⟩
  · intro η hη
    have hD2 : 0 < D ^ 2 := by positivity
    apply (div_le_div_iff₀ hW hD2).2
    have ht := (le_div_iff₀ h8).1 hη
    have hm := mul_le_mul_of_nonneg_right ht hD'.le
    dsimp [W]
    nlinarith [hm]

/-! ## Global mean-square budget -/

open MeasureTheory

/-- The three normalized energy rows in Paper 7, equation (2). -/
def globalBudget (X M Q D : ℝ) : ℝ :=
  (Real.log X) ^ 2 * Real.log (2 * Q) / M +
    (Real.log X) * (Real.log (2 * M)) ^ 2 * D / Real.sqrt M +
    (Real.log X) * (Real.log (Real.log (3 * Q))) ^ 2 / Q ^ 2

private theorem norm_three_sq_le (a b c : ℂ) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h := (norm_add_le (a + b) c).trans
    (add_le_add (norm_add_le a b) (le_refl ‖c‖))
  calc
    ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    _ ≤ _ := by
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖)]

/-- Equation (2) from the major long-error energy, all-arc short-error energy,
and minor pole energy. The residual decomposition is part of the proof. -/
theorem global_budget_bound (major : Set ℝ) [DecidablePred (· ∈ major)]
    (short long shortMain longMain : ℝ → ℂ) {X M Q D C : ℝ}
    (hX : 0 < X) (hM : 0 < M) :
    let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let majorLong := major.indicator (fun α => shortMain α * (long α - longMain α))
    let shortError := fun α => (short α - shortMain α) * long α
    let minorPole := majorᶜ.indicator (fun α => shortMain α * long α)
    let residual := fun α => short α * long α -
      major.indicator (fun t => shortMain t * longMain t) α
    Integrable (fun α => ‖majorLong α‖ ^ 2) μ →
    Integrable (fun α => ‖shortError α‖ ^ 2) μ →
    Integrable (fun α => ‖minorPole α‖ ^ 2) μ →
    Integrable (fun α => ‖residual α‖ ^ 2) μ →
    (∫ α, ‖majorLong α‖ ^ 2 ∂μ) ≤
      C * (X * M ^ 2) * ((Real.log X) ^ 2 * Real.log (2 * Q) / M) →
    (∫ α, ‖shortError α‖ ^ 2 ∂μ) ≤
      C * (X * M ^ 2) * ((Real.log X) * (Real.log (2 * M)) ^ 2 * D / Real.sqrt M) →
    (∫ α, ‖minorPole α‖ ^ 2 ∂μ) ≤
      C * (X * M ^ 2) * ((Real.log X) * (Real.log (Real.log (3 * Q))) ^ 2 / Q ^ 2) →
    (∫ α, ‖residual α‖ ^ 2 ∂μ) / (X * M ^ 2) ≤ 3 * C * globalBudget X M Q D := by
  intro μ majorLong shortError minorPole residual hi₁ hi₂ hi₃ hiR h₁ h₂ h₃
  have hid (α : ℝ) : residual α = majorLong α + shortError α + minorPole α := by
    by_cases h : α ∈ major <;>
      simp [residual, majorLong, shortError, minorPole, h, Set.indicator_apply] <;> ring
  have hint : (∫ α, ‖residual α‖ ^ 2 ∂μ) ≤
      ∫ α, 3 * (‖majorLong α‖ ^ 2 + ‖shortError α‖ ^ 2 + ‖minorPole α‖ ^ 2) ∂μ := by
    apply integral_mono_ae hiR (((hi₁.add hi₂).add hi₃).const_mul 3)
    filter_upwards [] with α
    rw [hid]
    exact norm_three_sq_le _ _ _
  have hi₁₂ : (∫ α, ‖majorLong α‖ ^ 2 + ‖shortError α‖ ^ 2 ∂μ) =
      (∫ α, ‖majorLong α‖ ^ 2 ∂μ) + (∫ α, ‖shortError α‖ ^ 2 ∂μ) :=
    integral_add hi₁ hi₂
  have hi₁₂₃ :
      (∫ α, ‖majorLong α‖ ^ 2 + ‖shortError α‖ ^ 2 + ‖minorPole α‖ ^ 2 ∂μ) =
      (∫ α, ‖majorLong α‖ ^ 2 + ‖shortError α‖ ^ 2 ∂μ) + (∫ α, ‖minorPole α‖ ^ 2 ∂μ) :=
    integral_add (hi₁.add hi₂) hi₃
  rw [integral_const_mul, hi₁₂₃, hi₁₂] at hint
  apply (div_le_iff₀ (mul_pos hX (sq_pos_of_pos hM))).2
  calc
    _ ≤ 3 * ((∫ α, ‖majorLong α‖ ^ 2 ∂μ) +
        (∫ α, ‖shortError α‖ ^ 2 ∂μ) + (∫ α, ‖minorPole α‖ ^ 2 ∂μ)) := hint
    _ ≤ _ := by
      dsimp [globalBudget]
      linarith [h₁, h₂, h₃]

private theorem balanced_global_budget_le {X M D : ℝ} (hX : 1 ≤ X) (hM : 0 < M)
    (hL : (Real.log X) ^ 2 ≤ M) (hD : 1 ≤ D)
    (hfloor : 2 ≤ ⌊Real.sqrt M / (8 * D)⌋₊) :
    let Q : ℕ := ⌊Real.sqrt M / (8 * D)⌋₊
    globalBudget X M (Q : ℝ) D ≤
      18 * ((Real.log X) * (Real.log (2 * M)) ^ 2 * D / Real.sqrt M) := by
  dsimp only
  let S := Real.sqrt M
  let Q : ℕ := ⌊S / (8 * D)⌋₊
  let q : ℝ := Q
  let L := Real.log X
  let B := Real.log (2 * M)
  change globalBudget X M q D ≤ 18 * (L * B ^ 2 * D / S)
  have hS : 0 < S := Real.sqrt_pos.2 hM
  have hs2 : S ^ 2 = M := Real.sq_sqrt hM.le
  have hDn : 0 < D := by linarith
  have hLnon : 0 ≤ L := Real.log_nonneg hX
  have hLS : L ≤ S := (sq_le_sq₀ hLnon hS.le).1 (hL.trans_eq hs2.symm)
  have h8 : 0 < 8 * D := by positivity
  have hfloorR : (2 : ℝ) ≤ S / (8 * D) := by
    exact_mod_cast (Nat.le_floor_iff' (by decide : (2 : ℕ) ≠ 0)).1 hfloor
  have hsize : 16 * D ≤ S := by nlinarith [(le_div_iff₀ h8).1 hfloorR]
  have hS16 : 16 ≤ S := by linarith
  have hQ2 : 2 ≤ q := by
    change (2 : ℝ) ≤ (Q : ℝ)
    exact_mod_cast hfloor
  have hQpos : 0 < q := by linarith
  have hQt : q ≤ S / (8 * D) := Nat.floor_le (by positivity)
  have hQleS : q ≤ S := by
    apply hQt.trans
    apply (div_le_iff₀ h8).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) hS.le]
  have hSM : S ≤ M := by
    nlinarith [mul_nonneg hS.le (show 0 ≤ S - 1 by linarith)]
  have hQleM := hQleS.trans hSM
  have hB : 1 ≤ B := by
    dsimp [B]
    rw [← Real.log_exp (1 : ℝ)]
    apply Real.log_le_log (Real.exp_pos _)
    linarith [Real.exp_one_lt_d9]
  have hLQ : Real.log (2 * q) ≤ B :=
    Real.log_le_log (by positivity) (by linarith)
  have hlogQ : 1 ≤ Real.log (3 * q) := by
    rw [← Real.log_exp (1 : ℝ)]
    apply Real.log_le_log (Real.exp_pos _)
    linarith [Real.exp_one_lt_d9]
  have h3Q : 3 * q ≤ 2 * M := by
    nlinarith [mul_nonneg hS.le (show 0 ≤ 2 * S - 3 by linarith)]
  have hloglogQ : Real.log (Real.log (3 * q)) ≤ B :=
    Real.log_le_log (by linarith) ((Real.log_le_self (by positivity)).trans h3Q)
  have hllpow : Real.log (Real.log (3 * q)) ^ 2 ≤ B ^ 2 :=
    (sq_le_sq₀ (Real.log_nonneg hlogQ) (by linarith)).2 hloglogQ
  have hQlt : S / (8 * D) < q + 1 := Nat.lt_floor_add_one _
  have hQlower : S ≤ 16 * D * q := by
    have ht : S / (8 * D) ≤ 2 * q := by linarith
    nlinarith [(div_le_iff₀ h8).1 ht]
  have hQinv : 1 / q ^ 2 ≤ 16 * D / S := by
    have hs1 : 1 / q ^ 2 ≤ (16 * D) ^ 2 / M := by
      apply (div_le_div_iff₀ (by positivity : 0 < q ^ 2) hM).2
      nlinarith [pow_le_pow_left₀ hS.le hQlower (2 : ℕ)]
    refine hs1.trans ?_
    apply (div_le_div_iff₀ hM hS).2
    have hp := mul_le_mul_of_nonneg_right hsize
      (by positivity : 0 ≤ 16 * D * S)
    rw [← hs2]
    nlinarith [hp]
  have hrow₁ : L ^ 2 * Real.log (2 * q) / M ≤ L * B ^ 2 * D / S := by
    apply (div_le_iff₀ hM).2
    have hidentity : L * B ^ 2 * D / S * M = L * B ^ 2 * D * S := by
      rw [← hs2]
      field_simp
    rw [hidentity]
    calc
      L ^ 2 * Real.log (2 * q) ≤ L ^ 2 * B :=
        mul_le_mul_of_nonneg_left hLQ (sq_nonneg _)
      _ ≤ L * B * S := by
        nlinarith [mul_le_mul_of_nonneg_right hLS
          (by positivity : 0 ≤ L * B)]
      _ ≤ L * B ^ 2 * S := by
        nlinarith [mul_le_mul_of_nonneg_right hB
          (by positivity : 0 ≤ L * B * S)]
      _ ≤ L * B ^ 2 * D * S := by
        nlinarith [mul_le_mul_of_nonneg_right hD
          (by positivity : 0 ≤ L * B ^ 2 * S)]
  have hrow₃ :
      L * Real.log (Real.log (3 * q)) ^ 2 / q ^ 2 ≤
        16 * (L * B ^ 2 * D / S) := by
    calc
      L * Real.log (Real.log (3 * q)) ^ 2 / q ^ 2 ≤ L * B ^ 2 / q ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hllpow hLnon) (by positivity)
      _ = L * B ^ 2 * (1 / q ^ 2) := by ring
      _ ≤ L * B ^ 2 * (16 * D / S) :=
        mul_le_mul_of_nonneg_left hQinv (by positivity)
      _ = 16 * (L * B ^ 2 * D / S) := by ring
  change L ^ 2 * Real.log (2 * q) / M + L * B ^ 2 * D / S +
      L * Real.log (Real.log (3 * q)) ^ 2 / q ^ 2 ≤ 18 * (L * B ^ 2 * D / S)
  linarith

/-- The leading global mean-square rate, before the transition factor. -/
def leadingGoldbachRate (X M : ℝ) : ℝ :=
  Real.log X * (Real.log (2 * M)) ^ 2 / Real.sqrt M

private theorem leading_rate_antitone {X u v : ℝ} (hX : 0 ≤ Real.log X)
    (hu : Real.exp 4 ≤ 2 * u) (huv : u ≤ v) :
    leadingGoldbachRate X v ≤ leadingGoldbachRate X u := by
  have hu₀ : 0 < u := by linarith [Real.exp_pos (4 : ℝ)]
  have hv₀ : 0 < v := hu₀.trans_le huv
  have hmono := Real.log_div_self_rpow_antitoneOn (show (0 : ℝ) < 1 / 4 by norm_num)
  have hq : Real.log (2 * v) / (2 * v) ^ (1 / 4 : ℝ) ≤
      Real.log (2 * u) / (2 * u) ^ (1 / 4 : ℝ) := by
    apply hmono
    · change Real.exp ((1 / 4 : ℝ)⁻¹) ≤ 2 * u
      norm_num
      exact hu
    · change Real.exp ((1 / 4 : ℝ)⁻¹) ≤ 2 * v
      norm_num
      linarith
    · linarith
  have hlogv : 0 ≤ Real.log (2 * v) := Real.log_nonneg (by
    nlinarith [Real.add_one_le_exp (4 : ℝ)])
  have hs := pow_le_pow_left₀ (div_nonneg hlogv (by positivity)) hq 2
  have hrewrite (t : ℝ) (ht : 0 < t) :
      (Real.log (2 * t) / (2 * t) ^ (1 / 4 : ℝ)) ^ 2 =
        (Real.log (2 * t)) ^ 2 / (Real.sqrt 2 * Real.sqrt t) := by
    have hden : ((2 * t) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt (2 * t) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
      norm_num
    rw [div_pow, hden, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hrewrite v hv₀, hrewrite u hu₀] at hs
  have hc (t : ℝ) (ht : 0 < t) :
      Real.sqrt 2 * ((Real.log (2 * t)) ^ 2 / (Real.sqrt 2 * Real.sqrt t)) =
        (Real.log (2 * t)) ^ 2 / Real.sqrt t := by
    field_simp [show Real.sqrt (2 : ℝ) ≠ 0 by positivity, Real.sqrt_ne_zero'.mpr ht]
  have hh := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg 2)
  rw [hc v hv₀, hc u hu₀] at hh
  unfold leadingGoldbachRate
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hh hX

private theorem leading_budget_vanishes (M₀ : ℝ → ℝ)
    (hwide : Tendsto (fun X => M₀ X / ((Real.log X) ^ 2 *
      (Real.log (Real.log X)) ^ 4)) atTop atTop) :
    ∃ D g : ℝ → ℝ, Tendsto D atTop atTop ∧ Tendsto g atTop (𝓝 0) ∧
      ∀ᶠ X in atTop, 1 ≤ D X ∧ D X ≤ Real.sqrt (Real.log (Real.log X)) ∧
        ∀ M : ℝ, M₀ X ≤ M → D X * leadingGoldbachRate X M ≤ g X := by
  let L : ℝ → ℝ := Real.log
  let l : ℝ → ℝ := fun X => Real.log (L X)
  let d : ℝ → ℝ := fun X => L X * (l X) ^ 2
  let B : ℝ → ℝ := fun X => min (M₀ X) ((L X) ^ 3)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  have hl : Tendsto l atTop atTop := Real.tendsto_log_atTop.comp hL
  have hlarge : ∀ᶠ X in atTop, 2 ≤ L X ∧ 1 ≤ l X :=
    (hL.eventually_ge_atTop 2).and (hl.eventually_ge_atTop 1)
  have hwide' : Tendsto (fun X => M₀ X / (d X) ^ 2) atTop atTop := by
    refine hwide.congr' (Eventually.of_forall fun X => ?_)
    have heq : (Real.log X) ^ 2 * (Real.log (Real.log X)) ^ 4 = (d X) ^ 2 := by
      dsimp [d, l, L]
      ring
    rw [heq]
  have hsmall : Tendsto (fun X => (l X) ^ 4 / L X) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, Real.rpow_natCast, Function.comp_def, l] using
      ((isLittleO_log_rpow_rpow_atTop ((4 : ℕ) : ℝ) (s := (1 : ℝ)) zero_lt_one).tendsto_div_nhds_zero.comp hL)
  have hsmallPos : Tendsto (fun X => (l X) ^ 4 / L X) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsmall, by
      filter_upwards [hlarge] with X hX
      have hlPos : 0 < l X := zero_lt_one.trans_le hX.2
      have hLPos : 0 < L X := by linarith only [hX.1]
      show 0 < (l X) ^ 4 / L X
      exact div_pos (pow_pos hlPos 4) hLPos⟩
  have hcube : Tendsto (fun X => (L X) ^ 3 / (d X) ^ 2) atTop atTop := by
    refine (tendsto_inv_nhdsGT_zero.comp hsmallPos).congr' ?_
    filter_upwards [hlarge] with X hX
    have hL₀ : L X ≠ 0 := by linarith [hX.1]
    have hl₀ : l X ≠ 0 := by linarith [hX.2]
    change ((l X) ^ 4 / L X)⁻¹ = (L X) ^ 3 / (L X * (l X) ^ 2) ^ 2
    field_simp [hL₀, hl₀]
  have hBr : Tendsto (fun X => B X / (d X) ^ 2) atTop atTop := by
    refine tendsto_atTop.2 fun c => ?_
    filter_upwards [hlarge, hwide'.eventually_ge_atTop c, hcube.eventually_ge_atTop c] with X hX hM hB
    have hdpos : 0 < d X := mul_pos (by linarith [hX.1]) (sq_pos_of_pos (by linarith [hX.2]))
    have hden : 0 < (d X) ^ 2 := sq_pos_of_pos hdpos
    apply (le_div_iff₀ hden).mpr
    exact le_min ((le_div_iff₀ hden).mp hM) ((le_div_iff₀ hden).mp hB)
  have hB : Tendsto B atTop atTop := by
    refine tendsto_atTop.2 fun c => ?_
    filter_upwards [hlarge, hBr.eventually_ge_atTop (max c 1)] with X hX hc
    have hld : 1 ≤ d X := by
      dsimp only [d]
      nlinarith [mul_nonneg (show 0 ≤ L X - 1 by linarith [hX.1])
        (show 0 ≤ (l X) ^ 2 - 1 by nlinarith [hX.2, sq_nonneg (l X - 1)])]
    have hden : 1 ≤ (d X) ^ 2 := by nlinarith [sq_nonneg (d X - 1)]
    have hh := (le_div_iff₀ (show 0 < (d X) ^ 2 by linarith)).mp hc
    exact (le_max_left c 1).trans
      ((le_mul_of_one_le_right (by exact (zero_le_one.trans (le_max_right c 1))) hden).trans hh)
  have hBe : ∀ᶠ X in atTop, max 1 (Real.exp 4 / 2) ≤ B X :=
    hB.eventually_ge_atTop _
  have hs : Tendsto (fun X => d X / Real.sqrt (B X)) atTop (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hBr)
    refine hinv.congr' ?_
    filter_upwards [hlarge, hBe] with X hX hBX
    have hB₀ : 0 ≤ B X := zero_le_one.trans ((le_max_left _ _).trans hBX)
    have hd₀ : 0 ≤ d X := mul_nonneg (by linarith [hX.1]) (sq_nonneg _)
    change (Real.sqrt (B X / (d X) ^ 2))⁻¹ = d X / Real.sqrt (B X)
    rw [Real.sqrt_div hB₀, Real.sqrt_sq_eq_abs, abs_of_nonneg hd₀, inv_div]
  let G : ℝ → ℝ := fun X => leadingGoldbachRate X (B X)
  have hGpos : ∀ᶠ X in atTop, 0 < G X := by
    filter_upwards [hlarge, hBe] with X hX hBX
    have hB₁ : 1 ≤ B X := (le_max_left _ _).trans hBX
    unfold G leadingGoldbachRate
    exact div_pos (mul_pos (by change 0 < L X; linarith [hX.1])
      (sq_pos_of_pos (Real.log_pos (by linarith)))) (Real.sqrt_pos.2 (by linarith))
  have hG : Tendsto G atTop (𝓝 0) := by
    have h16 : Tendsto (fun X => 16 * (d X / Real.sqrt (B X))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hs.const_mul (16 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h16
      (hGpos.mono fun _ h => h.le) ?_
    filter_upwards [hlarge, hBe] with X hX hBX
    have hB₁ : 1 ≤ B X := (le_max_left _ _).trans hBX
    have hBle : B X ≤ (L X) ^ 3 := min_le_right _ _
    have h4 : 2 * B X ≤ (L X) ^ (4 : ℕ) := by
      calc
        _ ≤ 2 * (L X) ^ 3 := by linarith
        _ ≤ (L X) ^ 4 := by
          calc
            _ ≤ L X * (L X) ^ 3 :=
              mul_le_mul_of_nonneg_right hX.1 (pow_nonneg (by linarith [hX.1]) _)
            _ = _ := by ring
    have hlog := Real.log_le_log (show 0 < 2 * B X by linarith) h4
    rw [Real.log_pow] at hlog
    have hlog' : Real.log (2 * B X) ≤ 4 * l X := hlog
    have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ 2 * B X)) hlog' 2
    calc
      G X = L X * (Real.log (2 * B X)) ^ 2 / Real.sqrt (B X) := rfl
      _ ≤ L X * (4 * l X) ^ 2 / Real.sqrt (B X) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by linarith [hX.1]))
          (Real.sqrt_nonneg _)
      _ = _ := by dsimp [d]; ring
  have hGplus : Tendsto G atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hG, hGpos⟩
  let A : ℝ → ℝ := fun X => min (G X)⁻¹ (l X)
  have hinv := tendsto_inv_nhdsGT_zero.comp hGplus
  have hA : Tendsto A atTop atTop := by
    refine tendsto_atTop.2 fun c => ?_
    filter_upwards [hinv.eventually_ge_atTop c, hl.eventually_ge_atTop c] with X hX hLX
    exact le_min hX hLX
  let D : ℝ → ℝ := fun X => Real.sqrt (A X)
  have hD : Tendsto D atTop atTop := Real.tendsto_sqrt_atTop.comp hA
  have hg : Tendsto (fun X => Real.sqrt (G X)) atTop (𝓝 0) := by
    have hc := Real.continuous_sqrt.continuousAt.tendsto.comp hG
    change Tendsto (fun X => Real.sqrt (G X)) atTop (𝓝 (Real.sqrt 0)) at hc
    simpa only [Real.sqrt_zero] using hc
  refine ⟨D, fun X => Real.sqrt (G X), hD, hg, ?_⟩
  filter_upwards [hlarge, hBe, hGpos, hD.eventually_ge_atTop 1] with X hX hBX hGX hDX
  refine ⟨hDX, Real.sqrt_le_sqrt (min_le_right _ _), ?_⟩
  intro M hM
  have hBX' : Real.exp 4 ≤ 2 * B X := by linarith [(le_max_right (1 : ℝ) _).trans hBX]
  have hBM : B X ≤ M := (min_le_left _ _).trans hM
  have hmain : leadingGoldbachRate X M ≤ G X := leading_rate_antitone (by
    change 0 ≤ L X
    linarith [hX.1]) hBX' hBM
  have hDinv : D X ≤ (Real.sqrt (G X))⁻¹ := by
    dsimp [D]
    rw [← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt (min_le_left _ _)
  calc
    D X * leadingGoldbachRate X M ≤ D X * G X := mul_le_mul_of_nonneg_left hmain (Real.sqrt_nonneg _)
    _ ≤ (Real.sqrt (G X))⁻¹ * G X := mul_le_mul_of_nonneg_right hDinv hGX.le
    _ = (Real.sqrt (G X))⁻¹ * (Real.sqrt (G X)) ^ 2 := by rw [Real.sq_sqrt hGX.le]
    _ = _ := by
      rw [pow_two, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hGX), one_mul]

/-- The entire balanced global budget tends uniformly to zero on the admissible
cutoffs. The same transition-width function works at every cutoff. -/
theorem global_budget_vanishes (M₀ : ℝ → ℝ)
    (hwide : Tendsto (fun X => M₀ X / ((Real.log X) ^ 2 *
      (Real.log (Real.log X)) ^ 4)) atTop atTop) :
    ∃ D g : ℝ → ℝ, Tendsto D atTop atTop ∧ Tendsto g atTop (𝓝 0) ∧
      ∀ᶠ X in atTop, 1 ≤ D X ∧ D X ≤ Real.sqrt (Real.log (Real.log X)) ∧
        ∀ M : ℝ, M₀ X ≤ M → M ≤ X →
          let Q : ℕ := ⌊Real.sqrt M / (8 * D X)⌋₊
          2 ≤ Q ∧ globalBudget X M (Q : ℝ) (D X) ≤ g X := by
  obtain ⟨D, g, hDt, hgt, hglobal⟩ := leading_budget_vanishes M₀ hwide
  have hgt' : Tendsto (fun X => 18 * g X) atTop (𝓝 0) := by
    simpa only [mul_zero] using hgt.const_mul (18 : ℝ)
  refine ⟨D, fun X => 18 * g X, hDt, hgt', ?_⟩
  filter_upwards [hglobal, hwide.eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (256 : ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (1 : ℝ)]
    with X hGlobal hRatio hX hL hl
  obtain ⟨hD, hDcap, hRate⟩ := hGlobal
  refine ⟨hD, hDcap, ?_⟩
  intro M hM₀ _hMX
  have hLp : 0 < Real.log X := by linarith
  have hℓp : 0 < Real.log (Real.log X) := zero_lt_one.trans_le hl
  have hden : 0 < (Real.log X) ^ 2 * (Real.log (Real.log X)) ^ 4 :=
    mul_pos (pow_pos hLp 2) (pow_pos hℓp 4)
  have hbase : (Real.log X) ^ 2 * (Real.log (Real.log X)) ^ 4 ≤ M₀ X := by
    simpa only [one_mul] using (le_div_iff₀ hden).mp hRatio
  have hMlower : (Real.log X) ^ 2 ≤ M :=
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hl)).trans (hbase.trans hM₀)
  have hMp : 0 < M := lt_of_lt_of_le (sq_pos_of_pos hLp) hMlower
  have hLsqrt : Real.log X ≤ Real.sqrt M := by
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg hLp.le] using Real.sqrt_le_sqrt hMlower
  have hsmallLog : Real.log (Real.log X) ≤ Real.log X := by
    linarith [Real.log_le_sub_one_of_pos hLp]
  have h16sqrt : (16 : ℝ) ≤ Real.sqrt (Real.log X) := by
    have hsq : Real.sqrt ((16 : ℝ) ^ 2) ≤ Real.sqrt (Real.log X) :=
      Real.sqrt_le_sqrt (by norm_num; exact hL)
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)] using hsq
  have h16D : 16 * D X ≤ Real.sqrt M := calc
    _ ≤ 16 * Real.sqrt (Real.log (Real.log X)) := mul_le_mul_of_nonneg_left hDcap (by norm_num)
    _ ≤ 16 * Real.sqrt (Real.log X) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmallLog) (by norm_num)
    _ ≤ Real.sqrt (Real.log X) * Real.sqrt (Real.log X) :=
      mul_le_mul_of_nonneg_right h16sqrt (Real.sqrt_nonneg _)
    _ = Real.log X := Real.mul_self_sqrt hLp.le
    _ ≤ _ := hLsqrt
  have hfloor : 2 ≤ ⌊Real.sqrt M / (8 * D X)⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ (by linarith : 0 < 8 * D X)).mpr
    norm_num
    linarith
  dsimp
  refine ⟨hfloor, ?_⟩
  calc
    globalBudget X M (⌊Real.sqrt M / (8 * D X)⌋₊ : ℝ) (D X) ≤
        18 * (Real.log X * (Real.log (2 * M)) ^ 2 * D X / Real.sqrt M) :=
      balanced_global_budget_le hX hMp hMlower hD hfloor
    _ = 18 * (D X * leadingGoldbachRate X M) := by unfold leadingGoldbachRate; ring
    _ ≤ 18 * g X := mul_le_mul_of_nonneg_left (hRate M hM₀) (by norm_num)

/-! ## Sharp cutoffs and geometric grids -/

/-- Logarithmic weight of a true prime. -/
def weightedPrime (n : ℕ) : ℝ := FareyGoldbach.primeWeight n

private theorem weightedPrime_nonneg (n : ℕ) : 0 ≤ weightedPrime n := by
  unfold weightedPrime FareyGoldbach.primeWeight
  split
  · rename_i hp
    apply Real.log_nonneg
    exact_mod_cast hp.one_lt.le
  · exact le_rfl

private def positiveIndices (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun p => 1 ≤ p

private def pairWeight (N p : ℕ) : ℝ :=
  weightedPrime p * weightedPrime (N - p)

private theorem pairWeight_nonneg (N p : ℕ) : 0 ≤ pairWeight N p :=
  mul_nonneg (weightedPrime_nonneg p) (weightedPrime_nonneg (N - p))

/-- The first prime is labelled, and the cutoff is a real number. -/
def rCut (M : ℝ) (N : ℕ) : ℝ := by
  classical
  exact ∑ p ∈ (positiveIndices N).filter (fun p : ℕ => (p : ℝ) ≤ M), pairWeight N p

/-- Even natural targets in the closed real interval `[X, X + H]`. -/
def evenTargets (X H : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊X + H⌋₊ + 1)).filter
    fun n => X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + H ∧ Even n

/-- Binary coefficient with an arbitrary weight on the first index. -/
def weightedPairSum (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ positiveIndices N, w p * pairWeight N p

private def sharpWeight (M : ℝ) (p : ℕ) : ℝ := by
  classical
  exact if (p : ℝ) ≤ M then 1 else 0

private theorem rCut_eq_weightedPairSum (M : ℝ) (N : ℕ) :
    rCut M N = weightedPairSum (sharpWeight M) N := by
  classical
  unfold rCut weightedPairSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : (p : ℝ) ≤ M <;> simp [sharpWeight, hp]

private theorem rCut_mono (N : ℕ) : Monotone fun M : ℝ => rCut M N := by
  classical
  intro a b hab
  unfold rCut
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
      (Finset.mem_filter.mp hp).2.trans hab⟩
  · intro p _ _
    exact pairWeight_nonneg N p

theorem bracket_rCut {M : ℝ} {N : ℕ} {lower upper : ℕ → ℝ}
    (hl : ∀ p : ℕ, lower p ≤ if (p : ℝ) ≤ M then 1 else 0)
    (hu : ∀ p : ℕ, (if (p : ℝ) ≤ M then (1 : ℝ) else 0) ≤ upper p) :
    weightedPairSum lower N ≤ rCut M N ∧ rCut M N ≤ weightedPairSum upper N := by
  rw [rCut_eq_weightedPairSum]
  unfold weightedPairSum
  constructor
  · exact Finset.sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_right (hl p) (pairWeight_nonneg N p)
  · exact Finset.sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_right (hu p) (pairWeight_nonneg N p)

theorem interp_rCut {N : ℕ} {u M v τ η s : ℝ} (hu : 0 < u)
    (hum : u ≤ M) (hmv : M ≤ v) (hv : v ≤ (1 + τ) * u)
    (hτ : 0 ≤ τ) (hη : 0 ≤ η) (hs : 0 ≤ s)
    (h₁ : |rCut u N - u * s| ≤ η * u)
    (h₂ : |rCut v N - v * s| ≤ η * v) :
    |rCut M N - M * s| ≤ ((1 + τ) * η + τ * s) * M := by
  have hMu : M - u ≤ τ * M := by
    have ht := mul_le_mul_of_nonneg_left hum hτ
    linarith
  have hvM : v - M ≤ τ * M := by
    have ht := mul_le_mul_of_nonneg_left hum (by linarith : 0 ≤ 1 + τ)
    linarith
  have h₁' := (abs_le.mp h₁).1
  have h₂' := (abs_le.mp h₂).2
  have hm₁ := rCut_mono N hum
  have hm₂ := rCut_mono N hmv
  have hsMu := mul_le_mul_of_nonneg_right hMu hs
  have hsvM := mul_le_mul_of_nonneg_right hvM hs
  have hηu := mul_le_mul_of_nonneg_left hum hη
  have hηv := mul_le_mul_of_nonneg_left
    (hv.trans (mul_le_mul_of_nonneg_left hum (by linarith : 0 ≤ 1 + τ))) hη
  have hpos : 0 ≤ (τ * η) * M :=
    mul_nonneg (mul_nonneg hτ hη) (hu.le.trans hum)
  apply abs_le.mpr
  constructor <;> nlinarith only [h₁', h₂', hm₁, hm₂, hsMu, hsvM, hηu, hηv, hpos]

/-- The first grid point is `M₀` and the grid is clipped at `X`. -/
def gridPoint (X M₀ τ : ℝ) (j : ℕ) : ℝ :=
  min X (M₀ * (1 + τ) ^ j)

private theorem gridPoint_pos {X M₀ τ : ℝ} (hM : 0 < M₀) (hX : M₀ ≤ X)
    (hτ : 0 ≤ τ) (j : ℕ) : 0 < gridPoint X M₀ τ j := by
  exact lt_min (hM.trans_le hX) (mul_pos hM (pow_pos (by linarith) _))

private theorem gridPoint_step (X M₀ τ : ℝ) (hX : 0 ≤ X) (hτ : 0 ≤ τ) (j : ℕ) :
    gridPoint X M₀ τ (j + 1) ≤ (1 + τ) * gridPoint X M₀ τ j := by
  unfold gridPoint
  have h : 0 ≤ 1 + τ := by linarith
  rw [mul_min_of_nonneg _ _ h]
  apply le_min
  · exact (min_le_left _ _).trans (by nlinarith only [mul_nonneg hX hτ])
  · rw [pow_succ]
    exact (min_le_right _ _).trans (by ring_nf; exact le_rfl)

/-- A single finite exceptional set works for every cutoff in the covered grid interval. -/
theorem uniform_exception_grid {X M₀ τ η A : ℝ} {J : ℕ}
    (h₀ : 0 < M₀) (hX : M₀ ≤ X) (hτ : 0 ≤ τ) (hη : 0 ≤ η)
    (hlast : X ≤ M₀ * (1 + τ) ^ J)
    (targets marker : Finset ℕ) (B : ℕ → Finset ℕ) (s : ℕ → ℝ)
    (hs : ∀ n ∈ targets, n ∉ marker → 0 ≤ s n ∧ s n ≤ A)
    (hB : ∀ j ≤ J, ∀ n ∈ targets, n ∉ B j →
      |rCut (gridPoint X M₀ τ j) n - gridPoint X M₀ τ j * s n| ≤
        η * gridPoint X M₀ τ j) :
    ∃ E : Finset ℕ, E ⊆ targets ∧
      E.card ≤ marker.card + ∑ j ∈ Finset.range (J + 1), (B j).card ∧
      ∀ n ∈ targets, n ∉ E → ∀ M ∈ Set.Icc M₀ X,
        |rCut M n - M * s n| ≤ ((1 + τ) * η + τ * A) * M := by
  classical
  let gridBad := (Finset.range (J + 1)).biUnion B
  let E := targets ∩ (marker ∪ gridBad)
  refine ⟨E, Finset.inter_subset_left, ?_, ?_⟩
  · apply (Finset.card_le_card Finset.inter_subset_right).trans
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_biUnion_le) _)
  · intro n hn hnE M hM
    have hmkr : n ∉ marker := fun h => hnE (Finset.mem_inter.mpr ⟨hn, Finset.mem_union_left _ h⟩)
    have hjGood (j : ℕ) (hj : j ≤ J) : n ∉ B j := by
      intro h
      exact hnE (Finset.mem_inter.mpr ⟨hn, Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), h⟩)⟩)
    have hExists : ∃ j : ℕ, M ≤ gridPoint X M₀ τ j :=
      ⟨J, by simpa only [gridPoint, min_eq_left hlast] using hM.2⟩
    let j := Nat.find hExists
    have hj : j ≤ J := Nat.find_min' hExists
      (by simpa only [gridPoint, min_eq_left hlast] using hM.2)
    have hUpper : M ≤ gridPoint X M₀ τ j := Nat.find_spec hExists
    obtain ⟨hs₀, hsA⟩ := hs n hn hmkr
    have hcompare : ((1 + τ) * η + τ * s n) * M ≤ ((1 + τ) * η + τ * A) * M :=
      mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left hsA hτ])
        (h₀.le.trans hM.1)
    cases hj0 : j with
    | zero =>
      have heq : gridPoint X M₀ τ 0 = M := by
        simpa only [gridPoint, pow_zero, mul_one, min_eq_right hX] using
          (le_antisymm (show gridPoint X M₀ τ 0 ≤ M by simpa [gridPoint, min_eq_right hX] using hM.1)
            (hj0 ▸ hUpper) : gridPoint X M₀ τ 0 = M)
      have hE := hB 0 (Nat.zero_le _) n hn (hjGood 0 (Nat.zero_le _))
      rw [heq] at hE
      have he : η * M ≤ ((1 + τ) * η + τ * A) * M := by
        have hA : 0 ≤ A := hs₀.trans hsA
        have h1 : 0 ≤ τ * η := mul_nonneg hτ hη
        have h2 : 0 ≤ τ * A := mul_nonneg hτ hA
        exact mul_le_mul_of_nonneg_right (by linarith) (h₀.le.trans hM.1)
      exact hE.trans he
    | succ k =>
      have hk : k ≤ J := by omega
      have hL : gridPoint X M₀ τ k ≤ M :=
        le_of_lt (lt_of_not_ge (Nat.find_min hExists (show k < Nat.find hExists by
          change k < j
          omega)))
      have hU : M ≤ gridPoint X M₀ τ (k + 1) := by simpa only [hj0, Nat.succ_eq_add_one] using hUpper
      have hk1 : k + 1 ≤ J := by omega
      exact (interp_rCut (gridPoint_pos h₀ hX hτ k) hL hU
        (gridPoint_step X M₀ τ (h₀.le.trans hX) hτ k) hτ hη hs₀
        (hB k hk n hn (hjGood k hk))
        (hB (k + 1) hk1 n hn (hjGood (k + 1) hk1))).trans hcompare

/-- The last mesh point at or below the upper endpoint. -/
theorem geometric_grid_cover {M₀ X τ : ℝ} (hM₀ : 0 < M₀) (hMX : M₀ ≤ X)
    (hτ : 0 < τ) :
    ∃ J : ℕ, M₀ * (1 + τ) ^ J ≤ X ∧ X < M₀ * (1 + τ) ^ (J + 1) := by
  have ht : Tendsto (fun n : ℕ => M₀ * (1 + τ) ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < 1 + τ)).const_mul_atTop hM₀
  have hex : ∃ n : ℕ, X < M₀ * (1 + τ) ^ n := (ht.eventually_gt_atTop X).exists
  let K := Nat.find hex
  have hK : X < M₀ * (1 + τ) ^ K := Nat.find_spec hex
  have hK₀ : K ≠ 0 := by
    intro h
    rw [h, pow_zero, mul_one] at hK
    exact hK.not_ge hMX
  let J := K - 1
  have hJ : J + 1 = K := by dsimp [J]; omega
  have hJK : J < K := by omega
  refine ⟨J, le_of_not_gt (Nat.find_min hex hJK), ?_⟩
  rwa [hJ]

private theorem weighted_cutoff_log_ratio_antitone :
    AntitoneOn (fun m : ℝ => Real.log (2 * m) ^ 2 * m ^ (-(1 / 4 : ℝ)))
      (Set.Ici (Real.exp 8)) := by
  have hderiv (m : ℝ) (hm : 0 < m) :
      HasDerivAt (fun t : ℝ => Real.log (2 * t) ^ 2 * t ^ (-(1 / 4 : ℝ)))
        (Real.log (2 * m) * (8 - Real.log (2 * m)) * m ^ (-(5 / 4 : ℝ)) / 4) m := by
    have hlog : HasDerivAt (fun t : ℝ => Real.log (2 * t)) (1 / m) m := by
      have h := (((hasDerivAt_id m).const_mul (2 : ℝ)).log
        (by dsimp; positivity : (2 : ℝ) * m ≠ 0))
      change HasDerivAt (fun t : ℝ => Real.log (2 * t)) (2 * 1 / (2 * m)) m at h
      convert h using 1
      field_simp
    convert ((hlog.pow 2).mul
      (Real.hasDerivAt_rpow_const (p := -(1 / 4 : ℝ)) (Or.inl hm.ne'))) using 1
    have hpow : m ^ (-(5 / 4 : ℝ)) = m ^ (-(1 / 4 : ℝ)) / m := by
      rw [show -(5 / 4 : ℝ) = -(1 / 4 : ℝ) - 1 by norm_num,
        Real.rpow_sub hm, Real.rpow_one]
    simp only [Nat.reduceSub, pow_one, Pi.pow_apply, Nat.cast_ofNat,
      show -(1 / 4 : ℝ) - 1 = -(5 / 4 : ℝ) by norm_num, hpow]
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici (Real.exp 8))
  · intro m hm
    exact (hderiv m ((Real.exp_pos _).trans_le hm)).continuousAt.continuousWithinAt
  · intro m hm
    have hm' : m ∈ Set.Ici (Real.exp 8) := interior_subset hm
    exact (hderiv m ((Real.exp_pos _).trans_le hm')).differentiableAt.differentiableWithinAt
  · intro m hm
    have hm' : m ∈ Set.Ici (Real.exp 8) := interior_subset hm
    have hmpos : 0 < m := (Real.exp_pos _).trans_le hm'
    rw [(hderiv m hmpos).deriv]
    have hlog : 8 ≤ Real.log (2 * m) := by
      rw [← Real.log_exp (8 : ℝ)]
      change Real.exp 8 ≤ m at hm'
      exact Real.log_le_log (Real.exp_pos _) (by linarith)
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
        (Real.rpow_nonneg hmpos.le _)) (by norm_num)

private theorem cutoff_log_ratio_geometric_decay {u v : ℝ} (hu : Real.exp 8 ≤ u) (huv : u ≤ v) :
    Real.log (2 * v) ^ 2 / Real.sqrt v ≤
      Real.log (2 * u) ^ 2 / Real.sqrt u * (u / v) ^ (1 / 4 : ℝ) := by
  have hu' : 0 < u := (Real.exp_pos _).trans_le hu
  have hv' : 0 < v := hu'.trans_le huv
  have hAnti := weighted_cutoff_log_ratio_antitone
    (show u ∈ Set.Ici (Real.exp 8) from hu) (show v ∈ Set.Ici (Real.exp 8) from hu.trans huv) huv
  calc
    Real.log (2 * v) ^ 2 / Real.sqrt v =
        (Real.log (2 * v) ^ 2 * v ^ (-(1 / 4 : ℝ))) * v ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hv'.le]
      rw [mul_assoc, ← Real.rpow_add hv']
      congr 2
      norm_num
    _ ≤ (Real.log (2 * u) ^ 2 * u ^ (-(1 / 4 : ℝ))) * v ^ (-(1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right hAnti (Real.rpow_nonneg hv'.le _)
    _ = Real.log (2 * u) ^ 2 / Real.sqrt u * (u / v) ^ (1 / 4 : ℝ) := by
      have hpow : u ^ (-(1 / 4 : ℝ)) =
          u ^ (-(1 / 2 : ℝ)) * u ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hu']
        norm_num
      rw [Real.sqrt_eq_rpow, Real.div_rpow hu'.le hv'.le, hpow,
        div_eq_mul_inv (Real.log (2 * u) ^ 2) (u ^ (1 / 2 : ℝ)),
        ← Real.rpow_neg hu'.le, Real.rpow_neg hv'.le]
      ring

/-- The leading cutoff budget sums geometrically, with loss at most `30 / τ`. -/
theorem geometric_grid_budget_sum {X M₀ τ : ℝ} (hX : 1 ≤ X) (hM₀ : Real.exp 8 ≤ M₀)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (J : ℕ) :
    let F := fun M : ℝ => Real.log X * (Real.log (2 * M) ^ 2 / Real.sqrt M)
    (∑ j ∈ Finset.range J, F (M₀ * (1 + τ) ^ j)) ≤ (30 / τ) * F M₀ := by
  intro F
  let a := 1 + τ
  let s := a ^ (1 / 4 : ℝ)
  let r := s⁻¹
  have ha : 1 < a := by dsimp [a]; linarith
  have ha₀ : 0 < a := one_pos.trans ha
  have hM₀' : 0 < M₀ := (Real.exp_pos _).trans_le hM₀
  have hX' : 0 ≤ Real.log X := Real.log_nonneg hX
  have hF₀ : 0 ≤ F M₀ := by dsimp [F]; positivity
  have hs : 1 < s := by
    have h := Real.rpow_lt_rpow (by norm_num : 0 ≤ (1 : ℝ)) ha
      (by norm_num : 0 < (1 / 4 : ℝ))
    simpa [s] using h
  have hs₀ : 0 < s := one_pos.trans hs
  have hs4 : s ^ 4 = a := by
    dsimp [s]
    rw [← Real.rpow_mul_natCast ha₀.le]
    norm_num
  have hs2 : s ≤ 2 := by
    by_contra! hh
    have hh4 := pow_lt_pow_left₀ hh (by norm_num : 0 ≤ (2 : ℝ)) (by decide : (4 : ℕ) ≠ 0)
    dsimp [a] at hs4
    nlinarith [hh4]
  have hr₀ : 0 < r := inv_pos.2 hs₀
  have hr₁ : r < 1 := inv_lt_one_of_one_lt₀ hs
  have hFac : (1 - r) * (s * (s ^ 3 + s ^ 2 + s + 1)) = τ := by
    calc
      _ = (s - 1) * (s ^ 3 + s ^ 2 + s + 1) := by
        dsimp [r]
        field_simp
      _ = τ := by change s ^ 4 = 1 + τ at hs4; nlinarith
  have hC : s * (s ^ 3 + s ^ 2 + s + 1) ≤ 30 := by
    have hp2 := pow_le_pow_left₀ hs₀.le hs2 2
    have hp3 := pow_le_pow_left₀ hs₀.le hs2 3
    have hp : s ^ 3 + s ^ 2 + s + 1 ≤ 8 + 4 + 2 + 1 := by nlinarith
    calc
      _ ≤ 2 * (8 + 4 + 2 + 1) :=
        mul_le_mul hs2 hp (by positivity) (by norm_num)
      _ = 30 := by norm_num
  have hinv : (1 - r)⁻¹ ≤ 30 / τ := by
    apply (le_div_iff₀ hτ).2
    rw [← hFac, inv_mul_cancel_left₀ (sub_pos.2 hr₁).ne']
    exact hC
  have hgeom' : ∑ j ∈ Finset.range J, r ^ j ≤ (1 - r)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ (sub_pos.2 hr₁)).2
    rw [geom_sum_mul_neg]
    nlinarith [pow_nonneg hr₀.le J]
  have hgeom : ∑ j ∈ Finset.range J, r ^ j ≤ 30 / τ := hgeom'.trans hinv
  have hratio (j : ℕ) : (M₀ / (M₀ * a ^ j)) ^ (1 / 4 : ℝ) = r ^ j := by
    rw [show M₀ / (M₀ * a ^ j) = (a ^ j)⁻¹ by field_simp]
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul ha₀.le, mul_comm (j : ℝ),
      Real.rpow_mul_natCast ha₀.le, inv_pow]
  calc
    _ ≤ ∑ j ∈ Finset.range J, F M₀ * r ^ j := by
      apply Finset.sum_le_sum
      intro j _
      have h₁ : (1 : ℝ) ≤ a ^ j := one_le_pow₀ ha.le
      have hm : M₀ ≤ M₀ * a ^ j := by
        have hp := mul_le_mul_of_nonneg_left h₁ hM₀'.le
        simpa using hp
      have hdecay := cutoff_log_ratio_geometric_decay hM₀ hm
      rw [hratio j] at hdecay
      have h := mul_le_mul_of_nonneg_left hdecay hX'
      change F (M₀ * a ^ j) ≤ F M₀ * r ^ j
      simpa [F, mul_assoc] using h
    _ = F M₀ * (∑ j ∈ Finset.range J, r ^ j) := by rw [Finset.mul_sum]
    _ ≤ (30 / τ) * F M₀ := by
      rw [mul_comm (30 / τ)]
      exact mul_le_mul_of_nonneg_left hgeom hF₀

/-! ## Finite second-moment and tail budgets -/

/-- Number of targets with a fixed-scale normalized error exceeding the tolerance. -/
def bad (X H M η : ℝ) (series : ℕ → ℝ) : Finset ℕ := by
  classical
  exact (evenTargets X H).filter fun n => η * M < |rCut M n - M * series n|

/-- Targets at which the sharp-cutoff prime count vanishes. -/
def badZero (X H M : ℝ) : Finset ℕ := by
  classical
  exact (evenTargets X H).filter fun n => rCut M n = 0

private theorem card_le_two_moments {S B : Finset ℕ} {r t : ℕ → ℝ}
    (hB : B ⊆ S) {M η : ℝ} (hM : 0 < M) (hη : 0 < η)
    (ht : ∀ n ∈ S, 0 ≤ t n)
    (hmark : ∀ n ∈ B, η * M / 4 < |r n| ∨ η / 4 < t n) :
    (B.card : ℝ) ≤ (∑ n ∈ S, (r n) ^ 2) / (η * M / 4) ^ 2 +
      (∑ n ∈ S, t n) / (η / 4) := by
  have h₁ : 0 < η * M / 4 := by positivity
  have h₂ : 0 < η / 4 := by positivity
  let weight := fun n => (r n) ^ 2 / (η * M / 4) ^ 2 + t n / (η / 4)
  calc
    (B.card : ℝ) = ∑ _n ∈ B, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ B, weight n := by
      apply Finset.sum_le_sum
      intro n hn
      have ht0 := ht n (hB hn)
      rcases hmark n hn with hr | htail
      · have hsq : (η * M / 4) ^ 2 ≤ (r n) ^ 2 := by
          rw [← sq_abs (r n)]
          exact (sq_le_sq₀ h₁.le (abs_nonneg _)).2 hr.le
        exact le_add_of_le_of_nonneg ((le_div_iff₀ (pow_pos h₁ 2)).2 (by simpa using hsq))
          (div_nonneg ht0 h₂.le)
      · have ht' : 1 ≤ t n / (η / 4) :=
          (le_div_iff₀ h₂).2 (by simpa using htail.le)
        exact le_add_of_nonneg_of_le (div_nonneg (sq_nonneg _) (sq_nonneg _)) ht'
    _ ≤ ∑ n ∈ S, weight n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hB
      intro n hn _
      exact add_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (div_nonneg (ht n hn) h₂.le)
    _ = _ := by simp only [weight, Finset.sum_add_distrib, Finset.sum_div]

/-- The bracket, completion and series-tail estimates enter as pointwise inputs.
The squared Fourier residual and the nonnegative series tail are counted separately. -/
theorem tolerance_of_budget {X M η U V : ℝ} {series r t : ℕ → ℝ}
    (hX : 1 < X) (hcut : (Real.log X) ^ 2 ≤ M ∧ M ≤ X)
    (hη : 0 < η) (ht : ∀ n ∈ evenTargets X X, 0 ≤ t n)
    (hpoint : ∀ n ∈ evenTargets X X,
      |rCut M n - M * series n| ≤ |r n| + M * t n + η * M / 2)
    (hr : (∑ n ∈ evenTargets X X, (r n) ^ 2) ≤ U)
    (hTail : (∑ n ∈ evenTargets X X, t n) ≤ V) :
    ((bad X X M η series).card : ℝ) ≤ 16 * U / (η * M) ^ 2 + 4 * V / η := by
  classical
  have hM : 0 < M := (sq_pos_of_pos (Real.log_pos hX)).trans_le hcut.1
  have hsub : bad X X M η series ⊆ evenTargets X X := Finset.filter_subset _ _
  have hmark : ∀ n ∈ bad X X M η series, η * M / 4 < |r n| ∨ η / 4 < t n := by
    intro n hn
    have h := hpoint n (hsub hn)
    by_contra! he
    have hm := mul_le_mul_of_nonneg_left he.2 hM.le
    unfold bad at hn
    have hbad' := (Finset.mem_filter.mp hn).2
    nlinarith only [hbad', h, he.1, hm]
  calc
    _ ≤ (∑ n ∈ evenTargets X X, (r n) ^ 2) / (η * M / 4) ^ 2 +
        (∑ n ∈ evenTargets X X, t n) / (η / 4) := card_le_two_moments hsub hM hη ht hmark
    _ ≤ U / (η * M / 4) ^ 2 + V / (η / 4) :=
      add_le_add (div_le_div_of_nonneg_right hr (sq_nonneg _))
        (div_le_div_of_nonneg_right hTail (by positivity))
    _ = _ := by field_simp; ring

/-- An internally supported bump witnesses true-prime existence. Its analytic
residuals are counted at the fixed tolerance given by its mass and series lower bound. -/
theorem fixed_existence_of_budget {X H M c s₀ U V : ℝ}
    {series r t : ℕ → ℝ} {w : ℕ → ℝ}
    (hM : 0 < M) (hc : 0 < c) (hs₀ : 0 < s₀)
    (hw : ∀ p : ℕ, 0 ≤ w p)
    (hw' : ∀ p : ℕ, w p ≤ if (p : ℝ) ≤ M then 1 else 0)
    (hs : ∀ n ∈ evenTargets X H, s₀ ≤ series n)
    (ht : ∀ n ∈ evenTargets X H, 0 ≤ t n)
    (hpoint : ∀ n ∈ evenTargets X H,
      |weightedPairSum w n - c * M * series n| ≤ |r n| + M * t n + c * s₀ * M / 4)
    (hr : (∑ n ∈ evenTargets X H, (r n) ^ 2) ≤ U)
    (hTail : (∑ n ∈ evenTargets X H, t n) ≤ V) :
    ((badZero X H M).card : ℝ) ≤
      U / ((c * s₀) * M / 4) ^ 2 + V / ((c * s₀) / 4) := by
  classical
  have hsub : badZero X H M ⊆ evenTargets X H := Finset.filter_subset _ _
  have hη : 0 < c * s₀ := mul_pos hc hs₀
  have hmark : ∀ n ∈ badZero X H M, (c * s₀) * M / 4 < |r n| ∨ (c * s₀) / 4 < t n := by
    intro n hn
    have hnS := hsub hn
    have hz : rCut M n = 0 := by
      unfold badZero at hn
      exact (Finset.mem_filter.mp hn).2
    have hb := (bracket_rCut (M := M) (N := n) hw'
      (fun _ => le_rfl)).1
    have hn0 : 0 ≤ weightedPairSum w n := by
      exact Finset.sum_nonneg fun p _ => mul_nonneg (hw p) (pairWeight_nonneg n p)
    have hzero : weightedPairSum w n = 0 := le_antisymm (hb.trans_eq hz) hn0
    have hs' := mul_le_mul_of_nonneg_left (hs n hnS) (mul_nonneg hc.le hM.le)
    have hp := (neg_le_abs (weightedPairSum w n - c * M * series n)).trans (hpoint n hnS)
    by_contra! he
    have hmt := mul_le_mul_of_nonneg_left he.2 hM.le
    have hpos : 0 < c * s₀ * M := mul_pos hη hM
    linarith only [hzero, hs', hp, he.1, hmt, hpos]
  exact (card_le_two_moments hsub hM hη ht hmark).trans
    (add_le_add (div_le_div_of_nonneg_right hr (sq_nonneg _))
      (div_le_div_of_nonneg_right hTail (by positivity)))

/-! ## Ramanujan sums and absolute convergence -/

private theorem sum_exp_range (q : ℕ) (N : ℤ) (hq : 0 < q) :
    (∑ a ∈ Finset.range q, e ((a : ℝ) * (N : ℝ) / (q : ℝ))) =
      if (q : ℤ) ∣ N then (q : ℂ) else 0 := by
  classical
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hpow (a : ℕ) :
      e ((a : ℝ) * (N : ℝ) / (q : ℝ)) = (e ((N : ℝ) / (q : ℝ))) ^ a := by
    rw [← e_nat_mul, mul_div_assoc]
  simp_rw [hpow]
  split_ifs with hd
  · obtain ⟨k, hk⟩ := hd
    have he : e ((N : ℝ) / (q : ℝ)) = 1 := by
      have hkR : (N : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
      rw [hkR, mul_comm, mul_div_cancel_right₀ _ hqR, e_int]
    simp [he]
  · set z : ℂ := e ((N : ℝ) / (q : ℝ))
    have hz_ne : z ≠ 1 := by
      intro he
      obtain ⟨k, hk⟩ := (e_eq_one_iff _).1 he
      have hR : (N : ℝ) = (q : ℝ) * (k : ℝ) := by
        have := (div_eq_iff hqR).1 hk
        linarith only [this]
      exact hd ⟨k, by exact_mod_cast hR⟩
    have hz_pow : z ^ q = 1 := by
      rw [← e_nat_mul, mul_div_cancel₀ _ hqR, e_int]
    have hmul : (∑ a ∈ Finset.range q, z ^ a) * (z - 1) = 0 := by
      rw [geom_sum_mul, hz_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hz_ne)

private theorem sum_exp_dvd_range {d q : ℕ} (hd : d ∣ q) (hq : 0 < q) (N : ℤ) :
    (∑ a ∈ (Finset.range q).filter (fun a => d ∣ a), e ((a : ℝ) * (N : ℝ) / (q : ℝ))) =
      if ((q / d : ℕ) : ℤ) ∣ N then ((q / d : ℕ) : ℂ) else (0 : ℂ) := by
  classical
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd hq
  have hk : d * (q / d) = q := Nat.mul_div_cancel' hd
  have hkp : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hd) hdp
  rw [← sum_exp_range (q / d) N hkp]
  refine Finset.sum_bij (fun a _ ↦ a / d) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha, hda⟩ := Finset.mem_filter.mp ha
    have hlt : a < q := Finset.mem_range.mp ha
    have haeq : d * (a / d) = a := Nat.mul_div_cancel' hda
    exact Finset.mem_range.mpr ((Nat.mul_lt_mul_left hdp).mp (by simpa [haeq, hk] using hlt))
  · intro a ha b hb hab
    have haeq : d * (a / d) = a := Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2
    have hbeq : d * (b / d) = b := Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2
    rw [← haeq, ← hbeq, hab]
  · intro k h
    have hlt : d * k < q := by
      rw [← hk]
      exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp h) hdp
    exact ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, dvd_mul_right _ _⟩,
      Nat.mul_div_cancel_left k hdp⟩
  · intro a ha
    have haeq : d * (a / d) = a := Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2
    have haR : (d : ℝ) * ((a / d : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast haeq
    have hqR : (d : ℝ) * ((q / d : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast hk
    congr 1
    rw [← haR, ← hqR]
    have hdn : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdp.ne'
    rw [mul_assoc, mul_div_mul_left _ _ hdn]

private theorem coprime_indicator_moebius (q a : ℕ) (hq : 0 < q) :
    (∑ d ∈ q.divisors, if d ∣ a then (ArithmeticFunction.moebius d : ℂ) else 0) =
       if Nat.Coprime a q then (1 : ℂ) else 0 := by
  classical
  rw [← Finset.sum_filter]
  have hpos : a.gcd q ≠ 0 := by
    intro hz
    have hdiv : a.gcd q ∣ q := Nat.gcd_dvd_right a q
    simp [hz] at hdiv
    omega
  have hf : q.divisors.filter (fun d ↦ d ∣ a) = (a.gcd q).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    simp [hq.ne', hpos, and_comm]
  rw [hf]
  have hm : (∑ d ∈ (a.gcd q).divisors, ArithmeticFunction.moebius d) =
      (1 : ArithmeticFunction ℤ) (a.gcd q) := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]
  rw [← Int.cast_sum, hm]
  simp [ArithmeticFunction.one_apply, Nat.Coprime]

/-- Ramanujan coefficient on an integer argument, including negative shifts. -/
def ramanujan (q : ℕ) (N : ℤ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
    e ((a : ℝ) * (N : ℝ) / (q : ℝ))

theorem ramanujan_eq_divisor_sum {q : ℕ} (hq : 0 < q) (N : ℤ) :
    ramanujan q N =
      ∑ d ∈ q.divisors.filter (fun d : ℕ ↦ (d : ℤ) ∣ N),
        (d : ℂ) * (ArithmeticFunction.moebius (q / d) : ℂ) := by
  classical
  let phase (a : ℕ) := e ((a : ℝ) * (N : ℝ) / (q : ℝ))
  change (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), phase a) = _
  rw [Finset.sum_filter]
  calc
    _ = ∑ a ∈ Finset.range q,
        ((∑ d ∈ q.divisors, if d ∣ a then (ArithmeticFunction.moebius d : ℂ) else 0) * phase a) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [coprime_indicator_moebius q a hq]
      split_ifs <;> simp
    _ = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ a ∈ (Finset.range q).filter (fun a ↦ d ∣ a), phase a := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> simp
    _ = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
        (if ((q / d : ℕ) : ℤ) ∣ N then ((q / d : ℕ) : ℂ) else (0 : ℂ)) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [sum_exp_dvd_range (Nat.mem_divisors.mp hd).1 hq]
    _ = _ := by
      conv_rhs => rw [Finset.sum_filter, ← Nat.sum_div_divisors q]
      apply Finset.sum_congr rfl
      intro d hd
      have hqd := Nat.div_div_self (Nat.mem_divisors.mp hd).1 hq.ne'
      rw [hqd]
      split_ifs <;> simp [mul_comm]

private theorem ramanujan_cast_nat (q n : ℕ) :
    ramanujan q (n : ℤ) = FareyGoldbach.ramanujanSum q n := by
  simp [ramanujan, FareyGoldbach.ramanujanSum]

private theorem e_neg_eq_star (x : ℝ) : e (-x) = star (e x) := by
  have hz : e x ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ hz
  rw [← e_add, add_neg_cancel, e_zero, e_mul_star_e]

theorem ramanujan_shift_units_sum {q : ℕ} (hq : 0 < q) (N : ℤ) :
    ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q), ramanujan q (N - b) =
      (ArithmeticFunction.moebius q : ℂ) * ramanujan q N := by
  classical
  let U := (Finset.range q).filter (fun a => Nat.Coprime a q)
  let μq : ℂ := (ArithmeticFunction.moebius q : ℂ)
  have hm (a : ℕ) (ha : a ∈ U) :
      (∑ b ∈ U, e (-((b : ℝ) * (a : ℝ) / (q : ℝ)))) = μq := by
    have hcop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
    have hsum : (∑ b ∈ U, e ((b : ℝ) * (a : ℝ) / (q : ℝ))) = μq := by
      change FareyGoldbach.ramanujanSum q a = μq
      rw [← Nat.mul_one a, FareyGoldbach.ramanujanSum_mul_coprime hq hcop,
        FareyGoldbach.ramanujanSum_right_one_eq_moebius hq]
    simp_rw [e_neg_eq_star]
    change (∑ b ∈ U, (starRingEnd ℂ) (e ((b : ℝ) * (a : ℝ) / (q : ℝ)))) = μq
    rw [← map_sum (starRingEnd ℂ), hsum]
    simp [μq]
  change (∑ b ∈ U, ∑ a ∈ U, e ((a : ℝ) * ((N - (b : ℤ) : ℤ) : ℝ) / q)) =
    μq * ∑ a ∈ U, e ((a : ℝ) * (N : ℝ) / q)
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [mul_comm μq, ← hm a ha, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← e_add]
  push_cast
  congr 1
  ring

def seriesTerm (q N : ℕ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) ^ 2 * ramanujan q (N : ℤ) / (q.totient : ℂ) ^ 2

def seriesFull (N : ℕ) : ℝ := ∑' q, (seriesTerm q N).re

theorem series_abs_summable {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun q : ℕ ↦ ‖seriesTerm q N‖) := by
  have hshift : Summable (fun n : ℕ ↦ ‖seriesTerm (n + 2) N‖) := by
    refine summable_of_sum_range_le (fun n ↦ norm_nonneg _) (c :=
      (Real.exp 8 / Real.sqrt (1 : ℝ)) *
        Real.exp (6 * Real.sqrt (Real.log (2 * (N : ℝ))))) ?_
    intro m
    have heq : (∑ n ∈ Finset.range m, ‖seriesTerm (n + 2) N‖) =
        ∑ q ∈ Finset.Icc (2 : ℕ) (m + 1), ‖seriesTerm q N‖ := by
      refine Finset.sum_bij (fun n _ ↦ n + 2) ?_ ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_range] at hn
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro n _ n' _ hn
        omega
      · intro q hq
        rw [Finset.mem_Icc] at hq
        exact ⟨q - 2, Finset.mem_range.mpr (by omega), by omega⟩
      · intros
        rfl
    rw [heq]
    simpa [seriesTerm, ramanujan_cast_nat, Nat.coprime_one_right] using
      (FareyGoldbach.rankin_tail_bound (r := 1) (n := N) (P := 1) (M := m + 1)
        (by omega) (by omega))
  exact (summable_nat_add_iff 2).mp hshift

private theorem series_summable_real {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun q : ℕ ↦ (seriesTerm q N).re) := by
  apply Summable.of_norm_bounded (series_abs_summable hN)
  intro q
  exact Complex.abs_re_le_norm _

private theorem series_even_lower_bound {N : ℕ} (hN : 1 ≤ N) (hEven : Even N) :
    (1 : ℝ) / 4 ≤ seriesFull N := by
  have hlim : Filter.Tendsto
      (fun m : ℕ ↦ ∑ q ∈ Finset.range m, (seriesTerm q N).re)
      Filter.atTop (nhds (seriesFull N)) :=
    (series_summable_real hN).hasSum.tendsto_sum_nat
  apply ge_of_tendsto hlim
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with m hm
  have h0 : (seriesTerm 0 N).re = 0 := by
    simp [seriesTerm]
  have hs : (∑ q ∈ Finset.range m, (seriesTerm q N).re) =
      (FareyGoldbach.singularTrunc 1 N (m - 1)).re := by
    have hset : (Finset.range m).erase 0 = Finset.Icc 1 (m - 1) := by
      ext q
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
      omega
    have hsplit := Finset.add_sum_erase (Finset.range m) (fun q ↦ (seriesTerm q N).re)
      (Finset.mem_range.mpr (show 0 < m by omega))
    rw [h0, zero_add, hset] at hsplit
    rw [← hsplit]
    have hf : (Finset.Icc 1 (m - 1)).filter (fun q => q.Coprime 1) =
        Finset.Icc 1 (m - 1) :=
      Finset.filter_true_of_mem (fun q _ ↦ Nat.coprime_one_right q)
    simp only [FareyGoldbach.singularTrunc, hf, Complex.re_sum, seriesTerm, ramanujan_cast_nat]
  rw [hs]
  exact FareyGoldbach.singularTrunc_re_ge_quarter (by omega) (by omega) hEven (by omega)

private theorem ramanujan_im_zero (q : ℕ) (N : ℤ) : (ramanujan q N).im = 0 := by
  by_cases hq : q = 0
  · subst q
    simp [ramanujan]
  · rw [ramanujan_eq_divisor_sum (by omega)]
    simp [Complex.im_sum, Complex.mul_im]

private def seriesArithmetic (k j N : ℕ) : ArithmeticFunction ℝ where
  toFun q := (ArithmeticFunction.moebius q : ℝ)^k * (ramanujan q (N : ℤ)).re / (q.totient : ℝ)^j
  map_zero' := by simp [ramanujan]

private theorem series_arithmetic_spec (k j N q : ℕ) :
    (seriesArithmetic k j N q : ℂ) =
      (ArithmeticFunction.moebius q : ℂ)^k * ramanujan q (N : ℤ) / (q.totient : ℂ)^j := by
  have hR : (↑((ramanujan q (N : ℤ)).re) : ℂ) = ramanujan q (N : ℤ) := by
    apply Complex.ext
    · simp
    · simp [ramanujan_im_zero]
  change (↑((ArithmeticFunction.moebius q : ℝ)^k *
    (ramanujan q (N : ℤ)).re / (q.totient : ℝ)^j) : ℂ) = _
  push_cast
  rw [hR]

private theorem series_arithmetic_multiplicative (k j N : ℕ) :
    (seriesArithmetic k j N).IsMultiplicative := by
  refine ⟨?_, fun {a b} hab ↦ ?_⟩
  · change (ArithmeticFunction.moebius 1 : ℝ)^k *
      (ramanujan 1 (N : ℤ)).re / ((1 : ℕ).totient : ℝ)^j = 1
    simp [ramanujan_cast_nat, FareyGoldbach.ramanujanSum_one]
  by_cases ha : a = 0
  · subst a
    simp
  by_cases hb : b = 0
  · subst b
    simp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, series_arithmetic_spec, series_arithmetic_spec, series_arithmetic_spec,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab,
    ramanujan_cast_nat, ramanujan_cast_nat, ramanujan_cast_nat,
    FareyGoldbach.ramanujanSum_mul_of_coprime (by omega) (by omega) hab, Nat.totient_mul hab]
  push_cast
  rw [mul_pow, mul_pow]
  ring

private theorem series_arithmetic_prime_sum {k j N p : ℕ} (hk : 0 < k) (hp : p.Prime) :
    (∑' i : ℕ, seriesArithmetic k j N (p ^ i)) = 1 + seriesArithmetic k j N p := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, (series_arithmetic_multiplicative k j N).map_one]
  · intro i hi
    have hge : 2 ≤ i := by simp only [Finset.mem_range, not_lt] at hi; omega
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    change (ArithmeticFunction.moebius (p ^ i) : ℝ)^k *
      (ramanujan (p ^ i) (N : ℤ)).re / (((p ^ i).totient : ℝ)^j) = 0
    simp [ArithmeticFunction.moebius_apply_prime_pow hp h0, h1, hk.ne']

private theorem series_arithmetic_norm (k j N q : ℕ) :
    ‖seriesArithmetic k j N q‖ =
      ‖(ArithmeticFunction.moebius q : ℂ)^k * ramanujan q (N : ℤ) / (q.totient : ℂ)^j‖ := by
  rw [← series_arithmetic_spec, Complex.norm_real]

private theorem binary_series_arithmetic (N q : ℕ) :
    seriesArithmetic 2 2 N q = (seriesTerm q N).re := by
  rw [← Complex.ofReal_re (seriesArithmetic 2 2 N q)]
  exact congrArg Complex.re (series_arithmetic_spec 2 2 N q)

private theorem series_euler_product {N : ℕ} (hN : 1 ≤ N) :
    (∏' p : Nat.Primes, (1 + FareyGoldbach.localFactor 1 N p.val)) = seriesFull N := by
  have hs : Summable (fun q : ℕ ↦ ‖seriesArithmetic 2 2 N q‖) := by
    simpa only [series_arithmetic_norm, seriesTerm] using series_abs_summable hN
  have hp := (series_arithmetic_multiplicative 2 2 N).eulerProduct_tprod hs
  have hf (p : Nat.Primes) : (∑' i : ℕ, seriesArithmetic 2 2 N (p.val ^ i)) =
      1 + seriesArithmetic 2 2 N p.val := series_arithmetic_prime_sum (by omega) p.property
  simp_rw [hf, binary_series_arithmetic] at hp
  change (∏' p : Nat.Primes, (1 + FareyGoldbach.localFactor 1 N p.val)) = ∑' q, (seriesTerm q N).re
  rw [← hp]
  apply tprod_congr
  intro p
  let n : ℕ := p.val
  change 1 + FareyGoldbach.localFactor 1 N n = 1 + (seriesTerm n N).re
  have hn : n.Prime := p.property
  have h := FareyGoldbach.localFactor_eq_complex (r := 1) (n := N) hn
  rw [ite_eq_left (Nat.coprime_one_right n)] at h
  have hre : FareyGoldbach.localFactor 1 N n = (seriesTerm n N).re := by
    simpa only [Complex.ofReal_re, seriesTerm, ramanujan_cast_nat] using congrArg Complex.re h
  rw [hre]

/-- The binary Euler product, with an absolute positive lower bound on even targets. -/
theorem series_euler_even {N : ℕ} (hN : 1 ≤ N) (hEven : Even N) :
    seriesFull N = (∏' p : Nat.Primes, (1 + FareyGoldbach.localFactor 1 N p.val)) ∧
      (1 : ℝ) / 4 ≤ seriesFull N :=
  ⟨(series_euler_product hN).symm, series_even_lower_bound hN hEven⟩

def ternarySeriesTerm (q N : ℕ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) * ramanujan q (N : ℤ) / (q.totient : ℂ)^3

def seriesThree (N : ℕ) : ℝ := ∑' q, (ternarySeriesTerm q N).re

private theorem ternary_series_arithmetic (N q : ℕ) :
    seriesArithmetic 1 3 N q = (ternarySeriesTerm q N).re := by
  rw [← Complex.ofReal_re (seriesArithmetic 1 3 N q)]
  simpa only [ternarySeriesTerm, pow_one] using congrArg Complex.re (series_arithmetic_spec 1 3 N q)

private theorem ternary_series_norm_le (q N : ℕ) :
    ‖seriesArithmetic 1 3 N q‖ ≤ ‖seriesTerm q N‖ := by
  by_cases hsf : Squarefree q
  · have hmu : ‖(ArithmeticFunction.moebius q : ℂ)‖ = 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsf
    have htot : (1 : ℝ) ≤ ‖(q.totient : ℂ)‖ := by
      rw [Complex.norm_natCast]
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hsf.ne_zero))
    simp only [series_arithmetic_norm, seriesTerm, norm_div, norm_mul, norm_pow, hmu,
      one_pow, one_mul]
    rw [pow_succ _ 2]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (le_mul_of_one_le_right (by positivity) htot)
  · rw [series_arithmetic_norm]
    simp [seriesTerm, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]

private def ternaryLocalFactor (N p : ℕ) : ℝ :=
  if p ∣ N then -(1 / ((p : ℝ) - 1)^2) else 1 / ((p : ℝ) - 1)^3

private theorem ternary_factor_spec {p N : ℕ} (hp : p.Prime) :
    seriesArithmetic 1 3 N p = ternaryLocalFactor N p := by
  apply Complex.ofReal_injective
  rw [series_arithmetic_spec, ramanujan_cast_nat,
    FareyGoldbach.ramanujanSum_prime hp N, ArithmeticFunction.moebius_apply_prime hp,
    Nat.totient_prime hp]
  have hp1 : ((p - 1 : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hp.one_lt).ne'
  have hpR : ((p : ℝ) - 1) = ((p - 1 : ℕ) : ℝ) := (Nat.cast_sub hp.one_lt.le).symm
  unfold ternaryLocalFactor
  by_cases h : p ∣ N
  · simp only [h, ite_true, hpR, pow_one, Int.reduceNeg, Int.cast_neg, Int.cast_one]
    push_cast
    field_simp [hp1]
  · simp only [h, ite_false, hpR, pow_one, Int.reduceNeg, Int.cast_neg, Int.cast_one]
    push_cast
    ring

private theorem ternary_euler_tendsto {N : ℕ} (hN : 1 ≤ N) :
    Filter.Tendsto (fun m : ℕ ↦ ∏ p ∈ m.primesBelow, (1 + ternaryLocalFactor N p))
      Filter.atTop (nhds (seriesThree N)) := by
  have hs : Summable (fun q : ℕ ↦ ‖seriesArithmetic 1 3 N q‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ternary_series_norm_le q N)
      (series_abs_summable hN)
  have ht := (series_arithmetic_multiplicative 1 3 N).eulerProduct hs
  have htarget : (∑' q, seriesArithmetic 1 3 N q) = seriesThree N :=
    tsum_congr (ternary_series_arithmetic N)
  rw [htarget] at ht
  have hsrc (m : ℕ) : (∏ p ∈ m.primesBelow, ∑' e, seriesArithmetic 1 3 N (p ^ e)) =
      ∏ p ∈ m.primesBelow, (1 + ternaryLocalFactor N p) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hp' : p.Prime := (Nat.mem_primesBelow.mp hp).2
    rw [series_arithmetic_prime_sum (by omega) hp', ternary_factor_spec hp']
  simpa only [hsrc] using ht

theorem ternary_series_pos_of_odd {N : ℕ} (hodd : Odd N) :
    (1 : ℝ) / 2 ≤ seriesThree N := by
  have hN : 1 ≤ N := by obtain ⟨k, hk⟩ := hodd; omega
  apply ge_of_tendsto (ternary_euler_tendsto hN)
  filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with m hm
  have hs : (Finset.Icc 1 (m - 1)).filter Nat.Prime = m.primesBelow := by
    ext p
    rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨_, hp⟩, hpr⟩
      exact ⟨by omega, hpr⟩
    · rintro ⟨hp, hpr⟩
      exact ⟨⟨hpr.one_lt.le, by omega⟩, hpr⟩
  have hlow := FareyGoldbach.finiteEulerProd_ge_half 2 2 (m-1) (by decide) (by omega)
  rw [hs] at hlow
  apply hlow.trans
  apply FareyGoldbach.real_prod_le_prod
  · intro p hp
    have pPrime := (Nat.mem_primesBelow.mp hp).2
    by_cases hp2 : p ∣ 2
    · simp [FareyGoldbach.localFactor, hp2]
    · have hpR : (2 : ℝ) ≤ p := by exact_mod_cast pPrime.two_le
      have hh : (1 : ℝ) / ((p : ℝ)-1)^2 ≤ 1 := by
        exact div_le_one_of_le₀ (by nlinarith) (by positivity)
      simp only [FareyGoldbach.localFactor, hp2, ite_false]
      linarith
  · intro p hp
    have php := (Nat.mem_primesBelow.mp hp).2
    by_cases hp2 : p ∣ 2
    · have peq : p = 2 := (Nat.le_of_dvd (by omega : 0 < 2) hp2).antisymm php.two_le
      have hn : ¬2 ∣ N := fun h ↦ (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
      norm_num [peq, FareyGoldbach.localFactor, ternaryLocalFactor, hn]
    · have hpR : (2 : ℝ) ≤ p := by exact_mod_cast php.two_le
      by_cases hN : p ∣ N
      · simp [FareyGoldbach.localFactor, ternaryLocalFactor, hp2, hN]
      · simp only [FareyGoldbach.localFactor, ternaryLocalFactor, hp2, hN, ite_false]
        have h1 : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1)^2 := by positivity
        have h2 : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1)^3 := by
          exact div_nonneg (by norm_num) (pow_nonneg (by linarith) _)
        linarith

/-! ## Completion of the discrete geometric model -/

open MeasureTheory

private theorem e_eq_midscale (x : ℝ) : e x = MidscaleLocalizedParity.e x := by
  unfold FareyGoldbach.e MidscaleLocalizedParity.e
  congr 1
  ring

/-- Exponential damping at scale X, shared by both summands. -/
def damping (X : ℝ) (n : ℕ) : ℝ := Real.exp (-(n : ℝ) / X)

private theorem damping_add (X : ℝ) (m n : ℕ) :
    damping X (m + n) = damping X m * damping X n := by
  unfold damping
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

private theorem damping_pow (X : ℝ) (n : ℕ) :
    damping X n = (Real.exp (-1 / X)) ^ n := by
  unfold damping
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private def completedMode (X : ℝ) (m N n : ℕ) (α : ℝ) : ℂ :=
  (damping X (m + (n + 1)) : ℂ) *
      e (α * (((m + (n + 1) : ℕ) : ℝ) - (N : ℝ)))

private theorem continuous_completedMode (X : ℝ) (m N n : ℕ) :
    Continuous (completedMode X m N n) := by
  unfold completedMode FareyGoldbach.e
  fun_prop

private theorem norm_completedMode (X : ℝ) (m N n : ℕ) (α : ℝ) :
    ‖completedMode X m N n α‖ = damping X (m + (n + 1)) := by
  rw [completedMode, norm_mul, norm_e, mul_one, Complex.norm_real, damping,
    Real.norm_of_nonneg (Real.exp_pos _).le]

private theorem summable_completedMode_bound {X : ℝ} (hX : 0 < X) (m : ℕ) :
    Summable (fun n : ℕ => damping X (m + (n + 1))) := by
  have h := summable_geometric_of_lt_one (Real.exp_pos (-1 / X)).le
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hX))
  convert h.mul_left (damping X (m + 1)) using 1
  funext n
  rw [← damping_pow, ← damping_add]
  congr 1
  omega

private theorem integral_completedMode {X : ℝ} (hX : 0 < X) (m N : ℕ) :
    (∫ α in (0 : ℝ)..1, ∑' n : ℕ, completedMode X m N n α) =
      if m < N then (damping X N : ℂ) else 0 := by
  have hterm (n : ℕ) :
      (∫ α in (0 : ℝ)..1, completedMode X m N n α) =
        if m + (n + 1) = N then (damping X N : ℂ) else 0 := by
    let k : ℤ := (m : ℤ) + ((n : ℤ) + 1) - (N : ℤ)
    have hcast : (((m + (n + 1) : ℕ) : ℝ) - (N : ℝ)) = (k : ℝ) := by
      dsimp [k]
      push_cast
      ring
    have hk : k = 0 ↔ m + (n + 1) = N := by
      dsimp [k]
      omega
    simp only [completedMode, hcast, e_eq_midscale, intervalIntegral.integral_const_mul,
      MidscaleLocalizedParity.circle_orthogonality, hk]
    split_ifs with h <;> simp [h]
  have hnorm :
      Summable (fun n : ℕ =>
        ∫ α in Set.Ioc (0 : ℝ) 1, ‖completedMode X m N n α‖) := by
    convert summable_completedMode_bound hX m using 1
    funext n
    simp only [norm_completedMode, setIntegral_const, measureReal_def, Real.volume_Ioc,
      sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
  simp only [intervalIntegral.integral_of_le zero_le_one] at hterm ⊢
  rw [← integral_tsum_of_summable_integral_norm
    (fun n => (continuous_completedMode X m N n).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    hnorm]
  simp_rw [hterm]
  by_cases hm : m < N
  · rw [ite_eq_left hm, tsum_eq_single (N - m - 1)]
    · rw [ite_eq_left (by omega)]
    · intro b hb
      rw [ite_eq_right (by omega)]
  · rw [ite_eq_right hm]
    simp only [show ∀ n : ℕ, m + (n + 1) ≠ N by omega, ite_false, tsum_zero]

/-- Coefficient of the damped discrete short and geometric long models. -/
def discreteModelCoeff (X : ℝ) (S : Finset ℕ) (w : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∫ α in (0 : ℝ)..1,
    (∑ m ∈ S, w m * (damping X m : ℂ) * e (α * (m : ℝ))) *
      (∑' n : ℕ, (damping X (n + 1) : ℂ) * e (α * (n + 1 : ℕ))) *
      e (-(α * (N : ℝ)))

/-- Exact Fourier coefficient of the product of a finite damped model and the
infinite damped geometric model on positive integers. -/
theorem geometric_model_coeff {X : ℝ} (hX : 0 < X) (S : Finset ℕ)
    (w : ℕ → ℂ) (N : ℕ) (_hS : ∀ m ∈ S, 0 < m) :
    discreteModelCoeff X S w N =
      (damping X N : ℂ) * ∑ m ∈ S.filter (fun m => m < N), w m := by
  classical
  unfold discreteModelCoeff
  have hexpand (α : ℝ) :
      (∑ m ∈ S, w m * (damping X m : ℂ) * e (α * (m : ℝ))) *
        (∑' n : ℕ, (damping X (n + 1) : ℂ) * e (α * (n + 1 : ℕ))) *
        e (-(α * (N : ℝ))) =
      ∑ m ∈ S, w m * ∑' n : ℕ, completedMode X m N n α := by
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [completedMode, damping_add X m (n + 1), Complex.ofReal_mul]
    have hphase : e (α * (m : ℝ)) * e (α * (n + 1 : ℕ)) * e (-(α * (N : ℝ))) =
        e (α * (((m + (n + 1) : ℕ) : ℝ) - (N : ℝ))) := by
      rw [← e_add, ← e_add]
      congr 1
      push_cast
      ring
    linear_combination
      (w m * (damping X m : ℂ) * (damping X (n + 1) : ℂ)) * hphase
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_completedMode hX]
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> simp [mul_comm]
  · intro m _
    have hcont : Continuous (fun α => ∑' n : ℕ, completedMode X m N n α) :=
      continuous_tsum (continuous_completedMode X m N) (summable_completedMode_bound hX m)
        (fun n α => (norm_completedMode X m N n α).le)
    exact (continuous_const.mul hcont).intervalIntegrable _ _

private theorem ramanujan_neg {q : ℕ} (hq : 0 < q) (N : ℤ) :
    ramanujan q (-N) = ramanujan q N := by
  rw [ramanujan_eq_divisor_sum hq, ramanujan_eq_divisor_sum hq]
  simp [dvd_neg]

/-- Completing the Farey models produces the exact discrete mass times the
truncated singular series, before removal of the common damping. -/
theorem completed_ramanujan_model {X : ℝ} (hX : 0 < X) (S : Finset ℕ)
    (w : ℕ → ℂ) (N Q : ℕ) (hS : ∀ m ∈ S, 0 < m) :
    (∑ q ∈ Finset.Icc 1 Q,
      (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
        (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          e ((a : ℝ) * (-(N : ℤ) : ℤ) / (q : ℝ))) *
          discreteModelCoeff X S w N) =
      (damping X N : ℂ) * (∑ m ∈ S.filter (fun m => m < N), w m) *
        (∑ q ∈ Finset.Icc 1 Q, seriesTerm q N) := by
  rw [geometric_model_coeff hX S w N hS]
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  change (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
      ramanujan q (-(N : ℤ)) *
      ((damping X N : ℂ) * ∑ m ∈ S.filter (fun m => m < N), w m) = _
  rw [ramanujan_neg (Finset.mem_Icc.mp hq).1]
  unfold seriesTerm
  ring

private theorem inverse_square_tail {b C : ℝ} (hb : 0 < b) (hhalf : b ≤ 1 / 2)
    (hC : 0 ≤ C) (f : ℝ → ℂ)
    (hpoint : ∀ β ∈ Set.Ioc b (1 / 2), ‖f β‖ ≤ C / β ^ 2) :
    ‖∫ β in b..(1 / 2 : ℝ), f β‖ ≤ C / b := by
  have hpos (x : ℝ) (hx : x ∈ Set.uIcc b (1 / 2 : ℝ)) : 0 < x := by
    rw [Set.uIcc_of_le hhalf] at hx
    exact hb.trans_le hx.1
  have hcont : ContinuousOn (fun β : ℝ => C / β ^ 2) (Set.uIcc b (1 / 2 : ℝ)) :=
    continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun x hx => pow_ne_zero 2 (hpos x hx).ne')
  have h0 : (0 : ℝ) ∉ Set.uIcc b (1 / 2 : ℝ) := fun h => (hpos 0 h).false
  have hp : (∫ β in b..(1 / 2 : ℝ), β ^ (-2 : ℤ)) = b⁻¹ - 2 := by
    rw [integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
    norm_num
    ring
  calc
    _ ≤ ∫ β in b..(1 / 2 : ℝ), C / β ^ 2 :=
      intervalIntegral.norm_integral_le_of_norm_le hhalf
        (Filter.Eventually.of_forall hpoint) hcont.intervalIntegrable
    _ = C * (b⁻¹ - 2) := by
      have he (β : ℝ) : C / β ^ 2 = C * β ^ (-2 : ℤ) := by
        simp [div_eq_mul_inv, zpow_neg]
      simp_rw [he]
      rw [intervalIntegral.integral_const_mul, hp]
    _ ≤ C / b := by rw [div_eq_mul_inv]; linarith

/-- Sum the omitted model integrals with their actual Ramanujan weights.
The pointwise input is the reciprocal-square majorant for the sum of both tails,
after reflecting the negative-frequency integration interval. -/
theorem completed_model_tail {M W C : ℝ} (hM : 0 < M) (hW : 0 < W)
    (hWsmall : W ≤ M / 2) (hC : 0 ≤ C) (Q : ℕ) (F : ℕ → ℕ → ℝ → ℂ)
    (hpoint : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ coprimeClasses q,
      ∀ β ∈ Set.Ioc (W / ((q : ℝ) * M)) (1 / 2), ‖F q a β‖ ≤ C / β ^ 2) :
    ‖∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ coprimeClasses q,
      ((ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
        (∫ β in (W / ((q : ℝ) * M))..(1 / 2 : ℝ), F q a β)‖ ≤
      C * (M / W) * (Real.exp 2 * Q) := by
  classical
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, (C * (M / W)) * ((q : ℝ) / (q.totient : ℝ)) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqN : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hqN
      have hqM : 0 < (q : ℝ) * M := by positivity
      have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hqN)
      have hrad : W / ((q : ℝ) * M) ≤ 1 / 2 := by
        apply (div_le_iff₀ hqM).2
        nlinarith [mul_le_mul_of_nonneg_right hqR hM.le]
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _a ∈ coprimeClasses q, (1 / (q.totient : ℝ) ^ 2) * (C * (q * M) / W) := by
          apply Finset.sum_le_sum
          intro a ha
          have hμ : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
          rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast]
          apply mul_le_mul
          · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
            simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hμ 2
          · have h := inverse_square_tail (div_pos hW hqM) hrad hC (F q a) (hpoint q hq a ha)
            convert h using 1
            field_simp
          · exact norm_nonneg _
          · positivity
        _ = _ := by
          rw [Finset.sum_const, card_coprimeClasses, nsmul_eq_mul]
          field_simp
    _ = (C * (M / W)) * ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [pow_one] using sum_div_totient_pow_le 1 Q

/-! ## The power regions and the prime-gap implication -/

/-- The union of the projection and transport power ranges. -/
theorem phase_union {θ m : ℝ} (_hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (h : min (1 / 2) (1 - θ) < m) :
    1 / 2 < m ∨ (1 / 2 < θ ∧ θ < 1 ∧ 1 - θ < m ∧ m ≤ 1 / 2) := by
  by_cases hp : 1 / 2 < m
  · exact Or.inl hp
  have hm : m ≤ 1 / 2 := le_of_not_gt hp
  have ht : 1 - θ < m := by
    by_contra! ht
    exact (not_lt_of_ge (le_min hm ht)) h
  exact Or.inr ⟨by linarith, hθ₁, ht, hm⟩

/-- An integral output window with a restricted summand forces a prime in the partner interval. -/
theorem prime_gap_obstruction {Y H M N p r : ℕ}
    (lo : Y + M ≤ N) (hi : N ≤ Y + M + H)
    (small : p ≤ M) (hs : p + r = N) (prime : Nat.Prime r) :
    ∃ p' : ℕ, Nat.Prime p' ∧ Y ≤ p' ∧ p' ≤ Y + H + M := by
  refine ⟨r, prime, ?_, ?_⟩ <;> omega

/-- The same partner-interval implication with real window endpoints and cutoff. -/
theorem prime_gap_obstruction_real {Y H M : ℝ} {N p r : ℕ}
    (lo : Y + M ≤ (N : ℝ)) (hi : (N : ℝ) ≤ Y + M + H)
    (small : (p : ℝ) ≤ M) (hs : p + r = N) (prime : Nat.Prime r) :
    ∃ r' : ℕ, Nat.Prime r' ∧ Y ≤ (r' : ℝ) ∧ (r' : ℝ) ≤ Y + H + M := by
  have hsum : (p : ℝ) + (r : ℝ) = (N : ℝ) := by exact_mod_cast hs
  have hp : 0 ≤ (p : ℝ) := by positivity
  refine ⟨r, prime, ?_, ?_⟩ <;> linarith

/-- Eventual representations in every polylogarithmic window force polylogarithmic
consecutive-prime gaps when the restricted summand is little-o of the window. -/
theorem consecutive_prime_gaps_of_eventual_windows {ε : ℝ} (hε : 0 < ε)
    (M : ℝ → ℝ)
    (hratio : Tendsto (fun X : ℝ => M X / (Real.log X) ^ (6 + ε)) atTop (𝓝 0))
    (hwindows : ∀ᶠ X : ℝ in atTop,
      ∃ N p r : ℕ, p.Prime ∧ r.Prime ∧ p + r = N ∧ (p : ℝ) ≤ M X ∧
        X ≤ (N : ℝ) ∧ (N : ℝ) ≤ X + (Real.log X) ^ (6 + ε)) :
    ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ, ∀ P P' : ℕ, P₀ ≤ P → P.Prime → P'.Prime →
      P < P' → (∀ r : ℕ, P < r → r < P' → ¬r.Prime) →
        (P' : ℝ) - (P : ℝ) ≤ C * (Real.log (P : ℝ)) ^ (6 + ε) := by
  let a : ℝ := 6 + ε
  let H : ℝ → ℝ := fun x => (Real.log x) ^ a
  let A : ℝ := (2 : ℝ) ^ a
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) a
  have hH : Tendsto (fun x : ℝ => H x / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, H] using
      (isLittleO_log_rpow_rpow_atTop a (s := (1 : ℝ)) zero_lt_one).tendsto_div_nhds_zero
  have hHsmall : ∀ᶠ x in atTop, H x / x < 1 :=
    hH.eventually_lt_const zero_lt_one
  have hMsmall : ∀ᶠ x in atTop, M x / H x < 1 / A :=
    hratio.eventually_lt_const (div_pos one_pos hA)
  obtain ⟨U, hU⟩ := eventually_atTop.1 (hwindows.and hMsmall)
  obtain ⟨V, hV⟩ := eventually_atTop.1 (hHsmall.and (eventually_ge_atTop (2 : ℝ)))
  refine ⟨1 + A, by linarith, ⌈max U V⌉₊, ?_⟩
  intro P P' hP₀ _hPrimeP _hPrimeP' _hpp hconsecutive
  have hPbig : max U V ≤ (P : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hP₀)
  obtain ⟨hPsmall, hP2⟩ := hV P ((le_max_right U V).trans hPbig)
  have hPpos : (0 : ℝ) < P := by linarith
  have hPlog : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  have hHP : 0 < H P := Real.rpow_pos_of_pos hPlog a
  have hHPle : H P ≤ (P : ℝ) := by
    have ht := (div_lt_iff₀ hPpos).mp hPsmall
    linarith
  let X : ℝ := (P : ℝ) + H P
  have hPX : (P : ℝ) ≤ X := by dsimp [X]; linarith
  have hXpos : 0 < X := hPpos.trans_le hPX
  have hXle : X ≤ (P : ℝ) ^ 2 := by
    calc
      X ≤ 2 * (P : ℝ) := by dsimp [X]; linarith
      _ ≤ (P : ℝ) ^ 2 := by
        nlinarith [mul_nonneg hPpos.le (show 0 ≤ (P : ℝ) - 2 by linarith)]
  have hXlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hHX : 0 < H X := Real.rpow_pos_of_pos hXlog a
  have hHXle : H X ≤ A * H P := by
    have hlogX := Real.log_le_log hXpos hXle
    rw [Real.log_pow] at hlogX
    norm_num at hlogX
    calc
      H X ≤ (2 * Real.log (P : ℝ)) ^ a := Real.rpow_le_rpow hXlog.le hlogX ha
      _ = A * H P := Real.mul_rpow (by norm_num) hPlog.le
  obtain ⟨hwindow, hmx⟩ := hU X (((le_max_left U V).trans hPbig).trans hPX)
  have hMX : M X < H P := calc
    M X < 1 / A * H X := (div_lt_iff₀ hHX).mp hmx
    _ ≤ 1 / A * (A * H P) :=
      mul_le_mul_of_nonneg_left hHXle (div_nonneg zero_le_one hA.le)
    _ = H P := by field_simp
  obtain ⟨N, p, r, _hp, hr, hsum, hcut, hlow, hhigh⟩ := hwindow
  have hrwin := prime_gap_obstruction_real (Y := X - M X) (H := H X)
    (M := M X) (N := N) (p := p) (r := r)
    (by linarith) (by change (N : ℝ) ≤ X + (H X) at hhigh; linarith)
    hcut hsum hr
  obtain ⟨q, hq, hqlo, hqhi⟩ := hrwin
  have hPq : (P : ℝ) < (q : ℝ) := by dsimp [X] at hqlo hMX; linarith
  have hqbound : (q : ℝ) ≤ (P : ℝ) + (1 + A) * H P := by
    dsimp [X] at hqhi
    nlinarith
  change (P' : ℝ) - (P : ℝ) ≤ (1 + A) * H P
  by_contra! hgap
  have hqP' : (q : ℝ) < (P' : ℝ) := by linarith
  exact hconsecutive q (by exact_mod_cast hPq) (by exact_mod_cast hqP') hq

/-! ## The classical density exponent -/

theorem classical_density_margin {m : ℝ} (hm : 2 / 15 < m) :
    2 - (30 / 13) * (1 - m) = (30 / 13) * (m - 2 / 15) ∧
      0 < 2 - (30 / 13) * (1 - m) := by
  constructor
  · ring
  · linarith

/-! ## Testing the binary error against reflected primes -/

/-- The first-coordinate odd primes used to test the binary error. -/
def oddOuterPrimes (H : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊H⌋₊ + 1)).filter fun p => p.Prime ∧ Odd p

private theorem odd_outer_log_square_bound {H : ℝ} (hH : 1 ≤ H) :
    ∑ p ∈ oddOuterPrimes H, (Real.log (p : ℝ)) ^ 2 ≤
      Real.log 4 * H * Real.log (2 * H) := by
  classical
  let s := oddOuterPrimes H
  have hH₀ : 0 ≤ H := by linarith
  have hlog : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hs : s ⊆ Nat.primesLE ⌊H⌋₊ := by
    intro p hp
    obtain ⟨hpRange, hpPrime, _⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hpRange), hpPrime⟩
  calc
    _ ≤ ∑ p ∈ s, Real.log (p : ℝ) * Real.log (2 * H) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpFloor, hpPrime⟩ := Nat.mem_primesLE.mp (hs hp)
      have hpH : (p : ℝ) ≤ H := (Nat.cast_le.mpr hpFloor).trans (Nat.floor_le hH₀)
      have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hpPrime.pos
      have hp₁ : 1 ≤ (p : ℝ) := by exact_mod_cast hpPrime.one_le
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hp₀ (by linarith)) (Real.log_nonneg hp₁)
    _ = (∑ p ∈ s, Real.log (p : ℝ)) * Real.log (2 * H) := by rw [Finset.sum_mul]
    _ ≤ Chebyshev.theta H * Real.log (2 * H) := by
      rw [Chebyshev.theta_eq_sum_primesLE]
      apply mul_le_mul_of_nonneg_right _ hlog
      exact Finset.sum_le_sum_of_subset_of_nonneg hs fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Chebyshev.theta_le_log4_mul_x hH₀) hlog

/-- Cauchy–Schwarz over the reflected odd primes, using the full even-target energy. -/
theorem ternary_outer_cs {N : ℕ} (hN : Odd N) {H M E : ℝ}
    (hH : 1 ≤ H) (hHN : H ≤ (N : ℝ)) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (err : ℕ → ℝ)
    (hprojected : ∑ n ∈ evenTargets ((N : ℝ) - H) H, (err n) ^ 2 ≤ H * M ^ 2 * E) :
    |∑ p ∈ oddOuterPrimes H, Real.log (p : ℝ) * err (N - p)| ≤
      H * M * Real.sqrt (Real.log 4 * Real.log (2 * H) * E) := by
  classical
  let s := oddOuterPrimes H
  have hC : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have hweights := odd_outer_log_square_bound hH
  have hH₀ : 0 ≤ H := by linarith
  have hlog : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hpData (p : ℕ) (hp : p ∈ s) : (p : ℝ) ≤ H ∧ p ≤ N ∧ Odd p := by
    obtain ⟨hpRange, hpOdd⟩ := Finset.mem_filter.mp hp
    have hpFloor : p ≤ ⌊H⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hpRange)
    have hpH : (p : ℝ) ≤ H := (Nat.cast_le.mpr hpFloor).trans (Nat.floor_le hH₀)
    exact ⟨hpH, by exact_mod_cast hpH.trans hHN, hpOdd.2⟩
  have hreflect : s.image (fun p => N - p) ⊆ evenTargets ((N : ℝ) - H) H := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hpH, hpN, hpOdd⟩ := hpData p hp
    have hlo : (N : ℝ) - H ≤ ((N - p : ℕ) : ℝ) := by rw [Nat.cast_sub hpN]; linarith
    have hhi : ((N - p : ℕ) : ℝ) ≤ ((N : ℝ) - H) + H := by
      rw [Nat.cast_sub hpN]
      have : 0 ≤ (p : ℝ) := by positivity
      linarith
    have hf : N - p ≤ ⌊(N : ℝ) - H + H⌋₊ := Nat.le_floor hhi
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hf), hlo, hhi, Nat.Odd.sub_odd hN hpOdd⟩
  have hinj : Set.InjOn (fun p : ℕ => N - p) (s : Set ℕ) := by
    intro p hp q hq hEq
    have hpN := (hpData p hp).2.1
    have hqN := (hpData q hq).2.1
    dsimp at hEq
    omega
  have htest : ∑ p ∈ s, (err (N - p)) ^ 2 ≤ H * M ^ 2 * E := calc
    _ = ∑ n ∈ s.image (fun p => N - p), (err n) ^ 2 := by
      rw [Finset.sum_image (fun p hp q hq hEq => hinj hp hq hEq)]
    _ ≤ ∑ n ∈ evenTargets ((N : ℝ) - H) H, (err n) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hreflect (fun n _ _ => sq_nonneg (err n))
    _ ≤ _ := hprojected
  let T : ℝ := ∑ p ∈ s, Real.log (p : ℝ) * err (N - p)
  have hT : T ^ 2 ≤ (H * M) ^ 2 * (Real.log 4 * Real.log (2 * H) * E) := calc
    _ ≤ (∑ p ∈ s, (Real.log (p : ℝ)) ^ 2) * ∑ p ∈ s, (err (N - p)) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s (fun p => Real.log (p : ℝ)) (fun p => err (N - p))
    _ ≤ (Real.log 4 * H * Real.log (2 * H)) * (H * M ^ 2 * E) :=
      mul_le_mul hweights htest (Finset.sum_nonneg (fun p _ => sq_nonneg (err (N - p))))
        (by positivity)
    _ = _ := by ring
  change |T| ≤ _
  apply (sq_le_sq₀ (abs_nonneg T) (by positivity)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  exact hT

/-- Ordered true-prime ternary representations with two independent sharp cutoffs. -/
def ternaryCut (H M : ℝ) (N : ℕ) : ℝ := by
  classical
  exact ∑ p ∈ (Finset.range N).filter (fun p : ℕ => (p : ℝ) ≤ H),
    weightedPrime p * rCut M (N - p)

/-- Reconstructs the finite ternary main term from reduced-residue prefix masses. -/
theorem ternary_series_residue_main (N Q : ℕ) (H : ℝ) :
    ∑ q ∈ Finset.Icc 1 Q,
      ((ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
        (∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
          ((H : ℂ) / (q.totient : ℂ)) * ramanujan q ((N : ℤ) - b)) =
      (H : ℂ) * ∑ q ∈ Finset.Icc 1 Q, ternarySeriesTerm q N := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hqpos : 0 < q := (Finset.mem_Icc.mp hq).1
  have hφ : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hqpos).ne'
  rw [← Finset.mul_sum, ramanujan_shift_units_sum hqpos]
  unfold ternarySeriesTerm
  rcases ArithmeticFunction.moebius_eq_or q with h | h | h
  all_goals rw [h]
  all_goals push_cast
  all_goals field_simp
  ring

private theorem ramanujan_reflect_mod {q : ℕ} (hq : 0 < q) (N p : ℕ) :
    ramanujan q ((N : ℤ) - p) = ramanujan q ((N : ℤ) - (p % q : ℕ)) := by
  rw [ramanujan_eq_divisor_sum hq, ramanujan_eq_divisor_sum hq]
  congr 1
  ext d
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hd, hv⟩
    refine ⟨hd, ?_⟩
    have hdq : (d : ℤ) ∣ (q : ℤ) := by exact_mod_cast (Nat.mem_divisors.mp hd).1
    have hmod : ((p % q : ℕ) : ℤ) + (q : ℤ) * ((p / q : ℕ) : ℤ) = (p : ℤ) := by
      exact_mod_cast Nat.mod_add_div p q
    have hm := dvd_mul_of_dvd_left hdq ((p / q : ℕ) : ℤ)
    have ha := dvd_add hv hm
    convert ha using 1; omega
  · rintro ⟨hd, hv⟩
    refine ⟨hd, ?_⟩
    have hdq : (d : ℤ) ∣ (q : ℤ) := by exact_mod_cast (Nat.mem_divisors.mp hd).1
    have hmod : ((p % q : ℕ) : ℤ) + (q : ℤ) * ((p / q : ℕ) : ℤ) = (p : ℤ) := by
      exact_mod_cast Nat.mod_add_div p q
    have hm := dvd_mul_of_dvd_left hdq ((p / q : ℕ) : ℤ)
    have ha := dvd_sub hv hm
    convert ha using 1; omega

/-- Exact separation of the unit-residue outer prime mass. -/
theorem ternary_prime_residue_decomposition {q : ℕ} (hq : 0 < q) (N : ℕ) (H : ℝ) :
    (∑ p ∈ oddOuterPrimes H, if Nat.Coprime p q then
      (Real.log (p : ℝ) : ℂ) * ramanujan q ((N : ℤ) - p) else 0) =
    ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
      ∑ p ∈ oddOuterPrimes H, if p % q = b then
        (Real.log (p : ℝ) : ℂ) * ramanujan q ((N : ℤ) - b) else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hc : p.Coprime q
  · have hmem : p % q ∈ (Finset.range q).filter (fun b => Nat.Coprime b q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p hq),
        (ZMod.coprime_mod_iff_coprime p q).mpr hc⟩
    rw [ite_eq_left hc, Finset.sum_eq_single (p % q)]
    · rw [ite_eq_left rfl, ramanujan_reflect_mod hq]
    · intro b _ hne
      rw [ite_eq_right (Ne.symm hne)]
    · intro hn
      exact (hn hmem).elim
  · rw [ite_eq_right hc]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    rw [ite_eq_right]
    intro he
    apply hc
    apply (ZMod.coprime_mod_iff_coprime p q).mp
    rw [he]
    exact (Finset.mem_filter.mp hb).2

/-! ## External analytic statements

These are propositions about the actual prime sums, characters, and zeros.
A value of an interface is a collection of hypotheses. The module provides
no blanket instance and does not infer a Goldbach asymptotic from a field
whose type already asserts that asymptotic.
-/

/-- The unweighted Dirichlet-character prefix, with prime powers. -/
def characterPrefix {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)

/-- Principal-character indicator in the coefficient field. -/
def principalIndicator {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact if χ = 1 then 1 else 0

/-- The damped character series on the circle. -/
def dampedCharacterSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (X β : ℝ) : ℂ :=
  ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) *
    (Real.exp (-(n : ℝ) / X) : ℂ) * e (β * (n : ℝ))

/-- Nontrivial zeros, counted with the local analytic order of vanishing. -/
def nontrivialZeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Set ℂ :=
  {ρ | 0 < ρ.re ∧ ρ.re < 1 ∧ χ.LFunction ρ = 0}

def zeroRoom {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ T : ℝ) : Set ℂ :=
  nontrivialZeros χ ∩ {ρ | σ ≤ ρ.re ∧ |ρ.im| ≤ T}

def zeroCount {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ T : ℝ) : ℝ :=
  ∑' ρ : zeroRoom χ σ T, (analyticOrderNatAt χ.LFunction (ρ : ℂ) : ℝ)

def mellinAt (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ), f x * (x : ℂ) ^ (z - 1)

def trivialZero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (j : ℕ) : ℂ := by
  classical
  exact if χ = 1 then -(2 * ((j : ℂ) + 1))
    else if χ (-1 : ZMod q) = 1 then -(2 * (j : ℂ)) else -(2 * (j : ℂ) + 1)

/-- Primitive-character explicit formula against smooth tests supported strictly above one. -/
structure SmoothedExplicitFormula : Prop where
  formula : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ f : ℝ → ℂ, ContDiff ℝ ⊤ f → HasCompactSupport f →
      Function.support f ⊆ Set.Ioi (1 : ℝ) →
      Summable (fun ρ : nontrivialZeros χ =>
        (analyticOrderNatAt χ.LFunction (ρ : ℂ) : ℂ) * mellinAt f ρ) ∧
      Summable (fun j : ℕ => mellinAt f (trivialZero χ j)) ∧
      (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) * f (n : ℝ)) =
        principalIndicator χ * mellinAt f 1 -
        (∑' ρ : nontrivialZeros χ,
          (analyticOrderNatAt χ.LFunction (ρ : ℂ) : ℂ) * mellinAt f ρ) -
        (∑' j : ℕ, mellinAt f (trivialZero χ j))

/-- Truncated Perron formula with a uniform choice of good height and a prefix
constant. The constant cancels when two prefix values are subtracted. -/
structure TruncatedExplicitFormula : Prop where
  estimate : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ k : ℕ,
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ),
      χ.IsPrimitive → 2 ≤ T →
      ∃ U : ℝ, T ≤ U ∧ U ≤ 2 * T ∧
        (∀ ρ ∈ nontrivialZeros χ, c / Real.log (2 * (q : ℝ) * T) ≤ abs (abs ρ.im - U)) ∧
        ∃ K : ℂ, ∀ y : ℝ, 2 ≤ y →
          ‖characterPrefix χ y - principalIndicator χ * (y : ℂ) +
            (∑' ρ : zeroRoom χ 0 U,
              (analyticOrderNatAt χ.LFunction (ρ : ℂ) : ℂ) *
                (((y : ℂ) ^ (ρ : ℂ)) - 1) / (ρ : ℂ)) - K‖ ≤
            C * (y / T + 1) * (Real.log (2 * (q : ℝ) * y * T)) ^ k

/-- The LP character mean square on its guarded Farey range. -/
structure LPCharacterMeanSquare : Prop where
  bound : DirichletGRH → ∃ C : ℝ, 0 < C ∧
    ∀ (X R : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      2 ≤ X → (q : ℝ) ≤ R → R ≤ X →
      let t := 1 / ((q : ℝ) * R)
      (∫ β in -t..t,
        ‖dampedCharacterSum χ X β -
          principalIndicator χ / ((X⁻¹ : ℝ) - (2 * Real.pi * β : ℝ) * Complex.I)‖ ^ 2)
        ≤ C * X * (Real.log X) ^ 2 * t

/-- Principal and nonprincipal Selberg integrals with their different length guards. -/
structure CharacterSelbergInputs : Prop where
  principal : DirichletGRH → ∃ C : ℝ, 0 < C ∧
    ∀ X s : ℝ, 1 ≤ s → s ≤ X →
      (∫ x in (0 : ℝ)..X,
        ‖characterPrefix (1 : DirichletCharacter ℂ 1) (x + s) -
          characterPrefix (1 : DirichletCharacter ℂ 1) x - (s : ℂ)‖ ^ 2)
        ≤ C * s * X * (Real.log (2 * X / s)) ^ 2
  nonprincipal : DirichletGRH → ∃ C : ℝ, 0 < C ∧
    ∀ (X s : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → 1 ≤ X → 0 ≤ s → s ≤ X →
      (∫ x in (0 : ℝ)..X, ‖characterPrefix χ (x + s) - characterPrefix χ x‖ ^ 2)
        ≤ C * (s + 1) * X * (Real.log (3 * (q : ℝ) * X / (s + 1))) ^ 2

/-- A prime count in a prescribed real interval and reduced residue class. -/
def primesInClass (q a : ℕ) (x y : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊x + y⌋₊ + 1)).filter
    fun p => p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + y ∧ p % q = a % q

structure BrunTitchmarshInput : Prop where
  bound : ∀ (q a : ℕ) (x y : ℝ), 0 < q → Nat.Coprime a q → 0 ≤ x → (q : ℝ) < y →
    ((primesInClass q a x y).card : ℝ) ≤ (2 * y) / ((q.totient : ℝ) * Real.log (y / q))

structure SiegelWalfiszInput : Prop where
  bound : ∀ A B : ℝ, 0 < A → 0 < B → ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
    ∀ (X : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      X₀ ≤ X → (q : ℝ) ≤ (Real.log X) ^ B →
      ‖characterPrefix χ X - principalIndicator χ * (X : ℂ)‖ ≤ C * X / (Real.log X) ^ A

structure GRHPrefixInput : Prop where
  bound : DirichletGRH → ∃ C : ℝ, 0 < C ∧
    ∀ (X : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 2 ≤ X →
      ‖characterPrefix χ X - principalIndicator χ * (X : ℂ)‖ ≤
        C * Real.sqrt X * (Real.log (2 * (q : ℝ) * X)) ^ 2

def vonMangoldtSum (X α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * e (α * (n : ℝ))

structure VaughanInput : Prop where
  bound : ∃ C : ℝ, 0 < C ∧
    ∀ (X α : ℝ) (a : ℤ) (q : ℕ), 2 ≤ X → 0 < q → Nat.Coprime a.natAbs q →
      |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
      ‖vonMangoldtSum X α‖ ≤ C *
        (X / Real.sqrt q + X ^ (4 / 5 : ℝ) + Real.sqrt (X * q)) * (Real.log (2 * X)) ^ 4

/-- The fixed-conductor CGL density estimate, the near-one Jutila replacement,
and the zero-free widths needed to use them in separate ranges. -/
structure ClassicalZeroInputs : Prop where
  finiteZeros : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ σ T : ℝ, 0 < σ → 0 ≤ T → (zeroRoom χ σ T).Finite
  chenGuptaLi : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ T : ℝ),
      χ.IsPrimitive → 1 / 2 < σ → σ ≤ 1 → 2 ≤ T →
      zeroCount χ σ T ≤ C * ((q : ℝ) * T) ^ ε *
        ((((q : ℝ) ^ (7 / 3 : ℝ)) * T ^ 2) ^ (1 - σ) +
          ((q : ℝ) * T) ^ ((30 / 13 : ℝ) * (1 - σ)))
  jutila : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ T : ℝ),
      χ.IsPrimitive → 4 / 5 < σ → σ < 1 → 2 ≤ T →
      zeroCount χ σ T ≤ C * ((q : ℝ) ^ 2 * (T + 2)) ^ ((2 + ε) * (1 - σ))
  vinogradovKorobov : ∃ c : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ),
      χ.IsPrimitive → ρ ∈ nontrivialZeros χ → 10 ≤ |ρ.im| →
      c / (Real.log (2 * q) +
        (Real.log (3 + |ρ.im|)) ^ (2 / 3 : ℝ) *
          (Real.log (Real.log (10 + |ρ.im|))) ^ (1 / 3 : ℝ)) ≤ 1 - ρ.re
  boundedHeight : ∃ c : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ),
      χ.IsPrimitive → ρ ∈ nontrivialZeros χ → |ρ.im| < 10 → ρ.im ≠ 0 →
      c / Real.log (2 * q) ≤ 1 - ρ.re
  siegel : ∀ ν : ℝ, 0 < ν → ∃ c : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ),
      χ.IsPrimitive → ρ ∈ nontrivialZeros χ → ρ.im = 0 →
      c / (q : ℝ) ^ ν ≤ 1 - ρ.re

/-- Additive large sieve on a consecutive integer block with Farey frequencies. -/
structure AdditiveLargeSieveInput : Prop where
  bound : ∃ C : ℝ, 0 < C ∧ ∀ (M N Q : ℕ) (a : ℕ → ℂ),
    (∑ q ∈ Finset.Icc 1 Q, ∑ b ∈ coprimeClasses q,
      ‖∑ n ∈ Finset.Ioc M (M + N), a n * e ((n : ℝ) * b / q)‖ ^ 2) ≤
      C * ((N : ℝ) + (Q : ℝ) ^ 2) * (∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2)

theorem additive_large_sieve_input : AdditiveLargeSieveInput :=
  ⟨⟨50, by norm_num, FareyGoldbach.additive_large_sieve⟩⟩


end

private theorem inv_totient_sq_finite_tail {K : ℕ} (hK : 1 ≤ K) (Z : ℕ) :
    (∑ q ∈ Finset.Icc K Z, 1 / ((q.totient : ℝ)^2)) ≤ 4 * Real.exp 4 / (K : ℝ) := by
  let J := Z + 1
  let B (j : ℕ) : Finset ℕ := (Finset.Icc K Z).filter fun q =>
    2^j*K ≤ q ∧ q < 2^(j+1)*K
  have hcover : Finset.Icc K Z ⊆ (Finset.range J).biUnion B := by
    intro q hq
    have hKq := (Finset.mem_Icc.mp hq).1
    have hqZ := (Finset.mem_Icc.mp hq).2
    let j := Nat.log 2 (q / K)
    have hdiv : 1 ≤ q / K := (Nat.le_div_iff_mul_le hK).mpr (by omega)
    have hjl : 2^j ≤ q / K := Nat.pow_log_le_self 2 (by omega)
    have hjr : q / K < 2^(j+1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hqj : 2^j ≤ q := hjl.trans (Nat.div_le_self _ _)
    have hjJ : j < J := by
      have hs : j < 2^j := Nat.lt_two_pow_self
      omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjJ, Finset.mem_filter.mpr
      ⟨hq, (Nat.le_div_iff_mul_le hK).mp hjl, (Nat.div_lt_iff_lt_mul hK).mp hjr⟩⟩
  have hblock (j : ℕ) :
      (∑ q ∈ B j, 1 / ((q.totient : ℝ)^2)) ≤
        2 * Real.exp 4 / (K : ℝ) * ((1 / 2 : ℝ)^j) := by
    let T := 2^j*K
    let U := 2^(j+1)*K
    have hs : B j ⊆ Finset.Icc 1 U := by
      intro q hq
      have hh := Finset.mem_filter.mp hq
      exact Finset.mem_Icc.mpr
        ⟨hK.trans (Finset.mem_Icc.mp hh.1).1, hh.2.2.le⟩
    have hterm (q : ℕ) (hq : q ∈ B j) :
        (1 : ℝ) / (q.totient : ℝ)^2 ≤
          ((q : ℝ) / (q.totient : ℝ))^2 / (T : ℝ)^2 := by
      have hqpos : 0 < q := (Finset.mem_Icc.mp (hs hq)).1
      have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hqpos)
      have hTpos : 0 < (T : ℝ) := by dsimp [T]; positivity
      have hTq : (T : ℝ) ≤ q := by exact_mod_cast (Finset.mem_filter.mp hq).2.1
      rw [div_pow, div_div]
      apply (le_div_iff₀ (by positivity)).2
      calc (1 / (q.totient : ℝ)^2) * ((q.totient : ℝ)^2 * (T : ℝ)^2) =
            (T : ℝ)^2 := by field_simp
        _ ≤ (q : ℝ)^2 := pow_le_pow_left₀ hTpos.le hTq _
    calc
      _ ≤ ∑ q ∈ B j, ((q : ℝ) / (q.totient : ℝ))^2 / (T : ℝ)^2 :=
        Finset.sum_le_sum hterm
      _ ≤ ∑ q ∈ Finset.Icc 1 U, ((q : ℝ) / (q.totient : ℝ))^2 / (T : ℝ)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by positivity)
      _ ≤ (Real.exp 4 * (U : ℝ)) / (T : ℝ)^2 := by
        rw [← Finset.sum_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        simpa only [show (2 : ℝ)^2 = 4 by norm_num] using FareyGoldbach.sum_div_totient_pow_le 2 U
      _ = 2 * Real.exp 4 / (K : ℝ) * ((1 / 2 : ℝ)^j) := by
        dsimp [U,T]
        push_cast
        rw [pow_succ (2 : ℝ), div_pow, one_pow]
        field_simp
  have hgeom : ∑ j ∈ Finset.range J, ((1 / 2 : ℝ)^j) ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hx : (0 : ℝ) ≤ (1 / 2 : ℝ)^J := by positivity
    norm_num
    linarith
  calc
    _ ≤ ∑ q ∈ (Finset.range J).biUnion B, 1 / ((q.totient : ℝ)^2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ ↦ by positivity)
    _ ≤ ∑ j ∈ Finset.range J, ∑ q ∈ B j, 1 / ((q.totient : ℝ)^2) :=
      FareyGoldbach.sum_biUnion_le_sum (Finset.range J) B (fun _ ↦ by positivity)
    _ ≤ ∑ j ∈ Finset.range J, 2 * Real.exp 4 / (K : ℝ) * ((1 / 2 : ℝ)^j) :=
      Finset.sum_le_sum (fun j _ ↦ hblock j)
    _ = 2 * Real.exp 4 / (K : ℝ) * ∑ j ∈ Finset.range J, ((1 / 2 : ℝ)^j) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * Real.exp 4 / (K : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 4 * Real.exp 4 / (K : ℝ) := by ring


private theorem finite_series_tail_majorant {N : ℕ} (hN : 1 ≤ N) (Q Z : ℕ) :
    (∑ q ∈ Finset.Icc (Q + 1) Z, ‖seriesTerm q N‖) ≤
        ∑ d ∈ N.divisors, 1 / (d.totient : ℝ) *
          (∑ k ∈ Finset.Icc (Q/d+1) Z, 1 / ((k.totient : ℝ)^2)) := by
  classical
  let S := (Finset.Icc (Q + 1) Z).filter Squarefree
  let P := N.divisors.sigma (fun d ↦ Finset.Icc (Q/d+1) Z)
  let f (q : ℕ) : Σ _d : ℕ, ℕ := ⟨q.gcd N, q/(q.gcd N)⟩
  let g (i : Σ _d : ℕ, ℕ) : ℝ := 1 / (i.1.totient : ℝ) * (1 / ((i.2.totient : ℝ)^2))
  have hfS : S.image f ⊆ P := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    have hQ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hZ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
    have hgpos : 0 < q.gcd N := Nat.gcd_pos_of_pos_left N (by omega)
    have hprod : (q / q.gcd N) * (q.gcd N) = q :=
      Nat.div_mul_cancel (Nat.gcd_dvd_left q N)
    apply Finset.mem_sigma.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q N, by omega⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hgpos).mpr (by rwa [hprod]))
    · exact (Nat.div_le_self _ _).trans hZ
  have hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b := by
    intro a _ b _ hab
    have h := congrArg (fun y : Σ _ : ℕ, ℕ ↦ y.2*y.1) hab
    simpa [f, Nat.div_mul_cancel (Nat.gcd_dvd_left a N),
      Nat.div_mul_cancel (Nat.gcd_dvd_left b N)] using h
  have hdrop : (∑ q ∈ S, ‖seriesTerm q N‖) =
      ∑ q ∈ Finset.Icc (Q + 1) Z, ‖seriesTerm q N‖ := by
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun q hq hn ↦ ?_)
    have hn' : ¬Squarefree q := fun h ↦ hn (Finset.mem_filter.mpr ⟨hq,h⟩)
    simp [seriesTerm, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn']
  rw [← hdrop]
  calc
    _ = ∑ q ∈ S, g (f q) := by
      apply Finset.sum_congr rfl
      intro q hq
      have hq' : 0 < q := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega
      rw [seriesTerm, ramanujan_cast_nat, MidscaleLocalizedParity.singular_tail_summand hq'
        (Finset.mem_filter.mp hq).2]
      simp [g, f, div_eq_mul_inv]
    _ = ∑ i ∈ S.image f, g i := (Finset.sum_image hinj).symm
    _ ≤ ∑ i ∈ P, g i := Finset.sum_le_sum_of_subset_of_nonneg hfS (fun _ _ _ ↦ by
      dsimp [g]
      positivity)
    _ = _ := by
      change (∑ i ∈ N.divisors.sigma (fun d ↦ Finset.Icc (Q/d+1) Z), g i) = _
      rw [Finset.sum_sigma]
      simp only [g, Finset.mul_sum]



noncomputable def seriesCut (Q N : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, (seriesTerm q N).re


private theorem sum_range_shift_pos {a : ℕ} (ha : 1 ≤ a) (b : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range b, f (j+a)) = ∑ j ∈ Finset.Icc a (a+b-1), f j := by
  refine Finset.sum_bij (fun j _ ↦ j + a) ?_ ?_ ?_ ?_
  · intro j hj
    have hjb := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro x _ y _ h
    omega
  · intro j hj
    obtain ⟨ha', hb'⟩ := Finset.mem_Icc.mp hj
    exact ⟨j-a, Finset.mem_range.mpr (by omega), by omega⟩
  · intros
    rfl

private theorem tail_weight_bound (Q : ℕ) (hQ : 1 ≤ Q) {d : ℕ} (hd : 1 ≤ d) :
    (1 : ℝ) / ((Q/d+1 : ℕ) : ℝ) ≤ min 1 ((d : ℝ)/(Q : ℝ)) := by
  have hden : (1 : ℝ) ≤ ((Q/d+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (Q/d)
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd
  have hQp : (0 : ℝ) < Q := by exact_mod_cast hQ
  refine le_min ?_ ?_
  · exact div_le_one_of_le₀ hden (by linarith)
  · have hNat : Q ≤ d * (Q/d+1) := by
      have h := (Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_self (Q/d))
      rw [mul_comm]
      exact h.le
    have hReal : (Q : ℝ) ≤ d * ((Q/d+1 : ℕ) : ℝ) := by exact_mod_cast hNat
    exact (div_le_div_iff₀ (by linarith) hQp).2 (by simpa using hReal)


private theorem absolute_series_tail_divisor_majorant {N Q : ℕ} (hN : 1 ≤ N) (hQ : 1 ≤ Q) :
    (∑' j : ℕ, ‖seriesTerm (j + (Q+1)) N‖) ≤
      4 * Real.exp 4 * ∑ d ∈ N.divisors,
        (1 / (d.totient : ℝ)) * min 1 ((d : ℝ)/(Q : ℝ)) := by
  apply Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _)
  intro k
  rw [sum_range_shift_pos (show 1 ≤ Q+1 by omega) k (fun q ↦ ‖seriesTerm q N‖)]
  apply (finite_series_tail_majorant hN Q ((Q+1)+k-1)).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  have dpos : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hN
  calc
    _ ≤ 1 / (d.totient : ℝ) * (4 * Real.exp 4 / ((Q/d+1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (inv_totient_sq_finite_tail (Nat.succ_le_succ (Nat.zero_le (Q/d))) _) (by positivity)
    _ = 4 * Real.exp 4 * (1 / (d.totient : ℝ)) * (1 / ((Q/d+1 : ℕ) : ℝ)) := by ring
    _ ≤ 4 * Real.exp 4 * (1 / (d.totient : ℝ)) * min 1 ((d : ℝ)/(Q : ℝ)) :=
      mul_le_mul_of_nonneg_left (tail_weight_bound Q hQ dpos) (by positivity)
    _ = _ := by ring


private theorem series_tail_divisor_majorant {N Q : ℕ} (hN : 1 ≤ N) (hQ : 1 ≤ Q) :
    |seriesFull N - seriesCut Q N| ≤
      4 * Real.exp 4 * ∑ d ∈ N.divisors,
        (1 / (d.totient : ℝ)) * min 1 ((d : ℝ)/(Q : ℝ)) := by
  let f (q : ℕ) := (seriesTerm q N).re
  have hf := series_summable_real hN
  have hsplit := hf.sum_add_tsum_nat_add (Q+1)
  have hpre : (∑ i ∈ Finset.range (Q+1), f i) = seriesCut Q N := by
    have hz : (0 : ℕ) ∈ Finset.range (Q+1) := Finset.mem_range.mpr (by omega)
    have h := Finset.add_sum_erase (Finset.range (Q+1)) f hz
    have hset : (Finset.range (Q+1)).erase 0 = Finset.Icc 1 Q := by
      ext q
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
      omega
    have h0 : f 0 = 0 := by simp [f, seriesTerm]
    rw [h0, zero_add, hset] at h
    exact h.symm
  rw [hpre] at hsplit
  have hdif : seriesFull N - seriesCut Q N = ∑' i : ℕ, f (i+ (Q+1)) := by
    change (∑' i : ℕ, f i) - seriesCut Q N = _
    linarith only [hsplit]
  rcases series_abs_summable hN with hnorm0
  have hnorm := (summable_nat_add_iff (Q+1)).2 hnorm0
  have habs : Summable (fun i : ℕ ↦ ‖f (i+(Q+1))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ Complex.abs_re_le_norm _) hnorm
  rw [hdif, ← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm habs).trans
  exact (habs.tsum_le_tsum (fun _ ↦ Complex.abs_re_le_norm _) hnorm).trans
    (absolute_series_tail_divisor_majorant hN hQ)
private theorem multiples_in_window {S : Finset ℕ} {U H : ℝ} (hH : 0 ≤ H)
    (hwin : ∀ n ∈ S, U ≤ (n : ℝ) ∧ (n : ℝ) ≤ U + H) {d : ℕ} (hd : 1 ≤ d) :
    (((S.filter fun n ↦ d ∣ n).card : ℕ) : ℝ) ≤ H / d + 1 := by
  let A := S.filter fun n ↦ d ∣ n
  let B := A.image fun n ↦ n/d
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hwindow (j : ℕ) (hj : j ∈ B) : U ≤ j * (d : ℝ) ∧ j * (d : ℝ) ≤ U+H := by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hn, hdn⟩ := Finset.mem_filter.mp hn
    have hmul : ((n/d : ℕ) : ℝ) * (d : ℝ) = (n : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdn
    simpa only [hmul] using hwin n hn
  have hcard : B.card = A.card := by
    apply Finset.card_image_of_injOn
    intro n hn m hm hh
    have hdn := (Finset.mem_filter.mp (show n ∈ A from hn)).2
    have hdm := (Finset.mem_filter.mp (show m ∈ A from hm)).2
    have h := congrArg (fun x : ℕ ↦ x*d) hh
    simpa only [Nat.div_mul_cancel hdn, Nat.div_mul_cancel hdm] using h
  change (A.card : ℝ) ≤ _
  rw [← hcard]
  by_cases hB : B.Nonempty
  · let a := B.min' hB
    let b := B.max' hB
    have ha : a ∈ B := Finset.min'_mem _ _
    have hb : b ∈ B := Finset.max'_mem _ _
    have hab : a ≤ b := Finset.min'_le B _ hb
    have hsub : B ⊆ Finset.Icc a b := fun j hj ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le B j hj, Finset.le_max' B j hj⟩
    have hnat : B.card ≤ b+1-a := by simpa only [Nat.card_Icc] using Finset.card_le_card hsub
    have hh : (B.card : ℝ) ≤ (b : ℝ)+1-(a : ℝ) := by
      have h' := (Nat.cast_le (α := ℝ)).2 hnat
      rw [Nat.cast_sub (hab.trans (Nat.le_succ b)), Nat.cast_succ] at h'
      exact h'
    have ham := (hwindow a ha).1
    have hbm := (hwindow b hb).2
    have habR : (b : ℝ)-(a : ℝ) ≤ H/d := by
      apply (le_div_iff₀ hdpos).2
      linarith only [ham,hbm,show ((b:ℝ)-(a:ℝ))*(d:ℝ) = (b:ℝ)*d-(a:ℝ)*d by ring]
    linarith only [hh, habR]
  · have hz : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    simp only [hz, Finset.card_empty, Nat.cast_zero]
    positivity

private noncomputable def totientLogConst : ℝ := 8*Real.exp 4 + 8*Real.exp 16

private theorem inv_totient_log_sum {B : ℕ} (hB : 1 ≤ B) :
    (∑ d ∈ Finset.Icc 1 B, (1 : ℝ)/(d.totient : ℝ)) ≤
      totientLogConst * Real.log (2*(B:ℝ)) := by
  have ht := FareyGoldbach.sum_div_totient_sq_of_totient_le B B hB
  have hf : (Finset.Icc 1 B).filter (fun q => q.totient ≤ B) = Finset.Icc 1 B :=
    Finset.filter_true_of_mem fun q hq ↦ (Nat.totient_le q).trans (Finset.mem_Icc.mp hq).2
  rw [hf] at ht
  apply le_trans (Finset.sum_le_sum fun d hd ↦ ?_) ht
  have hφ : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Finset.mem_Icc.mp hd).1
  have hle : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  apply (le_div_iff₀ (sq_pos_of_pos hφ)).2
  calc (1 / (d.totient : ℝ)) * (d.totient : ℝ)^2 = (d.totient : ℝ) := by field_simp
    _ ≤ _ := hle

private noncomputable def divisorWeight (Q d : ℕ) : ℝ :=
    (1/(d.totient : ℝ)) * min 1 ((d : ℝ)/(Q : ℝ))

private theorem divisor_weight_nonneg (Q d : ℕ) : 0 ≤ divisorWeight Q d := by
  unfold divisorWeight
  positivity

private theorem weighted_totient_log_sum {B Q : ℕ} (hB : 1 ≤ B) :
    (∑ d ∈ Finset.Icc 1 B, divisorWeight Q d) ≤ totientLogConst * Real.log (2*(B:ℝ)) := by
  apply le_trans (Finset.sum_le_sum fun d _ ↦ ?_) (inv_totient_log_sum hB)
  unfold divisorWeight
  calc _ ≤ (1 / (d.totient : ℝ))*1 := mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)
    _ = _ := mul_one _

private theorem weighted_totient_over_index_sum {B Q : ℕ} (hQ : 1 ≤ Q) :
    (∑ d ∈ Finset.Icc 1 B, divisorWeight Q d / (d : ℝ)) ≤
      (totientLogConst + 8*Real.exp 4) * Real.log (2*(Q:ℝ))/Q := by
  classical
  let A := Finset.Icc 1 B
  have hQp : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hlo : (∑ d ∈ A.filter (fun d ↦ d ≤ Q), divisorWeight Q d / (d : ℝ)) ≤
      totientLogConst * Real.log (2*(Q:ℝ))/Q := by
    have hs : A.filter (fun d ↦ d ≤ Q) ⊆ Finset.Icc 1 Q :=
      fun d hd ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1,
        (Finset.mem_filter.mp hd).2⟩
    calc
      _ ≤ ∑ d ∈ A.filter (fun d ↦ d ≤ Q), (1/(d.totient : ℝ))/(Q : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        have hdp : 0 < (d : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        unfold divisorWeight
        apply (div_le_div_iff₀ hdp hQp).2
        calc (1/(d.totient : ℝ) * min 1 ((d : ℝ)/Q)) * Q
            ≤ (1/(d.totient : ℝ) * ((d : ℝ)/Q)) * Q :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right ..)
                (by positivity)) hQp.le
          _ = _ := by field_simp
      _ ≤ ∑ d ∈ Finset.Icc 1 Q, (1/(d.totient : ℝ))/(Q : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by positivity)
      _ ≤ _ := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right (inv_totient_log_sum hQ) hQp.le
  have hhi : (∑ d ∈ A.filter (fun d ↦ ¬d ≤ Q), divisorWeight Q d / (d : ℝ)) ≤
      4 * Real.exp 4 / (Q : ℝ) := by
    have hf : A.filter (fun d ↦ ¬d ≤ Q) = Finset.Icc (Q+1) B := by
      ext d
      simp only [A, Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hf]
    calc
      _ ≤ ∑ d ∈ Finset.Icc (Q+1) B, 1 / ((d.totient : ℝ)^2) := by
        apply Finset.sum_le_sum
        intro d hd
        have hdp : 0 < (d : ℝ) := by
          exact_mod_cast (show 0 < d by have := (Finset.mem_Icc.mp hd).1; omega)
        have hφp : 0 < (d.totient : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr (show 0 < d by have := (Finset.mem_Icc.mp hd).1; omega)
        have hre : (d.totient : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
        calc
          _ ≤ ((1/(d.totient : ℝ))*1) / (d : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)) hdp.le
          _ ≤ _ := by
            rw [mul_one, div_div]
            apply one_div_le_one_div_of_le (by positivity)
            rw [pow_two]
            exact mul_le_mul_of_nonneg_left hre hφp.le
      _ ≤ 4 * Real.exp 4 / ((Q+1 : ℕ) : ℝ) :=
        inv_totient_sq_finite_tail (show 1 ≤ Q+1 by omega) B
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by positivity) hQp
        exact_mod_cast Nat.le_succ Q
  have hlog : (1 : ℝ)/2 ≤ Real.log (2*(Q:ℝ)) := by
    apply le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos ?_)
    have h1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
    linarith only [h1]
  rw [← Finset.sum_filter_add_sum_filter_not A (fun d ↦ d ≤ Q)]
  have hh : 4*Real.exp 4 / (Q:ℝ) ≤ (8*Real.exp 4 * Real.log (2*(Q:ℝ)))/Q := by
    apply div_le_div_of_nonneg_right _ hQp.le
    have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 8*Real.exp 4 by positivity)
    linarith only [this]
  calc _ ≤ _ := add_le_add hlo hhi
    _ ≤ (totientLogConst * Real.log (2*(Q:ℝ)))/Q
        + (8*Real.exp 4 * Real.log (2*(Q:ℝ)))/Q := add_le_add le_rfl hh
    _ = _ := by ring


theorem series_window_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) (X U H : ℝ) (Q : ℕ),
      2 ≤ X → X ≤ U → U + H ≤ 2*X → 0 ≤ H → 1 ≤ Q →
      (∀ n ∈ S, U ≤ (n : ℝ) ∧ (n : ℝ) ≤ U + H) →
      (∑ n ∈ S, ∑' j : ℕ, ‖seriesTerm (j + (Q+1)) n‖) ≤
         C*(H*Real.log (2*(Q:ℝ))/(Q:ℝ) + Real.log X) := by
  classical
  let A := 4*Real.exp 4
  let D := totientLogConst
  have hAp : 0 < A := by dsimp [A]; positivity
  have hDp : 0 < D := by dsimp [D,totientLogConst]; positivity
  refine ⟨A*(4*D + 8*Real.exp 4), by positivity, ?_⟩
  intro S X U H Q hX hXU hUH hH hQ hwin
  let B := ⌊2*X⌋₊
  let V := Finset.Icc 1 B
  have hB : 1 ≤ B := Nat.le_floor (by norm_num; linarith)
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hn (n : ℕ) (hnS : n ∈ S) : 1 ≤ n := by
    have h1 := hwin n hnS
    have hp : (0 : ℝ) < n := by linarith
    exact Nat.cast_pos.mp hp
  have hd (n : ℕ) (hnS : n ∈ S) :
      n.divisors = V.filter (fun d ↦ d ∣ n) := by
    ext d
    simp only [V, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h, _⟩
      have hdle : d ≤ n := Nat.le_of_dvd (hn n hnS) h
      have hnB : n ≤ B := Nat.le_floor ((hwin n hnS).2.trans hUH)
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (hn n hnS), hdle.trans hnB⟩, h⟩
    · rintro ⟨_, hdvd⟩
      exact ⟨hdvd, by have := hn n hnS; omega⟩
  have hswap :
      (∑ n ∈ S, ∑ d ∈ n.divisors, divisorWeight Q d) =
      ∑ d ∈ V, ((S.filter (fun n ↦ d ∣ n)).card : ℝ) * divisorWeight Q d := by
    have h1 : (∑ n ∈ S, ∑ d ∈ n.divisors, divisorWeight Q d) =
        ∑ n ∈ S, ∑ d ∈ V, if d ∣ n then divisorWeight Q d else 0 := by
      apply Finset.sum_congr rfl
      intro n hn'
      rw [hd n hn', Finset.sum_filter]
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hscale :
      ∑ d ∈ V, (H / (d : ℝ) + 1) * divisorWeight Q d =
        H * (∑ d ∈ V, divisorWeight Q d / (d : ℝ)) + ∑ d ∈ V, divisorWeight Q d := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hlogB : Real.log (2*(B:ℝ)) ≤ 3*Real.log X := by
    have hBcast : (B : ℝ) ≤ 2*X := Nat.floor_le (by linarith)
    have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
    have hlog2 : Real.log 2 ≤ Real.log X := Real.log_le_log two_pos hX
    calc
      _ ≤ Real.log (4*X) := Real.log_le_log (by positivity) (by linarith)
      _ = 2*Real.log 2 + Real.log X := by
        rw [Real.log_mul (by norm_num) (by linarith : X ≠ 0),
          show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
        norm_num
      _ ≤ _ := by linarith
  have hHpos : 0 ≤ H*Real.log (2*(Q:ℝ))/(Q:ℝ) := by
    have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    exact div_nonneg (mul_nonneg hH (Real.log_nonneg (by linarith))) (by positivity)
  calc
    _ ≤ ∑ n ∈ S, A * ∑ d ∈ n.divisors, divisorWeight Q d :=
      Finset.sum_le_sum fun n hnS ↦ absolute_series_tail_divisor_majorant (hn n hnS) hQ
    _ = A * ∑ d ∈ V, ((S.filter (fun n ↦ d ∣ n)).card : ℝ) * divisorWeight Q d := by
      rw [← Finset.mul_sum, hswap]
    _ ≤ A * ∑ d ∈ V, (H / (d : ℝ) + 1) * divisorWeight Q d := by
      apply mul_le_mul_of_nonneg_left _ hAp.le
      apply Finset.sum_le_sum
      intro d hd'
      exact mul_le_mul_of_nonneg_right
        (multiples_in_window hH hwin (Finset.mem_Icc.mp hd').1) (divisor_weight_nonneg Q d)
    _ ≤ A * ((D+8*Real.exp 4) * (H*Real.log (2*(Q:ℝ))/Q) + 3*D*Real.log X) := by
      rw [hscale]
      apply mul_le_mul_of_nonneg_left _ hAp.le
      have h1 := mul_le_mul_of_nonneg_left (weighted_totient_over_index_sum (B := B) hQ) hH
      have h2 := (weighted_totient_log_sum (Q := Q) hB).trans
        (mul_le_mul_of_nonneg_left hlogB hDp.le)
      linarith only [h1,h2,show H*((D+8*Real.exp 4)*Real.log (2*(Q:ℝ))/Q) =
        (D+8*Real.exp 4)*(H*Real.log (2*(Q:ℝ))/Q) by ring,
        show D*(3*Real.log X) = 3*D*Real.log X by ring]
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_right (show D+8*Real.exp 4 ≤ 4*D+8*Real.exp 4 by linarith) hHpos
      have h2 := mul_le_mul_of_nonneg_right (show 3*D ≤ 4*D+8*Real.exp 4 by
        linarith only [hDp, Real.exp_pos (4:ℝ)]) hlogX.le
      exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hAp.le).trans_eq (by ring)

private theorem decreasing_weight_prefix (a w : ℕ → ℝ) (B : ℕ) (C : ℝ)
    (ha : ∀ k : ℕ, ∑ i ∈ Finset.range k, a i ≤ C * k)
    (hw : Antitone w) (hw₀ : ∀ i, 0 ≤ w i) :
    (∑ i ∈ Finset.range B, w i * a i) ≤ C * ∑ i ∈ Finset.range B, w i := by
  have hconst (n : ℕ) : (∑ _i ∈ Finset.range n, C) = C * n := by
    simp [mul_comm]
  rw [Finset.mul_sum]
  simp_rw [mul_comm C (w _)]
  change (∑ i ∈ Finset.range B, w i • a i) ≤ ∑ i ∈ Finset.range B, w i • C
  rw [Finset.sum_range_by_parts (R := ℝ) (M := ℝ) w a,
    Finset.sum_range_by_parts (R := ℝ) (M := ℝ) w (fun _ ↦ C)]
  simp only [smul_eq_mul, hconst]
  apply sub_le_sub (mul_le_mul_of_nonneg_left (ha B) (hw₀ _))
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonpos_left (ha (i+1))
    (sub_nonpos.mpr (hw (Nat.le_succ i)))

private theorem inverse_sqrt_step (x : ℝ) (hx : 0 ≤ x) :
    1 / Real.sqrt (x+1) ≤ 2 * (Real.sqrt (x+1) - Real.sqrt x) := by
  have hy : 0 ≤ x+1 := by positivity
  have hyp : 0 < Real.sqrt (x+1) := Real.sqrt_pos.mpr (by positivity)
  have hle := Real.sqrt_le_sqrt (show x ≤ x+1 by linarith)
  have hn := sub_nonneg.mpr hle
  have he : (Real.sqrt (x+1) - Real.sqrt x) * (Real.sqrt (x+1) + Real.sqrt x) = 1 := by
    nlinarith only [Real.sq_sqrt hx, Real.sq_sqrt hy]
  apply (div_le_iff₀ hyp).2
  calc
    1 = (Real.sqrt (x+1) - Real.sqrt x) * (Real.sqrt (x+1) + Real.sqrt x) := he.symm
    _ ≤ (Real.sqrt (x+1) - Real.sqrt x) * (2 * Real.sqrt (x+1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hn
    _ = _ := by ring

private theorem inverse_cube_sqrt_step (x : ℝ) (hx : 0 < x) :
    1 / ((x+1)*Real.sqrt (x+1)) ≤ 2 * (1 / Real.sqrt x - 1 / Real.sqrt (x+1)) := by
  have hy : 0 < x+1 := by positivity
  have hsp := Real.sqrt_pos.mpr hx
  have htp := Real.sqrt_pos.mpr hy
  have hle := Real.sqrt_le_sqrt (show x ≤ x+1 by linarith)
  have hn := sub_nonneg.mpr hle
  have he : (Real.sqrt (x+1) - Real.sqrt x) * (Real.sqrt (x+1) + Real.sqrt x) = 1 := by
    nlinarith only [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
  have hdiff : 1 / Real.sqrt x - 1 / Real.sqrt (x+1) =
      (Real.sqrt (x+1) - Real.sqrt x) / (Real.sqrt x * Real.sqrt (x+1)) := by
    field_simp
  rw [hdiff, ← mul_div_assoc]
  apply (div_le_div_iff₀ (mul_pos hy htp) (mul_pos hsp htp)).2
  rw [one_mul, ← mul_assoc (2 * _) (x+1) _]
  apply mul_le_mul_of_nonneg_right _ htp.le
  have hm : Real.sqrt x * (Real.sqrt (x+1) + Real.sqrt x) ≤ 2 * (x+1) := by
    calc
      _ ≤ Real.sqrt (x+1) * (Real.sqrt (x+1) + Real.sqrt (x+1)) :=
        mul_le_mul hle (by linarith) (by positivity) htp.le
      _ = _ := by nlinarith only [Real.sq_sqrt hy.le]
  calc
    Real.sqrt x = Real.sqrt x *
        ((Real.sqrt (x+1) - Real.sqrt x) * (Real.sqrt (x+1) + Real.sqrt x)) := by rw [he, mul_one]
    _ = (Real.sqrt (x+1) - Real.sqrt x) *
        (Real.sqrt x * (Real.sqrt (x+1) + Real.sqrt x)) := by ring
    _ ≤ (Real.sqrt (x+1) - Real.sqrt x) * (2 * (x+1)) := mul_le_mul_of_nonneg_left hm hn
    _ = _ := by ring

private theorem sum_inverse_sqrt_le (B : ℕ) :
    (∑ i ∈ Finset.range B, 1 / Real.sqrt ((i : ℝ)+1)) ≤ 2 * Real.sqrt (B : ℝ) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith only [ih, inverse_sqrt_step (B : ℝ) (by positivity)]

private theorem sum_inverse_cube_sqrt_le {Q : ℕ} (hQ : 1 ≤ Q) (B : ℕ) :
    (∑ i ∈ Finset.range B, 1 / (((Q : ℝ)+i+1)*Real.sqrt ((Q : ℝ)+i+1))) ≤
      2 * (1 / Real.sqrt (Q : ℝ) - 1 / Real.sqrt ((Q : ℝ)+B)) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc]
    have hQp : 0 < (Q : ℝ) := by exact_mod_cast hQ
    linarith only [ih, inverse_cube_sqrt_step ((Q : ℝ)+(B : ℝ)) (by positivity)]



private theorem model_divisor_weight_sum (Q B : ℕ) (hQ : 1 ≤ Q) :
    (∑ i ∈ Finset.range B, min (1 / ((i : ℝ)+1)) (1 / (Q : ℝ)) /
      Real.sqrt ((i : ℝ)+1)) ≤ 4 / Real.sqrt (Q : ℝ) := by
  have hQp : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hlow (K : ℕ) (hK : K ≤ Q) :
      (∑ i ∈ Finset.range K, min (1 / ((i : ℝ)+1)) (1 / (Q : ℝ)) /
      Real.sqrt ((i : ℝ)+1)) ≤ 2 / Real.sqrt (Q : ℝ) := by
    calc
      _ ≤ ∑ i ∈ Finset.range K, (1 / (Q : ℝ)) * (1 / Real.sqrt ((i : ℝ)+1)) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [div_eq_mul_inv, one_mul] using
          (div_le_div_of_nonneg_right (min_le_right (1 / ((i : ℝ)+1)) (1 / (Q : ℝ)))
            (Real.sqrt_nonneg ((i : ℝ)+1)))
      _ ≤ (1 / (Q : ℝ)) * (2 * Real.sqrt (K : ℝ)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_inverse_sqrt_le K) (by positivity)
      _ ≤ (1 / (Q : ℝ)) * (2 * Real.sqrt (Q : ℝ)) := by
        gcongr
      _ = _ := by
        have hs := Real.sqrt_pos.mpr hQp
        field_simp
        nlinarith only [Real.sq_sqrt hQp.le]
  by_cases hB : B ≤ Q
  · exact (hlow B hB).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  · have he : B = Q + (B-Q) := by omega
    conv_lhs => rw [he, Finset.sum_range_add]
    have hh : (∑ i ∈ Finset.range (B-Q),
        min (1 / (((Q+i : ℕ) : ℝ)+1)) (1 / (Q : ℝ)) /
          Real.sqrt (((Q+i : ℕ) : ℝ)+1)) ≤ 2 / Real.sqrt (Q : ℝ) := by
      calc
        _ ≤ ∑ i ∈ Finset.range (B-Q), 1 / (((Q : ℝ)+i+1)*Real.sqrt ((Q : ℝ)+i+1)) := by
          apply Finset.sum_le_sum
          intro i _
          rw [Nat.cast_add, ← div_div]
          exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ _ := (sum_inverse_cube_sqrt_le hQ (B-Q)).trans (by
          rw [mul_sub, mul_one_div]
          exact sub_le_self _ (mul_nonneg (by norm_num) (by positivity)))
    exact (add_le_add (hlow Q le_rfl) hh).trans_eq (by ring)

private theorem weighted_totient_over_sqrt_sum {B Q : ℕ} (hQ : 1 ≤ Q) :
    (∑ d ∈ Finset.Icc 1 B, divisorWeight Q d / Real.sqrt (d : ℝ)) ≤
      4 * Real.exp 2 / Real.sqrt (Q : ℝ) := by
  let a (i : ℕ) : ℝ := ((i+1 : ℕ) : ℝ) / (((i+1).totient : ℕ) : ℝ)
  let w (i : ℕ) : ℝ :=
    min (1 / ((i : ℝ)+1)) (1 / (Q : ℝ)) / Real.sqrt ((i : ℝ)+1)
  have hw₀ (i : ℕ) : 0 ≤ w i := by dsimp [w]; positivity
  have hw : Antitone w := by
    intro i j hij
    have hi : 0 < (i : ℝ)+1 := by positivity
    have hijR : (i : ℝ)+1 ≤ (j : ℝ)+1 := by gcongr
    unfold w
    apply div_le_div₀ (by positivity) _ (Real.sqrt_pos.mpr hi) (Real.sqrt_le_sqrt hijR)
    exact min_le_min (one_div_le_one_div_of_le hi hijR) le_rfl
  have ha (k : ℕ) : (∑ i ∈ Finset.range k, a i) ≤ Real.exp 2 * k := by
    unfold a
    rw [sum_range_shift_pos (a := 1) (by omega) k (fun d ↦ (d : ℝ)/(d.totient : ℝ))]
    simp only [show 1 + k - 1 = k by omega]
    simpa only [pow_one] using FareyGoldbach.sum_div_totient_pow_le 1 k
  have hterm (i : ℕ) : divisorWeight Q (i+1) / Real.sqrt ((i+1 : ℕ) : ℝ) = w i * a i := by
    have hd : 0 < (i : ℝ)+1 := by positivity
    have hQp : 0 < (Q : ℝ) := by exact_mod_cast hQ
    have hmin : min 1 (((i : ℝ)+1)/(Q : ℝ)) =
        ((i : ℝ)+1) * min (1 / ((i : ℝ)+1)) (1 / (Q : ℝ)) := by
      rw [mul_min_of_nonneg _ _ hd.le]
      congr 1 <;> field_simp
    unfold divisorWeight w a
    simp only [Nat.cast_succ, hmin]
    ring
  have hshift := sum_range_shift_pos (a := 1) (by omega) B
    (fun d ↦ divisorWeight Q d / Real.sqrt (d : ℝ))
  simp only [show 1+B-1=B by omega, hterm] at hshift
  rw [← hshift]
  exact ((decreasing_weight_prefix a w B (Real.exp 2) ha hw hw₀).trans
    (mul_le_mul_of_nonneg_left (model_divisor_weight_sum Q B hQ) (by positivity))).trans_eq (by ring)


private theorem finite_window_minkowski (S V : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    Real.sqrt (∑ n ∈ S, (∑ d ∈ V, f d n)^2) ≤
      ∑ d ∈ V, Real.sqrt (∑ n ∈ S, (f d n)^2) := by
  classical
  let vector (g : ℕ → ℝ) : PiLp 2 (fun _ : ↥S ↦ ℝ) := WithLp.toLp 2 fun n ↦ g n.val
  have hnorm (g : ℕ → ℝ) : ‖vector g‖ = Real.sqrt (∑ n ∈ S, (g n)^2) := by
    simp only [vector, PiLp.norm_eq_of_L2, Real.norm_eq_abs, sq_abs, Finset.univ_eq_attach]
    rw [Finset.sum_attach S (fun n ↦ (g n)^2)]
  have hsum : vector (fun n ↦ ∑ d ∈ V, f d n) = ∑ d ∈ V, vector (f d) := by
    induction V using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; rfl
    | @insert d V hd ih =>
      simp only [Finset.sum_insert hd, ← ih]
      rfl
  simp only [← hnorm, hsum]
  exact norm_sum_le V (fun d ↦ vector (f d))

private theorem sqrt_window_indicator (S : Finset ℕ) (d : ℕ) (w : ℝ) (hw : 0 ≤ w) :
    Real.sqrt (∑ n ∈ S, (if d ∣ n then w else 0)^2) =
      w * Real.sqrt ((S.filter (fun n ↦ d ∣ n)).card : ℝ) := by
  have he (n : ℕ) : (if d ∣ n then w else 0)^2 = (if d ∣ n then w^2 else 0) := by
    by_cases h : d ∣ n <;> simp [h]
  simp_rw [he]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Real.sqrt_mul (sq_nonneg w),
    Real.sqrt_sq hw]

private theorem sqrt_add_one_le (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (x+1) ≤ Real.sqrt x + 1 := by
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  nlinarith only [Real.sq_sqrt hx, Real.sqrt_nonneg x]

/-- The normalized window `L²` singular-series tail (28), with no analytic hypotheses. -/
theorem series_window_l2_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) (X U H : ℝ) (Q : ℕ),
      2 ≤ X → X ≤ U → U + H ≤ 2 * X → 1 ≤ H → 1 ≤ Q →
      (∀ n ∈ S, U ≤ (n : ℝ) ∧ (n : ℝ) ≤ U + H) →
      Real.sqrt ((∑ n ∈ S, |seriesFull n - seriesCut Q n| ^ 2) / H) ≤
        C * (1 / Real.sqrt (Q : ℝ) + Real.log X / Real.sqrt H) := by
  classical
  let A := 4 * Real.exp 4
  let D := totientLogConst
  have hAp : 0 < A := by dsimp [A]; positivity
  have hDp : 0 < D := by dsimp [D, totientLogConst]; positivity
  refine ⟨A * (4 * Real.exp 2 + 3 * D), by positivity, ?_⟩
  intro S X U H Q hX hXU hUH hH hQ hwin
  let B := ⌊2 * X⌋₊
  let V := Finset.Icc 1 B
  let f (d n : ℕ) : ℝ := if d ∣ n then divisorWeight Q d else 0
  have hHp : 0 < H := by linarith
  have hHsq := Real.sqrt_pos.mpr hHp
  have hB : 1 ≤ B := Nat.le_floor (by norm_num; linarith)
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hn (n : ℕ) (hnS : n ∈ S) : 1 ≤ n := by
    have h1 := (hwin n hnS).1
    have hp : (0 : ℝ) < n := by linarith
    exact Nat.cast_pos.mp hp
  have hd (n : ℕ) (hnS : n ∈ S) :
      n.divisors = V.filter (fun d ↦ d ∣ n) := by
    ext d
    simp only [V, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h, _⟩
      have hdle : d ≤ n := Nat.le_of_dvd (hn n hnS) h
      have hnB : n ≤ B := Nat.le_floor ((hwin n hnS).2.trans hUH)
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (hn n hnS), hdle.trans hnB⟩, h⟩
    · rintro ⟨_, hdvd⟩
      exact ⟨hdvd, by have := hn n hnS; omega⟩
  have hlogB : Real.log (2 * (B : ℝ)) ≤ 3 * Real.log X := by
    have hBcast : (B : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
    have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
    have hlog2 : Real.log 2 ≤ Real.log X := Real.log_le_log two_pos hX
    calc
      _ ≤ Real.log (4 * X) := Real.log_le_log (by positivity) (by linarith)
      _ = 2 * Real.log 2 + Real.log X := by
        rw [Real.log_mul (by norm_num) (by linarith : X ≠ 0),
          show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
        norm_num
      _ ≤ _ := by linarith
  have hdom (n : ℕ) (hnS : n ∈ S) :
      |seriesFull n - seriesCut Q n| ≤ A * ∑ d ∈ V, f d n := by
    have h := series_tail_divisor_majorant (hn n hnS) hQ
    rwa [hd n hnS, Finset.sum_filter] at h
  have hpoint (d : ℕ) (hd' : d ∈ V) :
      Real.sqrt (∑ n ∈ S, (f d n)^2) ≤
        Real.sqrt H * (divisorWeight Q d / Real.sqrt (d : ℝ)) + divisorWeight Q d := by
    rw [show (∑ n ∈ S, (f d n)^2) = ∑ n ∈ S, (if d ∣ n then divisorWeight Q d else 0)^2 by rfl,
      sqrt_window_indicator S d _ (divisor_weight_nonneg Q d)]
    have hm := multiples_in_window hHp.le hwin (Finset.mem_Icc.mp hd').1
    have hdpos : 0 < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd').1
    have hs := (Real.sqrt_le_sqrt hm).trans (sqrt_add_one_le (H / (d : ℝ)) (by positivity))
    rw [Real.sqrt_div hHp.le] at hs
    exact (mul_le_mul_of_nonneg_left hs (divisor_weight_nonneg Q d)).trans_eq (by ring)
  have hraw :
      Real.sqrt (∑ n ∈ S, |seriesFull n - seriesCut Q n| ^ 2) ≤
        A * (Real.sqrt H * (4 * Real.exp 2 / Real.sqrt (Q : ℝ)) + 3 * D * Real.log X) := by
    calc
      _ ≤ Real.sqrt (∑ n ∈ S, (A * ∑ d ∈ V, f d n)^2) := by
        apply Real.sqrt_le_sqrt
        exact Finset.sum_le_sum fun n hnS ↦
          (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hdom n hnS))).2 (hdom n hnS)
      _ = A * Real.sqrt (∑ n ∈ S, (∑ d ∈ V, f d n)^2) := by
        simp only [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hAp.le]
      _ ≤ A * (∑ d ∈ V, Real.sqrt (∑ n ∈ S, (f d n)^2)) :=
        mul_le_mul_of_nonneg_left (finite_window_minkowski S V f) hAp.le
      _ ≤ A * (∑ d ∈ V,
          (Real.sqrt H * (divisorWeight Q d / Real.sqrt (d : ℝ)) + divisorWeight Q d)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpoint) hAp.le
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hs1 := mul_le_mul_of_nonneg_left (weighted_totient_over_sqrt_sum (B := B) hQ) hHsq.le
        have hs2 := (weighted_totient_log_sum (Q := Q) hB).trans
          (mul_le_mul_of_nonneg_left hlogB hDp.le)
        apply mul_le_mul_of_nonneg_left _ hAp.le
        exact add_le_add hs1 (hs2.trans_eq (by ring))
  have hQsq : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hQ)
  rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  calc
    _ ≤ (A * (Real.sqrt H * (4 * Real.exp 2 / Real.sqrt (Q : ℝ)) + 3 * D * Real.log X)) /
        Real.sqrt H := div_le_div_of_nonneg_right hraw hHsq.le
    _ = A * ((4 * Real.exp 2) * (1 / Real.sqrt (Q : ℝ)) + 3 * D * (Real.log X / Real.sqrt H)) := by
      field_simp
    _ ≤ _ := by
      rw [mul_assoc A]
      apply mul_le_mul_of_nonneg_left _ hAp.le
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (mul_le_mul_of_nonneg_right (by linarith only [Real.exp_pos (2 : ℝ)]) (by positivity))

/-! ## Global and classical theorem assembly -/

noncomputable section

open scoped ArithmeticFunction

/-- The undamped coefficient before deleting proper prime powers. -/
def mangoldtPairSum (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ positiveIndices n, w p * (Λ p : ℝ) * (Λ (n - p) : ℝ)

/-- The discrete mass in the completed model, retaining the condition p < n. -/
def discreteWeightMass (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ positiveIndices n, w p

/-- Relative cost of the two proper-prime-power deletions in §1.1. -/
def primePowerBudget (X M : ℝ) : ℝ :=
  Real.log X / Real.sqrt M + Real.log X * Real.log (2 * M) / Real.sqrt X +
    Real.log X * Real.log (2 * M) * Real.log (Real.log X) / M

private def globalDampedShort (X M : ℝ) (w : ℕ → ℝ)
    (useMangoldt : Bool) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 ⌊2*M⌋₊, (w m : ℂ) * (damping X m : ℂ) *
    (if useMangoldt then (ArithmeticFunction.vonMangoldt m : ℂ) else 1) * e (α*m)

private def globalDampedArcModel (X M : ℝ) (Q : ℕ) (W : ℝ)
    (w : ℕ → ℝ) (α : ℝ) : ℂ := by
  classical
  exact if h : ∃ c : RatCenter, c.q ≤ Q ∧ α ∈ majorArc M W c then
    let c := Classical.choose h
    let β := wrap (α-c.val)
    ((ArithmeticFunction.moebius c.q : ℂ)/(c.q.totient : ℂ))^2 *
      globalDampedShort X M w false β /
      (Complex.exp ((1/X : ℝ)-(2*Real.pi*β : ℝ)*Complex.I)-1)
    else 0

private def globalFourierResidual (X M : ℝ) (Q : ℕ) (W : ℝ)
    (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.exp ((n : ℝ)/X) *
    (∫ α in (0 : ℝ)..1,
      (globalDampedShort X M w true α *
        dampedCharacterSum (1 : DirichletCharacter ℂ 1) X α -
        globalDampedArcModel X M Q W w α) * e (-(n:ℝ)*α)).re

/-- Pointwise completion and the squared Fourier-coefficient budget, prior
to sharpening weights, deleting prime powers, or adding the series tail. -/
structure MangoldtModelEstimate (X M : ℝ) (Q : ℕ) (W B A : ℝ)
    (w : ℕ → ℝ) (r : ℕ → ℝ) : Prop where
  residualIdentity : ∀ n ∈ evenTargets X X, r n = globalFourierResidual X M Q W w n
  completion : ∀ n ∈ evenTargets X X,
    |mangoldtPairSum w n - discreteWeightMass w n * seriesCut Q n - r n| ≤ A * M * Q / W
  energy : (∑ n ∈ evenTargets X X, (r n) ^ 2) ≤ A * X * M ^ 2 * B

/-- Real-weight inputs on finite coefficient estimates. Smooth real
extensions are supplied here through their sampled weights. -/
structure GlobalAnalyticInputs : Prop where
  explicitFormula : SmoothedExplicitFormula
  lp : LPCharacterMeanSquare
  primePowerDeletion : ∃ A : ℝ, 1 ≤ A ∧ ∀ (X M : ℝ) (w : ℕ → ℝ),
    3 ≤ X → 1 ≤ M → M ≤ X →
    (∀ p, 0 ≤ w p ∧ w p ≤ 1 ∧ ((2 * M < (p : ℝ)) → w p = 0)) →
    ∀ n ∈ evenTargets X X, |weightedPairSum w n - mangoldtPairSum w n| ≤
      A * M * primePowerBudget X M
  seriesEnvelope : ∃ A : ℝ, 1 ≤ A ∧ ∀ X : ℝ, Real.exp (Real.exp 1) ≤ X →
    ∀ n ∈ evenTargets X X, |seriesFull n| ≤ A * Real.log (Real.log X)
  bracketModel : SmoothedExplicitFormula → LPCharacterMeanSquare → DirichletGRH → ∃ A : ℝ, 1 ≤ A ∧
    ∀ (X M δ : ℝ) (Q : ℕ), Real.exp (Real.exp 1) ≤ X →
      (Real.log X)^2 ≤ M → M ≤ X → M⁻¹ ≤ δ → 0 < δ → δ ≤ 1 / 8 →
      let D := 1 + Real.log δ⁻¹
      let W := Real.sqrt M * D / 8
      2 ≤ Q → (Q : ℝ) ≤ Real.sqrt M / (8 * D) → 4 * W < M →
      ∃ l u : ℕ → ℝ,
        (∀ p, l p ≤ sharpWeight M p ∧ sharpWeight M p ≤ u p) ∧
        ∀ b : Bool, let w := if b then l else u;
          (∀ p, 0 ≤ w p ∧ w p ≤ 1 ∧ ((2 * M < (p : ℝ)) → w p = 0)) ∧
          (∀ n ∈ evenTargets X X,
            0 ≤ discreteWeightMass w n ∧ discreteWeightMass w n ≤ 2 * M ∧
            |discreteWeightMass w n - M| ≤ A * (δ * M + 1)) ∧
          ∃ r : ℕ → ℝ, MangoldtModelEstimate X M Q W (globalBudget X M Q D) A w r
  bumpModel : SmoothedExplicitFormula → LPCharacterMeanSquare → DirichletGRH → ∃ A c D κ : ℝ, 1 ≤ A ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ D ∧
    0 < κ ∧ κ ≤ 1 / (8 * D) ∧ 8 * A * κ / D ≤ c / 64 ∧
    ∀ (X M : ℝ), Real.exp (Real.exp 1) ≤ X → (Real.log X)^2 ≤ M → M ≤ X →
      let Q := ⌊κ * Real.sqrt M⌋₊
      let W := Real.sqrt M * D / 8
      2 ≤ Q → 4 * W < M →
      ∃ w r : ℕ → ℝ, (∀ p, 0 ≤ w p ∧ w p ≤ sharpWeight M p) ∧
        (∀ n ∈ evenTargets X X,
          0 ≤ discreteWeightMass w n ∧ discreteWeightMass w n ≤ M ∧
          |discreteWeightMass w n - c * M| ≤ A) ∧
        MangoldtModelEstimate X M Q W (globalBudget X M Q D) A w r

private theorem paper7_target_mem {X n} (hn : n ∈ evenTargets X X) :
    X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + X ∧ Even n :=
  (Finset.mem_filter.mp hn).2

private theorem paper7_abs_tail_le {N Q : ℕ} (hN : 1 ≤ N) :
    |seriesFull N - seriesCut Q N| ≤ ∑' j : ℕ, ‖seriesTerm (j + (Q+1)) N‖ := by
  let f (q : ℕ) := (seriesTerm q N).re
  have hf := series_summable_real hN
  have hsplit := hf.sum_add_tsum_nat_add (Q+1)
  have hpre : (∑ i ∈ Finset.range (Q+1), f i) = seriesCut Q N := by
    have hz : (0 : ℕ) ∈ Finset.range (Q+1) := Finset.mem_range.mpr (by omega)
    have h := Finset.add_sum_erase (Finset.range (Q+1)) f hz
    have hset : (Finset.range (Q+1)).erase 0 = Finset.Icc 1 Q := by
      ext q
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
      omega
    have h0 : f 0 = 0 := by simp [f, seriesTerm]
    rw [h0, zero_add, hset] at h
    exact h.symm
  rw [hpre] at hsplit
  have heq : seriesFull N - seriesCut Q N = ∑' j : ℕ, f (j + (Q+1)) := by
    change (∑' i : ℕ, f i) - seriesCut Q N = _
    linarith only [hsplit]
  have hn := (summable_nat_add_iff (Q+1)).2 (series_abs_summable hN)
  have hr : Summable fun j : ℕ => ‖f (j + (Q+1))‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => Complex.abs_re_le_norm _) hn
  rw [heq, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hr).trans
    (hr.tsum_le_tsum (fun _ => Complex.abs_re_le_norm _) hn)

private theorem paper7_global_abs_tail :
    ∃ A : ℝ, 0 < A ∧ ∀ (X : ℝ) (Q : ℕ), 2 ≤ X → 1 ≤ Q →
      (∑ n ∈ evenTargets X X, |seriesFull n - seriesCut Q n|) ≤
        A * (X * Real.log (2 * (Q : ℝ)) / Q + Real.log X) := by
  obtain ⟨A, hA, h⟩ := series_window_tail
  refine ⟨A, hA, ?_⟩
  intro X Q hX hQ
  refine (Finset.sum_le_sum (fun n hn => paper7_abs_tail_le ?_)).trans ?_
  · have := (paper7_target_mem hn).1
    exact Nat.cast_pos.mp (show (0 : ℝ) < n by linarith)
  · apply h _ X X X Q hX le_rfl (by ring_nf; rfl) (by linarith) hQ
    exact fun n hn => ⟨(paper7_target_mem hn).1, (paper7_target_mem hn).2.1⟩

private theorem paper7_compose_weight {X M W A B C c K : ℝ} {Q n : ℕ}
    {w : ℕ → ℝ} {r : ℕ → ℝ} (hm : MangoldtModelEstimate X M Q W B A w r)
    (hn : n ∈ evenTargets X X)
    (hp : |weightedPairSum w n - mangoldtPairSum w n| ≤ C)
    (hmass : 0 ≤ discreteWeightMass w n)
    (hupper : discreteWeightMass w n ≤ c * M) :
    |weightedPairSum w n - K * seriesFull n| ≤
      |r n| + c * M * |seriesFull n - seriesCut Q n| +
        (C + A * M * Q / W + |discreteWeightMass w n - K| * |seriesFull n|) := by
  set J := discreteWeightMass w n
  set U := mangoldtPairSum w n
  set R := weightedPairSum w n
  have heq : R - K * seriesFull n =
      (R - U) + (U - J * seriesCut Q n - r n) + r n +
        J * (seriesCut Q n - seriesFull n) + (J - K) * seriesFull n := by ring
  rw [heq]
  have ht' : |J * (seriesCut Q n - seriesFull n)| ≤ c * M * |seriesFull n - seriesCut Q n| := by
    rw [abs_mul, abs_of_nonneg hmass, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hupper (abs_nonneg _)
  linarith only [hp, hm.completion n hn, ht',
    abs_add_le (R - U) (U - J * seriesCut Q n - r n),
    abs_add_le ((R - U) + (U - J * seriesCut Q n - r n)) (r n),
    abs_add_le ((R - U) + (U - J * seriesCut Q n - r n) + r n) (J * (seriesCut Q n - seriesFull n)),
    abs_add_le ((R - U) + (U - J * seriesCut Q n - r n) + r n +
      J * (seriesCut Q n - seriesFull n)) ((J - K) * seriesFull n),
    abs_mul (J - K) (seriesFull n)]

private theorem paper7_bracket_model_to_bad {X M η U V : ℝ} {Q : ℕ}
    {l u : ℕ → ℝ} {r₁ r₂ : ℕ → ℝ}
    (hX : 1 < X) (hM : (Real.log X)^2 ≤ M ∧ M ≤ X) (hη : 0 < η)
    (hBracket : ∀ p, l p ≤ sharpWeight M p ∧ sharpWeight M p ≤ u p)
    (h₁ : ∀ n ∈ evenTargets X X, |weightedPairSum l n - M * seriesFull n| ≤
      |r₁ n| + 2*M*|seriesFull n - seriesCut Q n| + η*M/2)
    (h₂ : ∀ n ∈ evenTargets X X, |weightedPairSum u n - M * seriesFull n| ≤
      |r₂ n| + 2*M*|seriesFull n - seriesCut Q n| + η*M/2)
    (hu₁ : ∑ n ∈ evenTargets X X, (r₁ n)^2 ≤ U)
    (hu₂ : ∑ n ∈ evenTargets X X, (r₂ n)^2 ≤ U)
    (hv : ∑ n ∈ evenTargets X X, |seriesFull n - seriesCut Q n| ≤ V) :
    ((bad X X M η seriesFull).card : ℝ) ≤ 64 * U / (η*M)^2 + 8 * V / η := by
  let r n := |r₁ n| + |r₂ n|
  let t n := 2 * |seriesFull n - seriesCut Q n|
  have hU : ∑ n ∈ evenTargets X X, (r n)^2 ≤ 4 * U := by
    calc
      _ ≤ ∑ n ∈ evenTargets X X, 2 * ((r₁ n)^2 + (r₂ n)^2) := by
        apply Finset.sum_le_sum
        intro n _
        dsimp [r]
        nlinarith only [sq_nonneg (|r₁ n| - |r₂ n|), sq_abs (r₁ n), sq_abs (r₂ n)]
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        linarith
  have hV : ∑ n ∈ evenTargets X X, t n ≤ 2 * V := by
    simp only [t, ← Finset.mul_sum]
    linarith
  have h := tolerance_of_budget hX hM hη
    (fun n _ => mul_nonneg (by norm_num) (abs_nonneg (seriesFull n - seriesCut Q n)))
    (series := seriesFull) (r := r) (t := t) ?_ hU hV
  · convert h using 1; ring
  · intro n hn
    have hb := bracket_rCut (M := M) (N := n) (fun p => (hBracket p).1)
      (fun p => (hBracket p).2)
    apply abs_le.2
    dsimp [r,t]
    rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    have hL := (neg_le_abs (weightedPairSum l n - M * seriesFull n)).trans (h₁ n hn)
    have hU' := (le_abs_self (weightedPairSum u n - M * seriesFull n)).trans (h₂ n hn)
    constructor <;> linarith only [hb.1, hb.2, hL, hU', abs_nonneg (r₁ n), abs_nonneg (r₂ n)]



/-- The guarded finite tolerance estimate (T1c). The guards include the upper
cutoff, both Farey bounds and the two deterministic prime-power conditions. -/
theorem theorem1_tolerance_of_grh (inputs : GlobalAnalyticInputs)
    (grh : DirichletGRH) :
    ∃ c₁ c₂ c₃ K : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < K ∧
    ∀ (X M η : ℝ), Real.exp (Real.exp 1) ≤ X →
      (Real.log X)^2 ≤ M → M ≤ X → 0 < η → η ≤ 1 →
      let δ := min (1/8) (c₁ * η / Real.log (Real.log X))
      let D := 1 + Real.log δ⁻¹
      let W := Real.sqrt M * D / 8
      let Q := ⌊c₂ * η * Real.sqrt M / D⌋₊
      M⁻¹ ≤ δ → 2 ≤ Q → 4 * W < M → primePowerBudget X M + M⁻¹ ≤ c₃ * η →
      ((bad X X M η seriesFull).card : ℝ) ≤ K * X *
        (globalBudget X M Q D / η^2 + (Real.log (2 * (Q : ℝ)) / Q + Real.log X / X) / η) := by
  obtain ⟨A,hA,hmodel⟩ := inputs.bracketModel inputs.explicitFormula inputs.lp grh
  obtain ⟨Z,hZ,hpowers⟩ := inputs.primePowerDeletion
  obtain ⟨B,hB,henv⟩ := inputs.seriesEnvelope
  obtain ⟨T,hT,htail⟩ := paper7_global_abs_tail
  let c₁ := (64 * A * B)⁻¹
  let c₂ := (512 * A)⁻¹
  let c₃ := (64 * (A * B + Z))⁻¹
  let K := 64 * A + 8 * T
  have hA₀ : 0 < A := by linarith
  have hB₀ : 0 < B := by linarith
  have hZ₀ : 0 < Z := by linarith
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hc₃ : 0 < c₃ := by positivity
  refine ⟨c₁, c₂, c₃, K, hc₁, hc₂, hc₃, by positivity, ?_⟩
  intro X M η hX hML hMX hη hη₁ δ D W Q hδM hQ hW hp
  have hEX : 1 < Real.exp (1 : ℝ) := Real.one_lt_exp_iff.2 one_pos
  have hX' : 2 ≤ X := by
    linarith [Real.add_one_le_exp (Real.exp 1), Real.exp_one_gt_two]
  have hXp : 1 < X := by linarith
  have hL : Real.exp 1 ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp 1)]
    exact Real.log_le_log (Real.exp_pos _) hX
  have hL₀ : 0 < Real.log X := (Real.exp_pos _).trans_le hL
  have hℓ : 1 ≤ Real.log (Real.log X) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (1 : ℝ)) hL
  have hℓ₀ : 0 < Real.log (Real.log X) := zero_lt_one.trans_le hℓ
  have hM₁ : 1 ≤ M := (one_le_pow₀ (hEX.le.trans hL)).trans hML
  have hMp : 0 < M := zero_lt_one.trans_le hM₁
  have hδ₀ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1/8 := min_le_left _ _
  have hD : 1 ≤ D := by
    show 1 ≤ 1 + Real.log δ⁻¹
    have h := one_le_inv₀ hδ₀ |>.mpr (show δ ≤ 1 by linarith)
    linarith [Real.log_nonneg h]
  have hWp : 0 < W := by dsimp [W]; positivity
  have hcap : (Q : ℝ) ≤ Real.sqrt M / (8 * D) := by
    have ht : 0 ≤ c₂ * η * Real.sqrt M / D := by positivity
    have hf : (Q : ℝ) ≤ c₂ * η * Real.sqrt M / D := Nat.floor_le ht
    apply hf.trans
    have hc₂cap : c₂ ≤ 1/8 := inv_le_of_inv_le₀ (by norm_num) (by
      norm_num; linarith)
    have hh : c₂ * η ≤ 1/8 := (mul_le_of_le_one_right hc₂.le hη₁).trans hc₂cap
    calc
      _ ≤ (1/8 * Real.sqrt M) / D :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)) (by positivity)
      _ = _ := by ring
  have hqW : (Q : ℝ) / W ≤ (8 * c₂) * η := by
    have hf : (Q : ℝ) ≤ c₂ * η * Real.sqrt M / D := Nat.floor_le (by positivity)
    calc
      _ ≤ (c₂ * η * Real.sqrt M / D) / W := div_le_div_of_nonneg_right hf hWp.le
      _ = (8 * c₂ * η) / D^2 := by
        dsimp [W]
        field_simp [Real.sqrt_ne_zero'.2 hMp, show D ≠ 0 by linarith]
      _ ≤ _ := div_le_self (by positivity) (by nlinarith only [hD])
  obtain ⟨l,u,hlu,hmods⟩ := hmodel X M δ Q hX hML hMX hδM hδ₀ hδ₁ hQ hcap hW
  have hw (b : Bool) : ∃ r : ℕ → ℝ,
      (∀ n ∈ evenTargets X X,
        |weightedPairSum (if b then l else u) n - M * seriesFull n| ≤
          |r n| + 2*M*|seriesFull n - seriesCut Q n| + η*M/2) ∧
      (∑ n ∈ evenTargets X X, (r n)^2) ≤ A*X*M^2*globalBudget X M Q D := by
    obtain ⟨hw,hm, r, hr⟩ := hmods b
    refine ⟨r, ?_, hr.energy⟩
    intro n hn
    have hcomp := paper7_compose_weight (K := M) (c := 2) (W := W) hr hn
      (hpowers X M _ (by linarith [Real.add_one_le_exp (Real.exp 1),Real.exp_one_gt_two]) hM₁ hMX hw n hn)
      (hm n hn).1 (hm n hn).2.1
    apply hcomp.trans
    have hℓM : Real.log (Real.log X) / M ≤ primePowerBudget X M := by
      have hle := Real.log_le_sub_one_of_pos hL₀
      have hSm : Real.sqrt M ≤ M := (Real.sqrt_le_self_iff.mpr (Or.inr hM₁))
      have hfirst : Real.log (Real.log X) / M ≤ Real.log X / Real.sqrt M :=
        (div_le_div_of_nonneg_right (by linarith) hMp.le).trans
          (div_le_div_of_nonneg_left hL₀.le (Real.sqrt_pos.2 hMp) hSm)
      unfold primePowerBudget
      have hlog2 : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by linarith)
      linarith only [hfirst,
        show 0 ≤ Real.log X * Real.log (2*M) / Real.sqrt X by positivity,
        show 0 ≤ Real.log X * Real.log (2*M) * Real.log (Real.log X) / M by positivity]
    have hdℓ : δ * Real.log (Real.log X) ≤ c₁ * η :=
      (le_div_iff₀ hℓ₀).mp (min_le_right _ _)
    have hMass := mul_le_mul (hm n hn).2.2 (henv X hX n hn) (abs_nonneg _)
      (mul_nonneg hA₀.le (by positivity))
    have hMnorm : (A * (δ * M + 1)) * (B * Real.log (Real.log X)) =
        A * B * M * (δ * Real.log (Real.log X) + Real.log (Real.log X) / M) := by
      field_simp
    rw [hMnorm] at hMass
    have hC : A * M * Q / W ≤ A * M * (8 * c₂ * η) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hqW (by positivity)
    have hp' : primePowerBudget X M ≤ c₃ * η := by linarith [inv_nonneg.2 hMp.le]
    have hmain := mul_le_mul_of_nonneg_left
      (add_le_add hdℓ (hℓM.trans hp')) (show 0 ≤ A*B*M by positivity)
    have hpp := mul_le_mul_of_nonneg_left hp' (show 0 ≤ Z*M by positivity)
    have heq₁ : A*B*c₁ = 1/64 := by dsimp [c₁]; field_simp
    have heq₂ : A*(8*c₂) = 1/64 := by dsimp [c₂]; field_simp; norm_num
    have heq₃ : (A*B+Z)*c₃ = 1/64 := by
      dsimp [c₃]; field_simp [show A*B+Z ≠ 0 by positivity]
    have hh : Z*M*(c₃*η) + A*M*(8*c₂*η) + A*B*M*(c₁*η+c₃*η) =
        (A*B*c₁ + A*(8*c₂) + (A*B+Z)*c₃) * (η*M) := by ring
    rw [heq₁,heq₂,heq₃] at hh
    have hpos : 0 ≤ η*M := by positivity
    linarith only [hMass,hC,hmain,hpp,hh,hpos]
  obtain ⟨r₁,h₁,hU₁⟩ := hw true
  obtain ⟨r₂,h₂,hU₂⟩ := hw false
  simp only [ite_true] at h₁
  simp only [Bool.false_eq_true, ite_false] at h₂
  have h := paper7_bracket_model_to_bad hXp ⟨hML,hMX⟩ hη hlu h₁ h₂ hU₁ hU₂
    (htail X Q hX' (by omega))
  have hb : 0 ≤ globalBudget X M Q D := by
    have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
    unfold globalBudget
    have hlog : 0 ≤ Real.log (2 * (Q : ℝ)) := Real.log_nonneg (by linarith)
    positivity
  have ht : 0 ≤ Real.log (2 * (Q : ℝ)) / (Q : ℝ) + Real.log X / X := by
    have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
    have hlog : 0 ≤ Real.log (2 * (Q : ℝ)) := Real.log_nonneg (by linarith)
    positivity
  have hXX : 0 < X := by linarith
  have heq : 64 * (A * X * M^2 * globalBudget X M Q D) / (η*M)^2 +
      8 * (T * (X*Real.log (2*(Q:ℝ))/Q + Real.log X)) / η =
      (64*A)*X * (globalBudget X M Q D / η^2) +
        (8*T)*X * ((Real.log (2*(Q:ℝ))/Q+Real.log X/X)/η) := by field_simp
  rw [heq] at h
  exact h.trans (by
    dsimp [K]
    have h₁' : 0 ≤ 64*A*X*((Real.log (2*(Q:ℝ))/Q+Real.log X/X)/η) := by positivity
    have h₂' : 0 ≤ 8*T*X*(globalBudget X M Q D/η^2) := by positivity
    linarith only [h₁',h₂'])




private theorem paper7_tendsto_log_sq_sqrt :
    Tendsto (fun X : ℝ => Real.log X ^ 2 / Real.sqrt X) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast, Real.sqrt_eq_rpow] using
    (isLittleO_log_rpow_rpow_atTop (↑(2 : ℕ)) (s := (1/2 : ℝ)) (by norm_num)).tendsto_div_nhds_zero

private def paper7Scale (X : ℝ) : ℝ :=
  (Real.log X)^2 * (Real.log (Real.log X))^4

private theorem paper7_log_bounds {X : ℝ} (hX : Real.exp (Real.exp 1) ≤ X) :
    2 ≤ X ∧ Real.exp 1 ≤ Real.log X ∧
      1 ≤ Real.log (Real.log X) ∧ Real.log (Real.log X) ≤ Real.log X := by
  have he : 1 < Real.exp (1 : ℝ) := Real.one_lt_exp_iff.2 one_pos
  have hL : Real.exp 1 ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp 1)]
    exact Real.log_le_log (Real.exp_pos _) hX
  refine ⟨by linarith [Real.add_one_le_exp (Real.exp 1)],hL,?_ ,?_⟩
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (1 : ℝ)) hL
  · linarith [Real.log_le_sub_one_of_pos (show 0 < Real.log X by linarith)]

private theorem paper7_pp_uniform :
    ∃ g : ℝ → ℝ, Tendsto g atTop (𝓝 0) ∧
      ∀ᶠ X in atTop, ∀ M : ℝ, paper7Scale X ≤ M → M ≤ X →
        primePowerBudget X M + Real.log (Real.log X) / M ≤ g X := by
  let g := fun X : ℝ => 1 / (Real.log (Real.log X))^2 +
    2 * (Real.log X)^2 / Real.sqrt X +
    3 / Real.log (Real.log X) + 1 / Real.log X
  refine ⟨g, ?_, ?_⟩
  · have hL := Real.tendsto_log_atTop
    have hℓ := hL.comp hL
    have hℓ₂ : Tendsto (fun X : ℝ => (Real.log (Real.log X))^2) atTop atTop :=
      (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hℓ
    have h₁ : Tendsto (fun X : ℝ => 1 / (Real.log (Real.log X))^2) atTop (𝓝 0) := by
      simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hℓ₂
    have h₂ : Tendsto (fun X : ℝ => 2 * (Real.log X)^2 / Real.sqrt X) atTop (𝓝 0) := by
      simpa only [mul_div_assoc, mul_zero] using paper7_tendsto_log_sq_sqrt.const_mul 2
    have h₃ : Tendsto (fun X : ℝ => 3 / Real.log (Real.log X)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp hℓ).const_mul 3
    have h₄ : Tendsto (fun X : ℝ => 1 / Real.log X) atTop (𝓝 0) := by
      simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hL
    simpa only [g, add_zero] using ((h₁.add h₂).add h₃).add h₄
  · filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with X hX M hM hMX
    obtain ⟨hX₂,hL,hℓ,hℓL⟩ := paper7_log_bounds hX
    have hL₁ : 1 ≤ Real.log X := (Real.one_lt_exp_iff.2 one_pos).le.trans hL
    have hL₀ : 0 < Real.log X := by linarith
    have hℓ₀ : 0 < Real.log (Real.log X) := by linarith
    have hSL : Real.log X * Real.log (Real.log X)^2 ≤ Real.sqrt M := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.log X * Real.log (Real.log X)^2)]
      apply Real.sqrt_le_sqrt
      convert hM using 1; unfold paper7Scale; ring
    have hLQ : (Real.log X)^2 ≤ M :=
      (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hℓ)).trans hM
    have hM₁ : 1 ≤ M := (one_le_pow₀ hL₁).trans hLQ
    have hM₀ : 0 < M := by linarith
    have hS₀ : 0 < Real.sqrt M := Real.sqrt_pos.2 hM₀
    have hLog₂ : Real.log (2*M) ≤ 2*Real.log X := by
      have h := Real.log_le_log (by positivity : 0 < 2*M) (by linarith : 2*M ≤ 2*X)
      rw [Real.log_mul two_ne_zero (by linarith : X ≠ 0)] at h
      linarith [Real.log_le_log two_pos hX₂]
    have hLogS : Real.log (2*M) ≤ 3*Real.sqrt M := by
      have h := Real.log_le_sub_one_of_pos hS₀
      have h₂ := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)
      rw [Real.log_sqrt hM₀.le] at h
      rw [Real.log_mul two_ne_zero hM₀.ne']
      linarith only [h,h₂,Real.sqrt_nonneg M]
    have h₁ : Real.log X / Real.sqrt M ≤ 1/(Real.log (Real.log X))^2 := by
      apply (div_le_div_iff₀ hS₀ (by positivity)).2
      simpa only [one_mul, mul_one] using hSL
    have h₂ : Real.log X * Real.log (2*M) / Real.sqrt X ≤ 2*(Real.log X)^2 / Real.sqrt X :=
      div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hLog₂ hL₀.le]) (by positivity)
    have h₃ : Real.log X * Real.log (2*M) * Real.log (Real.log X) / M ≤
        3 / Real.log (Real.log X) := by
      apply (div_le_div_iff₀ hM₀ hℓ₀).2
      have h := mul_le_mul hSL hLogS (by linarith [Real.log_nonneg (show 1 ≤ 2*M by linarith)]) hS₀.le
      rw [show Real.sqrt M * (3 * Real.sqrt M) = 3*M by
        rw [← mul_left_comm, Real.mul_self_sqrt hM₀.le]] at h
      nlinarith only [h]
    have h₄ : Real.log (Real.log X) / M ≤ 1 / Real.log X :=
      (div_le_div_iff₀ hM₀ hL₀).2 (by
        nlinarith only [mul_le_mul_of_nonneg_right hℓL hL₀.le,hLQ])
    dsimp [g,primePowerBudget]
    linarith only [h₁,h₂,h₃,h₄]

private theorem paper7_sqrt_mesh_bounds {X M κ D : ℝ}
    (hX : Real.exp (Real.exp 1) ≤ X) (hL : (Real.log X)^2 ≤ M) (hMX : M ≤ X)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (_hD : 1 ≤ D)
    (hcut : 2 ≤ ⌊κ * Real.sqrt M⌋₊) :
    let Q := ⌊κ * Real.sqrt M⌋₊
    globalBudget X M Q D ≤ (1 + D + 4/κ^2) * leadingGoldbachRate X M ∧
      Real.log (2*(Q:ℝ)) / Q + Real.log X / X ≤
        (2/κ + 1) * leadingGoldbachRate X M := by
  intro Q
  obtain ⟨hX₂,hLexp,_,_⟩ := paper7_log_bounds hX
  have hL₁ : 1 ≤ Real.log X := (Real.one_lt_exp_iff.2 one_pos).le.trans hLexp
  have hL₀ : 0 < Real.log X := by linarith
  have hM₁ : 1 ≤ M := (one_le_pow₀ hL₁).trans hL
  have hM₀ : 0 < M := by linarith
  have hS₀ : 0 < Real.sqrt M := Real.sqrt_pos.2 hM₀
  have hS : Real.log X ≤ Real.sqrt M := by
    simpa only [Real.sqrt_sq hL₀.le] using Real.sqrt_le_sqrt hL
  have hQ₂ : (2 : ℝ) ≤ Q := by exact_mod_cast hcut
  have hQ₀ : 0 < (Q : ℝ) := by linarith
  have hQlow : κ * Real.sqrt M / 2 ≤ (Q : ℝ) := by
    have hf := Nat.lt_floor_add_one (κ * Real.sqrt M)
    change κ * Real.sqrt M < (Q : ℝ) + 1 at hf
    linarith
  have hQup : (Q : ℝ) ≤ Real.sqrt M :=
    (Nat.floor_le (by positivity : 0 ≤ κ * Real.sqrt M)).trans (mul_le_of_le_one_left hS₀.le hκ₁)
  have hQm : (Q : ℝ) ≤ M := hQup.trans ((Real.sqrt_le_self_iff.mpr (Or.inr hM₁)))
  have hlo : 1 ≤ Real.log (2 * M) := by
    rw [← Real.log_exp (1 : ℝ)]
    apply Real.log_le_log (Real.exp_pos _)
    nlinarith only [hLexp,hL,hL₁]
  have hlog : Real.log (2*(Q:ℝ)) ≤ Real.log (2*M) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlogq : 0 ≤ Real.log (2*(Q:ℝ)) := Real.log_nonneg (by linarith)
  have hloglog : |Real.log (Real.log (3*(Q:ℝ)))| ≤ Real.log (2*M) := by
    have hQ6 : 6 ≤ 3*(Q:ℝ) := by linarith
    have h6 : Real.exp (1 : ℝ) ≤ 6 := by
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    have hlq : 1 ≤ Real.log (3*(Q:ℝ)) := by
      rw [← Real.log_exp (1 : ℝ)]
      exact Real.log_le_log (Real.exp_pos _) (h6.trans hQ6)
    rw [abs_of_nonneg (Real.log_nonneg hlq)]
    have h := Real.log_le_sub_one_of_pos (show 0 < Real.log (3*(Q:ℝ)) by linarith)
    have h₂ := Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hQ₀.ne'
    have h₃ := Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hM₀.ne'
    have h₄ := Real.log_le_log hQ₀ hQm
    have h₅ := Real.log_le_sub_one_of_pos (show 0 < (3:ℝ)/2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at h₅
    linarith
  have hrate_nn : 0 ≤ leadingGoldbachRate X M := by unfold leadingGoldbachRate; positivity
  have hrow₁ : (Real.log X)^2 * Real.log (2*(Q:ℝ)) / M ≤ leadingGoldbachRate X M := by
    unfold leadingGoldbachRate
    apply (div_le_div_iff₀ hM₀ hS₀).2
    have hL' : Real.log X * Real.sqrt M ≤ M := by
      simpa only [Real.mul_self_sqrt hM₀.le] using mul_le_mul_of_nonneg_right hS hS₀.le
    have hstep := mul_le_mul_of_nonneg_left hL' (mul_nonneg hL₀.le hlogq)
    have hl' : Real.log (2*(Q:ℝ)) ≤ (Real.log (2*M))^2 := by
      nlinarith only [hlog,hlo]
    have hi := mul_le_mul_of_nonneg_left hl' (show 0 ≤ Real.log X * M by positivity)
    nlinarith only [hstep,hi]
  have hrow₃ : Real.log X * (Real.log (Real.log (3*(Q:ℝ))))^2 / (Q:ℝ)^2 ≤
      (4/κ^2) * leadingGoldbachRate X M := by
    rw [← sq_abs (Real.log (Real.log (3*(Q:ℝ))))]
    unfold leadingGoldbachRate
    have hl := pow_le_pow_left₀ (abs_nonneg _) hloglog 2
    apply (div_le_iff₀ (sq_pos_of_pos hQ₀)).2
    have hp := pow_le_pow_left₀ (show 0 ≤ κ * Real.sqrt M / 2 by positivity) hQlow 2
    have hp' : κ^2 * Real.sqrt M ≤ 4 * (Q:ℝ)^2 := by
      have hsm := mul_le_mul_of_nonneg_left ((Real.sqrt_le_self_iff.mpr (Or.inr hM₁)))
        (show 0 ≤ κ^2 by positivity)
      nlinarith only [hp,Real.sq_sqrt hM₀.le,hsm]
    have hK : 1 ≤ (4/κ^2) * ((Q:ℝ)^2 / Real.sqrt M) := by
      rw [show (4/κ^2)*((Q:ℝ)^2/Real.sqrt M) = (4*(Q:ℝ)^2)/(κ^2*Real.sqrt M) by ring]
      exact (le_div_iff₀ (by positivity)).2 (by simpa only [one_mul] using hp')
    calc
      _ ≤ (Real.log X * Real.log (2*M)^2)*1 := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left hl hL₀.le
      _ ≤ (Real.log X * Real.log (2*M)^2) *
          ((4/κ^2) * ((Q:ℝ)^2/Real.sqrt M)) :=
        mul_le_mul_of_nonneg_left hK (by positivity)
      _ = _ := by ring
  have htail₁ : Real.log (2*(Q:ℝ)) / Q ≤ (2/κ) * leadingGoldbachRate X M := by
    unfold leadingGoldbachRate
    apply (div_le_iff₀ hQ₀).2
    have hq : 1 ≤ (2 / κ) * ((Q:ℝ) / Real.sqrt M) := by
      rw [show (2/κ)*((Q:ℝ)/Real.sqrt M) = (2*(Q:ℝ))/(κ*Real.sqrt M) by ring]
      exact (le_div_iff₀ (by positivity)).2 (by linarith only [hQlow])
    have hl : Real.log (2*(Q:ℝ)) ≤ Real.log X * Real.log (2*M)^2 := by
      nlinarith only [hlog,hlo,mul_le_mul_of_nonneg_right hL₁
        (show 0 ≤ Real.log (2*M)^2 by positivity)]
    calc
      _ ≤ (Real.log X * Real.log (2*M)^2)*1 := by simpa only [mul_one] using hl
      _ ≤ (Real.log X * Real.log (2*M)^2)*((2/κ)*((Q:ℝ)/Real.sqrt M)) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      _ = _ := by ring
  have htail₂ : Real.log X / X ≤ leadingGoldbachRate X M := by
    unfold leadingGoldbachRate
    have hSX : Real.sqrt M ≤ X := ((Real.sqrt_le_self_iff.mpr (Or.inr hM₁))).trans hMX
    have h₁ := div_le_div_of_nonneg_left hL₀.le hS₀ hSX
    have h₂ := div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hL₀.le (one_le_pow₀ (n := 2) hlo)) hS₀.le
    exact h₁.trans h₂
  refine ⟨?_, by linarith only [htail₁,htail₂]⟩
  unfold globalBudget
  have hid : Real.log X * Real.log (2*M)^2 * D / Real.sqrt M =
      D * leadingGoldbachRate X M := by unfold leadingGoldbachRate; ring
  rw [hid]
  linarith only [hrow₁,hrow₃]




private theorem paper7_fixed_grid_guards {κ D : ℝ} (hκ : 0 < κ) (_hD : 0 < D) :
    ∀ᶠ X in atTop, ∀ M : ℝ, (Real.log X)^2 ≤ M →
      2 ≤ ⌊κ * Real.sqrt M⌋₊ ∧ 4*(Real.sqrt M*D/8) < M := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max (2/κ) (D+1))]
    with X hX M hM
  have hLs := (le_max_left (2/κ) (D+1)).trans hX
  have hLp : 0 < Real.log X := (div_pos (by norm_num) hκ).trans_le hLs
  have hs : Real.log X ≤ Real.sqrt M := by
    simpa only [Real.sqrt_sq hLp.le] using Real.sqrt_le_sqrt hM
  have hDs : D < Real.sqrt M := by
    linarith only [hs,hX,le_max_right (2/κ) (D+1)]
  constructor
  · apply Nat.le_floor
    have h := mul_le_mul_of_nonneg_left (hLs.trans hs) hκ.le
    rw [mul_div_cancel₀ _ hκ.ne'] at h
    norm_cast at h ⊢
  · have hp : 0 < Real.sqrt M := hLp.trans_le hs
    have h := mul_lt_mul_of_pos_left hDs hp
    have hMp : 0 ≤ M := (sq_nonneg (Real.log X)).trans hM
    rw [Real.mul_self_sqrt hMp] at h
    linarith only [h,mul_pos hp _hD]

/-- The fixed-scale existence exceptions. The internal bump deals with
existence without incurring the transition-width losses of sharp asymptotics. -/
theorem theorem1_fixed_of_grh (inputs : GlobalAnalyticInputs)
    (grh : DirichletGRH) {C : ℝ} (hC : 4 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X in atTop, ∀ M : ℝ,
      (Real.log X)^2 * (Real.log (Real.log X))^C ≤ M → M ≤ X →
      ((badZero X X M).card : ℝ) ≤ K * X * leadingGoldbachRate X M := by
  obtain ⟨A,c,D,κ,hA,hc,hc₁,hD,hκ,hκup,hcomp,hmodel⟩ := inputs.bumpModel inputs.explicitFormula inputs.lp grh
  obtain ⟨Z,hZ,hpowers⟩ := inputs.primePowerDeletion
  obtain ⟨B,hB,henv⟩ := inputs.seriesEnvelope
  obtain ⟨T,hT,htail⟩ := paper7_global_abs_tail
  obtain ⟨g,hg,hbound⟩ := paper7_pp_uniform
  let K₁ : ℝ := 1 + D + 4/κ^2
  let K₂ : ℝ := 2/κ + 1
  let k := c/16
  let K := A*K₁/k^2 + T*K₂/k
  have hA₀ : 0 < A := by linarith
  have hB₀ : 0 < B := by linarith
  have hZ₀ : 0 < Z := by linarith
  have hD₀ : 0 < D := by linarith
  have hk : 0 < k := by positivity
  have hκ₁ : κ ≤ 1 := hκup.trans (div_le_one_of_le₀ (by linarith) (by positivity))
  refine ⟨K, by dsimp [K,K₁,K₂]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1)),
    paper7_fixed_grid_guards hκ hD₀, hbound,
    hg.eventually_lt_const (show 0 < c/(64*(A*B+Z)) by positivity)]
    with X hX hguard hbound hg Xcut hXM hMX
  let M := Xcut
  obtain ⟨hX₂,hL,hℓ,_⟩ := paper7_log_bounds hX
  have hM' : paper7Scale X ≤ M := by
    unfold paper7Scale
    have hCe : ((4 : ℕ) : ℝ) ≤ C := hC.le
    have h := Real.rpow_le_rpow_of_exponent_le hℓ hCe
    rw [Real.rpow_natCast] at h
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg (Real.log X))).trans hXM
  have hM : (Real.log X)^2 ≤ M :=
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hℓ)).trans hM'
  have hL₁ : 1 ≤ Real.log X := (Real.one_lt_exp_iff.2 one_pos).le.trans hL
  have hM₁ : 1 ≤ M := (one_le_pow₀ hL₁).trans hM
  have hMp : 0 < M := by linarith
  let Q := ⌊κ * Real.sqrt M⌋₊
  let W := Real.sqrt M * D / 8
  obtain ⟨hQ,hW⟩ := hguard M hM
  have hWp : 0 < W := by dsimp [W]; positivity

  obtain ⟨w,r,hw,hMass,hr⟩ := hmodel X M hX hM hMX hQ hW
  obtain ⟨hbudget,ht⟩ := paper7_sqrt_mesh_bounds hX hM hMX hκ hκ₁ hD hQ
  have hwPow (p : ℕ) : 0 ≤ w p ∧ w p ≤ 1 ∧ ((2*M < (p:ℝ)) → w p = 0) := by
    have ha := hw p
    change 0 ≤ w p ∧ w p ≤ (if (p:ℝ) ≤ M then 1 else 0) at ha
    by_cases hp : (p:ℝ) ≤ M
    · simp only [hp,ite_true] at ha
      refine ⟨ha.1,ha.2,fun ho => ?_⟩
      linarith
    · simp only [hp,ite_false] at ha
      have h := le_antisymm ha.2 ha.1
      exact ⟨ha.1,by rw [h]; norm_num,fun _ => h⟩
  have hs (n : ℕ) (hn : n ∈ evenTargets X X) : (1:ℝ)/4 ≤ seriesFull n := by
    have h := paper7_target_mem hn
    have hn₁ : 1 ≤ n := Nat.cast_pos.mp (show (0:ℝ) < n by linarith [h.1])
    exact series_even_lower_bound hn₁ h.2.2
  have hcompletion : A*M*Q/W ≤ c*M/64 := by
    have hQup : (Q:ℝ) ≤ κ*Real.sqrt M := Nat.floor_le (by positivity)
    calc
      _ ≤ A*M*(κ*Real.sqrt M)/W :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQup (by positivity)) hWp.le
      _ = (8*A*κ/D)*M := by
        dsimp [W]
        field_simp [Real.sqrt_ne_zero'.2 hMp, hD₀.ne']
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hcomp hMp.le]
  have hpowers' (n : ℕ) (hn : n ∈ evenTargets X X) :=
    hpowers X M w (by linarith [Real.add_one_le_exp (Real.exp 1),Real.exp_one_gt_two])
      hM₁ hMX hwPow n hn
  have hh (n : ℕ) (hn : n ∈ evenTargets X X) :
      |weightedPairSum w n - c*M*seriesFull n| ≤
        |r n| + M * |seriesFull n - seriesCut Q n| + c*(1/4)*M/4 := by
    have hd := paper7_compose_weight (K := c*M) (c := 1) (W := W) hr hn
      (hpowers' n hn) (hMass n hn).1 (by simpa only [one_mul] using (hMass n hn).2.1)
    apply hd.trans
    have hgap := mul_le_mul (hMass n hn).2.2 (henv X hX n hn) (abs_nonneg _) hA₀.le
    have hsum := mul_lt_mul_of_pos_left ((hbound M hM' hMX).trans_lt hg)
      (show 0 < (A*B+Z)*M by positivity)
    have hpp : 0 ≤ primePowerBudget X M := by
      unfold primePowerBudget
      have hlg : 0 ≤ Real.log (2*M) := Real.log_nonneg (by linarith)
      positivity
    have hℓ₀ : 0 ≤ Real.log (Real.log X) := by linarith
    have hrhs : (A*B+Z)*M*(c/(64*(A*B+Z))) = c*M/64 := by field_simp
    rw [hrhs] at hsum
    have hp₁ := mul_nonneg (show 0 ≤ A*B*M by positivity) hpp
    have hp₂ := mul_nonneg (show 0 ≤ Z*M by positivity) (div_nonneg hℓ₀ hMp.le)
    have heq : A*B*M*(Real.log (Real.log X)/M) = A*(B*Real.log (Real.log X)) := by field_simp
    linarith only [hgap,hcompletion,hsum,hp₁,hp₂,heq,show 0 ≤ c*M by positivity]
  have henergy : ∑ n ∈ evenTargets X X, (r n)^2 ≤ A*X*M^2*(K₁*leadingGoldbachRate X M) :=
    hr.energy.trans (mul_le_mul_of_nonneg_left hbudget (by positivity))
  have htail' : ∑ n ∈ evenTargets X X, |seriesFull n - seriesCut Q n| ≤
      T*X*(K₂*leadingGoldbachRate X M) := by
    apply (htail X Q hX₂ (by omega)).trans
    have heq : T * (X * Real.log (2 * (Q : ℝ)) / Q + Real.log X) =
        (T*X) * (Real.log (2*(Q:ℝ))/Q+Real.log X/X) := by
      have : X ≠ 0 := by linarith
      field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  have hb := fixed_existence_of_budget hMp hc (by norm_num : (0:ℝ)<1/4)
    (fun p => (hw p).1) (fun p => (hw p).2) hs (fun _ _ => abs_nonneg _)
    hh henergy htail'
  apply hb.trans
  dsimp [K,k,M] at *
  field_simp; ring_nf; rfl
  



private theorem paper7_count_vanishing (lower : ℝ → ℝ)
    (g b t : ℝ → ℝ) (hg : Tendsto g atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (ht : Tendsto t atTop (𝓝 0))
    (hbudget : ∀ᶠ X in atTop, 1 < X ∧ (Real.log X)^2 ≤ lower X ∧
      ∀ M : ℝ, lower X ≤ M → M ≤ X →
      ∃ r u : ℕ → ℝ,
        (∀ n ∈ evenTargets X X, 0 ≤ u n ∧
          |rCut M n - M*seriesFull n| ≤ |r n| + M*u n + g X*M) ∧
        (∑ n ∈ evenTargets X X, (r n)^2) ≤ X*M^2*b X ∧
        (∑ n ∈ evenTargets X X, u n) ≤ X*t X) :
    ∃ η f : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧ Tendsto f atTop (𝓝 0) ∧
    (∀ᶠ X in atTop, 0 < η X ∧ 0 ≤ f X ∧ ∀ M : ℝ, lower X ≤ M → M ≤ X →
      ((bad X X M (η X) seriesFull).card : ℝ) ≤ X*f X) := by
  let η := fun X : ℝ => 2*|g X| + Real.sqrt (Real.sqrt |b X|) + Real.sqrt |t X| + X⁻¹
  let f := fun X : ℝ => 16*Real.sqrt |b X| + 4*Real.sqrt |t X|
  have hgz : Tendsto (fun X => 2*|g X|) atTop (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using hg.abs.const_mul (2:ℝ)
  have hbz : Tendsto (fun X => Real.sqrt |b X|) atTop (𝓝 0) := by
    simpa only [abs_zero,Real.sqrt_zero] using hb.abs.sqrt
  have htz : Tendsto (fun X => Real.sqrt |t X|) atTop (𝓝 0) := by
    simpa only [abs_zero,Real.sqrt_zero] using ht.abs.sqrt
  refine ⟨η,f,?_,?_,?_⟩
  · simpa only [η,Real.sqrt_zero,add_zero] using
      ((hgz.add hbz.sqrt).add htz).add tendsto_inv_atTop_zero
  · simpa only [f,mul_zero,add_zero] using (hbz.const_mul (16:ℝ)).add (htz.const_mul (4:ℝ))
  · filter_upwards [hbudget] with X hX
    have hX₀ : 0 < X := by linarith [hX.1]
    have hη : 0 < η X := by dsimp [η]; positivity
    refine ⟨hη,by dsimp [f]; positivity,?_⟩
    intro M hM hMX
    have hMlog := hX.2.1.trans hM
    have hM₀ : 0 < M := (sq_pos_of_pos (Real.log_pos hX.1)).trans_le hMlog
    obtain ⟨r,u,hp,hr,hu⟩ := hX.2.2 M hM hMX
    have hg' : g X ≤ η X / 2 := by
      dsimp [η]
      linarith [le_abs_self (g X),Real.sqrt_nonneg (Real.sqrt |b X|),
        Real.sqrt_nonneg |t X|,inv_nonneg.mpr hX₀.le]
    have h := tolerance_of_budget hX.1 ⟨hMlog,hMX⟩ hη (fun n hn => (hp n hn).1)
      (fun n hn => (hp n hn).2.trans (by linarith only [mul_le_mul_of_nonneg_right hg' hM₀.le]))
      hr hu
    have hb₁ : Real.sqrt (Real.sqrt |b X|) ≤ η X := by
      dsimp [η]
      linarith [abs_nonneg (g X),Real.sqrt_nonneg |t X|,inv_nonneg.mpr hX₀.le]
    have ht₁ : Real.sqrt |t X| ≤ η X := by
      dsimp [η]
      linarith [abs_nonneg (g X),Real.sqrt_nonneg (Real.sqrt |b X|),inv_nonneg.mpr hX₀.le]
    have hbr : b X / (η X)^2 ≤ Real.sqrt |b X| := by
      apply (div_le_iff₀ (sq_pos_of_pos hη)).2
      calc
        b X ≤ |b X| := le_abs_self _
        _ = Real.sqrt |b X| * (Real.sqrt (Real.sqrt |b X|))^2 := by
          rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.mul_self_sqrt (abs_nonneg _)]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) hb₁ 2) (Real.sqrt_nonneg _)
    have htr : t X / η X ≤ Real.sqrt |t X| := by
      apply (div_le_iff₀ hη).2
      calc
        t X ≤ |t X| := le_abs_self _
        _ = Real.sqrt |t X| * Real.sqrt |t X| := (Real.mul_self_sqrt (abs_nonneg _)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left ht₁ (Real.sqrt_nonneg _)
    apply h.trans
    have heq : 16*(X*M^2*b X)/(η X*M)^2 + 4*(X*t X)/η X =
        X*(16*(b X/(η X)^2)+4*(t X/η X)) := by field_simp
    rw [heq]
    apply mul_le_mul_of_nonneg_left _ hX₀.le
    dsimp [f]
    linarith only [hbr,htr]

/-- The sharp-weight branch of the classical argument. Its analytic conclusion
is the second moment of the Fourier residual for two Mangoldt factors, with the
finite integer model and the completion cost explicit. -/
structure ClassicalAnalyticInputs : Prop where
  explicitFormula : TruncatedExplicitFormula
  zeroDensity : ClassicalZeroInputs
  siegelWalfisz : SiegelWalfiszInput
  vaughan : VaughanInput
  primePowerDeletion : ∃ A : ℝ, 1 ≤ A ∧ ∀ X M : ℝ, 3 ≤ X → 1 ≤ M → M ≤ X →
    ∀ n ∈ evenTargets X X,
      |weightedPairSum (sharpWeight M) n - mangoldtPairSum (sharpWeight M) n| ≤
        A * M * primePowerBudget X M
  seriesEnvelope : ∃ A : ℝ, 1 ≤ A ∧ ∀ X : ℝ, Real.exp (Real.exp 1) ≤ X →
    ∀ n ∈ evenTargets X X, |seriesFull n| ≤ A * Real.log (Real.log X)
  fourierResidual : TruncatedExplicitFormula → ClassicalZeroInputs → SiegelWalfiszInput → VaughanInput →
    ∀ m : ℝ, 0 < 2 - (30/13)*(1-m) → ∀ k : ℕ, 1 ≤ k →
    ∃ P : ℕ, k ≤ P ∧ ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ X : ℝ in atTop,
      let Q := ⌊Real.log X ^ P⌋₊
      let W := Real.log X ^ (2*P)
      ∀ M : ℝ, X^m ≤ M → M ≤ X → 2 ≤ Q ∧ 4*W < M ∧
        ∃ r : ℕ → ℝ,
          MangoldtModelEstimate X M Q W ((Real.log X)^k)⁻¹ A (sharpWeight M) r

private theorem paper7_sharp_mass {M : ℝ} {n : ℕ} (hM : 1 ≤ M) (hn : M ≤ n) :
    0 ≤ discreteWeightMass (sharpWeight M) n ∧
    discreteWeightMass (sharpWeight M) n ≤ M ∧
    |discreteWeightMass (sharpWeight M) n - M| ≤ 1 := by
  classical
  have hMp : 0 ≤ M := by linarith
  have hn₁ : 1 ≤ n := by exact_mod_cast hM.trans hn
  let B := min ⌊M⌋₊ (n - 1)
  have hK : discreteWeightMass (sharpWeight M) n = (B : ℝ) := by
    unfold discreteWeightMass
    change (∑ p ∈ positiveIndices n, if (p:ℝ) ≤ M then (1:ℝ) else 0) = (B:ℝ)
    rw [← Finset.sum_filter]
    have hset : ((positiveIndices n).filter (fun p : ℕ => (p:ℝ) ≤ M)) =
        Finset.Icc 1 B := by
      ext p
      change p ∈ ((Finset.range n).filter (fun j => 1 ≤ j)).filter (fun j : ℕ => (j:ℝ) ≤ M) ↔ _
      simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Icc,B,le_min_iff]
      constructor
      · rintro ⟨⟨hpn,hp₁⟩,hpM⟩
        exact ⟨hp₁,(Nat.le_floor_iff hMp).2 hpM,by omega⟩
      · rintro ⟨hp₁,hpM,hpn⟩
        exact ⟨⟨by omega,hp₁⟩,(Nat.le_floor_iff hMp).1 hpM⟩
    rw [hset,Finset.sum_const, nsmul_eq_mul,Nat.card_Icc, mul_one]
    simp
  have hB₀ : 0 ≤ (B:ℝ) := by positivity
  have hBM : (B:ℝ) ≤ M := by
    exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hMp)
  have hMB : M ≤ (B:ℝ) + 1 := by
    push_cast [B]
    rw [← min_add_add_right]
    apply le_min
    · exact (Nat.lt_floor_add_one M).le
    · rw [Nat.cast_sub hn₁, Nat.cast_one]
      linarith
  rw [hK,abs_of_nonpos (sub_nonpos.mpr hBM)]
  exact ⟨hB₀,hBM,by linarith⟩

private theorem paper7_classical_cut_atTop {m : ℝ} (hm : 0 < m) :
    ∀ᶠ X : ℝ in atTop, paper7Scale X ≤ X^m := by
  have h := (isLittleO_log_rpow_rpow_atTop ((6:ℕ):ℝ) (s := m) hm).tendsto_div_nhds_zero
  have ht := h.eventually_lt_const (show (0:ℝ) < 1 by norm_num)
  filter_upwards [ht,eventually_ge_atTop (Real.exp (Real.exp 1))] with X hX₁ hX
  obtain ⟨hX₂,hL,hℓ,hLL⟩ := paper7_log_bounds hX
  have hp : 0 < X^m := by positivity
  have ht' : (Real.log X)^6 ≤ X^m := by
    rw [Real.rpow_natCast] at hX₁
    exact le_of_lt (by simpa only [one_mul] using (div_lt_iff₀ hp).1 hX₁)
  unfold paper7Scale
  exact (show (Real.log X)^2 * (Real.log (Real.log X))^4 ≤ (Real.log X)^6 from
    calc
      _ ≤ (Real.log X)^2 * (Real.log X)^4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hLL 4) (sq_nonneg _)
      _ = _ := by ring).trans ht'

/-- The same tolerances and exception-count bounds work at every classical
cutoff. This assembly takes no zero-location hypothesis. -/
theorem theorem3_classical (inputs : ClassicalAnalyticInputs) {ε : ℝ} (hε : 0 < ε) :
    ∃ η f : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧ Tendsto f atTop (𝓝 0) ∧
    (∀ᶠ X in atTop, 0 < η X ∧ 0 ≤ f X ∧ ∀ M : ℝ, X^(2/15+ε) ≤ M → M ≤ X →
      ((bad X X M (η X) seriesFull).card : ℝ) ≤ X*f X) := by
  obtain ⟨Z,hZ,hpowers⟩ := inputs.primePowerDeletion
  obtain ⟨B,hB,henv⟩ := inputs.seriesEnvelope
  have hmargin := (classical_density_margin (show (2:ℝ)/15 < 2/15+ε by linarith)).2
  obtain ⟨P,hP,A,hA,harcs⟩ := inputs.fourierResidual inputs.explicitFormula inputs.zeroDensity
    inputs.siegelWalfisz inputs.vaughan (2/15+ε) hmargin 4 (by decide)
  obtain ⟨g,hg,hgcap⟩ := paper7_pp_uniform
  obtain ⟨T,hT,htail⟩ := paper7_global_abs_tail
  let Q := fun X : ℝ => ⌊Real.log X ^ P⌋₊
  let W := fun X : ℝ => Real.log X ^ (2*P)
  let b := fun X : ℝ => A*((Real.log X)^4)⁻¹
  let t := fun X : ℝ => T*(Real.log (2*(Q X:ℝ))/(Q X:ℝ)+Real.log X/X)
  let d := fun X : ℝ => (B+Z)*g X + A*((Real.log X)^P)⁻¹
  have hL := Real.tendsto_log_atTop
  have hLpow : Tendsto (fun X : ℝ => (Real.log X)^P) atTop atTop :=
    (tendsto_pow_atTop (by omega : P ≠ 0)).comp hL
  have hQ : Tendsto (fun X : ℝ => (Q X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_nat_floor_atTop (α := ℝ)).comp hLpow)
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [b,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp hL)).const_mul A
  have ht : Tendsto t atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa only [Real.rpow_one] using (isLittleO_log_rpow_rpow_atTop (1:ℝ)
        (s := (1:ℝ)) (by norm_num)).tendsto_div_nhds_zero
    have hq₁ : Tendsto (fun x : ℝ => Real.log (2*x) / x) atTop (𝓝 0) := by
      have hscale : Tendsto (fun x : ℝ => 2*x) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
      have he := (hlog_div.comp hscale).const_mul (2:ℝ)
      simp only [mul_zero] at he
      refine he.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      simp only [Function.comp_def]
      field_simp
    simpa only [t,mul_zero,add_zero,Function.comp_def] using ((hq₁.comp hQ).add hlog_div).const_mul T
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [d,mul_zero,add_zero,Function.comp_def] using
      (hg.const_mul (B+Z)).add ((tendsto_inv_atTop_zero.comp hLpow).const_mul A)
  refine paper7_count_vanishing (fun X : ℝ => X^(2/15+ε)) d b t hd hb ht ?_
  filter_upwards [harcs,hgcap,eventually_ge_atTop (Real.exp (Real.exp 1)),
    paper7_classical_cut_atTop (show 0 < 2/15+ε by linarith)] with X hAarc hgX hX hm
  obtain ⟨hX₂,hLog,hℓ,_⟩ := paper7_log_bounds hX
  have hLog₀ : 0 < Real.log X := (Real.exp_pos _).trans_le hLog
  have hLog₁ : 1 ≤ Real.log X := (Real.one_lt_exp_iff.2 one_pos).le.trans hLog
  have hsum : (Real.log X)^2 ≤ paper7Scale X := by
    unfold paper7Scale
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hℓ)
  refine ⟨by linarith,hsum.trans hm,?_⟩
  intro M hM hMX
  obtain ⟨hQa,hWa,r,hr⟩ := hAarc M hM hMX
  have hMp : 0 < M := by linarith [hsum.trans (hm.trans hM), sq_pos_of_pos hLog₀]
  have hM₁ : 1 ≤ M := (one_le_pow₀ hLog₁).trans (hsum.trans (hm.trans hM))
  have hQ₂ : 2 ≤ Q X := hQa
  have hW : 0 < W X := by unfold W; positivity
  have hqw : (Q X : ℝ) / W X ≤ ((Real.log X)^P)⁻¹ := by
    calc
      _ ≤ Real.log X ^ P / W X :=
        div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hW.le
      _ = ((Real.log X)^P)⁻¹ := by dsimp [W]; rw [mul_comm 2 P,pow_mul,pow_two]; field_simp
  let u := fun n => |seriesFull n - seriesCut (Q X) n|
  refine ⟨r,u,?_,?_,?_⟩
  · intro n hn
    have hN : M ≤ (n:ℝ) := hMX.trans (paper7_target_mem hn).1
    obtain ⟨hMass₀,hMass,hMass₁⟩ := paper7_sharp_mass hM₁ hN
    have hsub := paper7_compose_weight (K := M) (c := 1) (Q := Q X) (W := W X) hr hn
      (hpowers X M (by linarith [Real.add_one_le_exp (Real.exp 1),Real.exp_one_gt_two]) hM₁ hMX n hn)
      hMass₀ (by simpa only [one_mul] using hMass)
    refine ⟨abs_nonneg _,?_⟩
    rw [rCut_eq_weightedPairSum]
    apply hsub.trans
    have hB₀ : 0 < B := by linarith
    have hZ₀ : 0 < Z := by linarith
    have hMass' := mul_le_mul hMass₁ (henv X hX n hn) (abs_nonneg _) zero_le_one
    rw [one_mul] at hMass'
    have hpp : 0 ≤ primePowerBudget X M := by
      unfold primePowerBudget
      have : 0 ≤ Real.log (2*M) := Real.log_nonneg (by linarith)
      have : 0 ≤ Real.log (Real.log X) := by linarith
      positivity
    have hdM := mul_le_mul_of_nonneg_left (hgX M (hm.trans hM) hMX)
      (show 0 ≤ (B+Z)*M by positivity)
    have hqM := mul_le_mul_of_nonneg_left hqw (show 0 ≤ A*M by positivity)
    have h₀ := mul_nonneg (show 0 ≤ B*M by positivity) hpp
    have h₁ := mul_nonneg (show 0 ≤ Z*M by positivity)
      (show 0 ≤ Real.log (Real.log X)/M by positivity)
    have hre : B*M*(Real.log (Real.log X)/M) = B*Real.log (Real.log X) := by field_simp
    dsimp [u,d]
    rw [← mul_div_assoc] at hqM
    nlinarith only [hMass',hdM,hqM,h₀,h₁,hre]
  · have h := hr.energy
    convert h using 1; dsimp [b]; ring
  · have h := htail X (Q X) hX₂ (by omega)
    convert h using 1
    dsimp [t]
    have : X ≠ 0 := by linarith
    field_simp




private theorem paper7_series_global_mean :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 2 ≤ X →
      (∑ n ∈ evenTargets X X, seriesFull n) ≤ K*X := by
  obtain ⟨A,hA,hA'⟩ := paper7_global_abs_tail
  refine ⟨2+2*A,by positivity,?_⟩
  intro X hX
  have h₁ (n : ℕ) : seriesCut 1 n = 1 := by
    have hRam : ramanujan 1 (n:ℤ) = 1 := by
      simp [ramanujan,e]
    simp [seriesCut,seriesTerm,hRam]
  have hcard : ((evenTargets X X).card:ℝ) ≤ X+1 := by
    have hmul : (((evenTargets X X).filter (fun n => 1 ∣ n)).card:ℝ) ≤ X/(1:ℕ)+1 :=
      multiples_in_window (show 0 ≤ X by linarith)
        (fun n hn => ⟨(paper7_target_mem hn).1,(paper7_target_mem hn).2.1⟩)
        (show 1 ≤ (1:ℕ) by decide)
    simpa only [Nat.one_dvd,Finset.filter_true,Nat.cast_one,div_one] using hmul
  have h := hA' X 1 hX (by decide)
  have hl2 := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)
  have hlX := Real.log_le_sub_one_of_pos (show 0 < X by linarith)
  have hR : A * (X*Real.log 2 + Real.log X) ≤ 2*A*X := by
    have hprod := mul_le_mul_of_nonneg_left (show X*Real.log 2+Real.log X ≤ 2*X by
      nlinarith only [mul_le_mul_of_nonneg_left hl2 (show 0 ≤ X by linarith),hlX]) hA.le
    linarith only [hprod]
  calc
    _ ≤ ∑ n ∈ evenTargets X X, (1+|seriesFull n - seriesCut 1 n|) :=
      Finset.sum_le_sum fun n _ => by rw [h₁]; linarith [le_abs_self (seriesFull n - 1)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul,mul_one]
      push_cast at h
      norm_num at h
      linarith only [hcard,h,hR,hX]

private theorem paper7_mark_series {X K A : ℝ} (hX : 2 ≤ X) (hA : 0 < A)
    (hs : (∑ n ∈ evenTargets X X, seriesFull n) ≤ K*X) :
    let S := evenTargets X X
    let T := S.filter (fun n => A < seriesFull n)
    (T.card:ℝ) ≤ (K/A)*X ∧ ∀ n ∈ S, n ∉ T → 0 ≤ seriesFull n ∧ seriesFull n ≤ A := by
  classical
  intro S T
  have hp (n : ℕ) (hn : n ∈ S) : 0 ≤ seriesFull n := by
    have h := paper7_target_mem hn
    exact (by norm_num : (0:ℝ) ≤ 1/4).trans (series_even_lower_bound
      (Nat.cast_pos.mp (show 0 < (n:ℝ) by linarith [h.1])) h.2.2)
  constructor
  · rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hA).2
    calc
      _ = ∑ _n ∈ T, A := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ n ∈ T, seriesFull n := Finset.sum_le_sum fun n hn => (Finset.mem_filter.mp hn).2.le
      _ ≤ ∑ n ∈ S, seriesFull n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n hn _ => hp n hn)
      _ ≤ _ := hs
  · intro n hn hnt
    exact ⟨hp n hn,le_of_not_gt fun h => hnt (Finset.mem_filter.mpr ⟨hn,h⟩)⟩

private theorem paper7_grid_sum {X M₀ τ : ℝ} (hX : 1 ≤ X) (hM : Real.exp 8 ≤ M₀)
    (hMX : M₀ ≤ X) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    ∃ J : ℕ, X ≤ M₀*(1+τ)^J ∧
      (∑ j ∈ Finset.range (J+1), leadingGoldbachRate X (gridPoint X M₀ τ j)) ≤
        (30/τ+1)*leadingGoldbachRate X M₀ := by
  have hM₀ : 0 < M₀ := (Real.exp_pos _).trans_le hM
  obtain ⟨J,hJ,hJs⟩ := geometric_grid_cover hM₀ hMX hτ
  refine ⟨J+1,hJs.le,?_⟩
  rw [Finset.sum_range_succ,gridPoint,min_eq_left hJs.le,add_mul,one_mul]
  apply add_le_add _ (leading_rate_antitone (Real.log_nonneg hX) (by
    have h₁ := Real.exp_le_exp.mpr (show (4:ℝ) ≤ 8 by norm_num)
    nlinarith [h₁,hM,hM₀]) hMX)
  have hs := geometric_grid_budget_sum hX hM hτ hτ₁ (J+1)
  have hid : ∀ j ∈ Finset.range (J+1),
      gridPoint X M₀ τ j = M₀ * (1+τ)^j := by
    intro j hj
    unfold gridPoint
    apply min_eq_right
    apply le_trans _ hJ
    gcongr
    · linarith
    · exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  calc
    _ = ∑ j ∈ Finset.range (J+1), leadingGoldbachRate X (M₀ * (1+τ)^j) :=
      Finset.sum_congr rfl fun j hj => by rw [hid j hj]
    _ ≤ _ := by simpa only [leadingGoldbachRate, mul_div_assoc] using hs

private theorem paper7_common_grid {X M₀ τ η A K : ℝ}
    (hX : 1 ≤ X) (hM : Real.exp 8 ≤ M₀) (hMX : M₀ ≤ X)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (T : Finset ℕ) (hs : ∀ n ∈ evenTargets X X, n ∉ T → 0 ≤ seriesFull n ∧ seriesFull n ≤ A)
    (hbudget : ∀ M ∈ Set.Icc M₀ X, ∃ B : Finset ℕ,
      (B.card:ℝ) ≤ K*X*leadingGoldbachRate X M ∧
      ∀ n ∈ evenTargets X X, n ∉ T → n ∉ B →
        |rCut M n-M*seriesFull n| ≤ η*M) :
    ∃ E : Finset ℕ, E ⊆ evenTargets X X ∧
      (E.card:ℝ) ≤ (T.card:ℝ)+K*X*((30/τ+1)*leadingGoldbachRate X M₀) ∧
      ∀ n ∈ evenTargets X X, n ∉ E → ∀ M ∈ Set.Icc M₀ X,
        |rCut M n-M*seriesFull n| ≤ ((1+τ)*η+τ*A)*M := by
  classical
  have hM₀ : 0 < M₀ := (Real.exp_pos _).trans_le hM
  obtain ⟨J,hJ,hJsum⟩ := paper7_grid_sum hX hM hMX hτ hτ₁
  have hex (j : ℕ) : ∃ B : Finset ℕ,
      (B.card:ℝ) ≤ K*X*leadingGoldbachRate X (gridPoint X M₀ τ j) ∧
      ∀ n ∈ evenTargets X X, n ∉ T → n ∉ B →
        |rCut (gridPoint X M₀ τ j) n-gridPoint X M₀ τ j*seriesFull n| ≤
          η*gridPoint X M₀ τ j := by
    apply hbudget
    refine ⟨le_min hMX ?_,min_le_left _ _⟩
    exact le_mul_of_one_le_right hM₀.le (one_le_pow₀ (by linarith))
  choose B hB hgood using hex

  let S := evenTargets X X
  obtain ⟨E,hE,hsize,hprop⟩ := uniform_exception_grid hM₀ hMX hτ.le hη hJ
    (S \ T) ∅ B seriesFull
    (fun n hn _ => hs n (Finset.mem_sdiff.mp hn).1 (Finset.mem_sdiff.mp hn).2)
    (fun j _ n hn hmem => hgood j n (Finset.mem_sdiff.mp hn).1 (Finset.mem_sdiff.mp hn).2 hmem)
  let U := S ∩ (T ∪ E)
  refine ⟨U,Finset.inter_subset_left,?_,?_⟩
  · have hcard : (U.card:ℝ) ≤ (T.card:ℝ) + (E.card:ℝ) := by
      exact_mod_cast (Finset.card_le_card
        (Finset.inter_subset_right : U ⊆ T ∪ E)).trans (Finset.card_union_le _ _)
    have hEcard : (E.card:ℝ) ≤ ∑ j ∈ Finset.range (J+1), ((B j).card:ℝ) := by
      simp only [Finset.card_empty,zero_add] at hsize
      exact_mod_cast hsize
    calc
      _ ≤ _ := hcard
      _ ≤ (T.card:ℝ)+∑ j ∈ Finset.range (J+1),
          K*X*leadingGoldbachRate X (gridPoint X M₀ τ j) :=
        add_le_add (le_refl _) (hEcard.trans (Finset.sum_le_sum fun j _ => hB j))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hJsum (show 0 ≤ K*X by positivity))
  · intro n hn hnot
    exact hprop n
      (Finset.mem_sdiff.mpr ⟨hn,fun h => hnot (Finset.mem_inter.mpr ⟨hn,Finset.mem_union_left _ h⟩)⟩)
      (fun h => hnot (Finset.mem_inter.mpr ⟨hn,Finset.mem_union_right _ h⟩))




private theorem paper7_global_bracket_count (inputs : GlobalAnalyticInputs)
    (grh : DirichletGRH) {B η : ℝ} (hB : 0 < B) (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X in atTop, ∀ M : ℝ, paper7Scale X ≤ M → M ≤ X →
      ∀ T : Finset ℕ, (∀ n ∈ evenTargets X X, n ∉ T → |seriesFull n| ≤ B) →
      ∃ R : Finset ℕ, (R.card:ℝ) ≤ K*X*leadingGoldbachRate X M ∧
        ∀ n ∈ evenTargets X X, n ∉ T → n ∉ R →
          |rCut M n - M*seriesFull n| ≤ η*M := by
  obtain ⟨A,hA,hmodel⟩ := inputs.bracketModel inputs.explicitFormula inputs.lp grh
  obtain ⟨Z,hZ,hpowers⟩ := inputs.primePowerDeletion
  obtain ⟨C,hC,htail⟩ := paper7_global_abs_tail
  obtain ⟨g,hg,hgcap⟩ := paper7_pp_uniform
  let V := max 8 (64*A*B/η)
  let D := 1 + Real.log V + 64*A/η
  let δ := Real.exp (1-D)
  let κ := (8*D)⁻¹
  let K₁ := 1+D+4/κ^2
  let K₂ := 2/κ+1
  let K := 64*A*K₁/η^2+8*C*K₂/η
  have hAp : 0 < A := by linarith
  have hZp : 0 < Z := by linarith
  have hV : 8 ≤ V := le_max_left _ _
  have hVp : 0 < V := by linarith
  have hDp : 0 < D := by
    dsimp [D]
    have := Real.log_nonneg (show 1 ≤ V by linarith)
    positivity
  have hD : 1 ≤ D := by
    dsimp [D]
    have := Real.log_nonneg (show 1 ≤ V by linarith)
    linarith [show 0 ≤ 64*A/η by positivity]
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκ₁ : κ ≤ 1 := (inv_le_one₀ (by positivity)).2 (by linarith)
  have hδ : 0 < δ := Real.exp_pos _
  have hδV : δ ≤ V⁻¹ := by
    change Real.exp (1-D) ≤ V⁻¹
    rw [← Real.exp_log hVp, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    dsimp [D]
    linarith [show 0 ≤ 64*A/η by positivity]
  have hδ₈ : δ ≤ 1/8 := hδV.trans (by
    rw [one_div]; exact inv_anti₀ (by norm_num) hV)
  have hδsmall : A*B*δ ≤ η/64 := by
    have hr : A*B*δ ≤ A*B*V⁻¹ := mul_le_mul_of_nonneg_left hδV (by positivity)
    apply hr.trans
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hVp).2 (by
      have h := (div_le_iff₀ hη).1 (le_max_right (8:ℝ) (64*A*B/η))
      nlinarith only [h])
  have hDeq : 1 + Real.log δ⁻¹ = D := by rw [Real.log_inv]; dsimp [δ]; rw [Real.log_exp]; ring
  have hSmallD : A / D^2 ≤ η/64 := by
    apply (div_le_iff₀ (sq_pos_of_pos hDp)).2
    have hD' : 64*A/η ≤ D := by
      dsimp [D]
      linarith [Real.log_nonneg (show 1 ≤ V by linarith)]
    have h := (div_le_iff₀ hη).1 hD'
    have hd := mul_le_mul_of_nonneg_right hD (show 0 ≤ D by linarith)
    have hd' := mul_le_mul_of_nonneg_left hd hη.le
    nlinarith only [h,hd']
  refine ⟨K,by dsimp [K,K₁,K₂]; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1)),
    Real.tendsto_log_atTop.eventually_ge_atTop (max δ⁻¹ (64*A*B/η)),
    paper7_fixed_grid_guards hκ hDp, hgcap,
    hg.eventually_lt_const (show 0 < η/(64*Z) by positivity)] with X hX hlog hguard hcap hpg
  intro M hM hMX T hT
  obtain ⟨hX₂,hL,hℓ,_⟩ := paper7_log_bounds hX
  have hMlog : (Real.log X)^2 ≤ M :=
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hℓ)).trans hM
  have hL₁ : 1 ≤ Real.log X := (Real.one_lt_exp_iff.2 one_pos).le.trans hL
  have hLM : Real.log X ≤ M := by
    nlinarith only [mul_le_mul_of_nonneg_right hL₁ (show 0 ≤ Real.log X by linarith),hMlog]
  have hM₁ : 1 ≤ M := hL₁.trans hLM
  have hMp : 0 < M := by linarith
  have hδM : M⁻¹ ≤ δ := (inv_le_comm₀ hMp hδ).2 (by
    exact (le_max_left _ _).trans (hlog.trans hLM))
  let Q := ⌊κ*Real.sqrt M⌋₊
  let W := Real.sqrt M*D/8
  obtain ⟨hQ,hW⟩ := hguard M hMlog
  have hQcap : (Q:ℝ) ≤ Real.sqrt M/(8*D) := by
    apply (Nat.floor_le (by positivity : 0 ≤ κ*Real.sqrt M)).trans
    dsimp [κ]
    ring_nf
    rfl
  have hqw : A*M*(Q:ℝ)/W ≤ η*M/64 := by
    have hWp : 0 < W := by dsimp [W]; positivity
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQcap
      (show 0 ≤ A*M by positivity)) hWp.le).trans
    rw [show A*M*(Real.sqrt M/(8*D))/W = (A/D^2)*M by
      dsimp [W]; field_simp [Real.sqrt_ne_zero'.2 hMp, hDp.ne']]
    linarith only [mul_le_mul_of_nonneg_right hSmallD hMp.le]
  have hδBound : A*B*(δ*M+1) ≤ η*M/32 := by
    have ha := mul_le_mul_of_nonneg_right hδsmall hMp.le
    have hb := (div_le_iff₀ hη).1 ((le_max_right δ⁻¹ _).trans (hlog.trans hLM))
    nlinarith only [ha,hb]
  have hpp : Z*M*primePowerBudget X M ≤ η*M/64 := by
    have h1 : primePowerBudget X M ≤ g X := by
      linarith only [hcap M hM hMX, show 0 ≤ Real.log (Real.log X)/M by positivity]
    calc
      _ ≤ Z*M*(η/(64*Z)) := mul_le_mul_of_nonneg_left (h1.trans hpg.le) (by positivity)
      _ = _ := by field_simp
  have hm := hmodel X M δ Q hX hMlog hMX hδM hδ hδ₈
  rw [hDeq] at hm
  obtain ⟨l,u,hlu,hmods⟩ := hm hQ hQcap hW
  have hw (b : Bool) : ∃ r : ℕ → ℝ,
    (∀ n ∈ evenTargets X X, n ∉ T →
      |weightedPairSum (if b then l else u) n-M*seriesFull n| ≤
        |r n|+2*M*|seriesFull n-seriesCut Q n|+η*M/2) ∧
    (∑ n ∈ evenTargets X X, (r n)^2) ≤ A*X*M^2*globalBudget X M Q D := by
    obtain ⟨hw,hm,r,hr⟩ := hmods b
    refine ⟨r,?_,hr.energy⟩
    intro n hn hnT
    apply (paper7_compose_weight (K := M) (c := 2) (W := W) hr hn
      (hpowers X M _ (by linarith [Real.add_one_le_exp (Real.exp 1),Real.exp_one_gt_two])
        hM₁ hMX hw n hn) (hm n hn).1 (hm n hn).2.1).trans
    have hmass := mul_le_mul (hm n hn).2.2 (hT n hn hnT) (abs_nonneg _) (by positivity)
    nlinarith only [hmass,hδBound,hqw,hpp,show 0 ≤ η*M by positivity]
  obtain ⟨r₁,h₁,hr₁⟩ := hw true
  obtain ⟨r₂,h₂,hr₂⟩ := hw false
  simp only [ite_true] at h₁
  simp only [Bool.false_eq_true,ite_false] at h₂
  let R := bad X X M η seriesFull \ T
  let r := fun n => |r₁ n|+|r₂ n|
  let t := fun n => 2*|seriesFull n-seriesCut Q n|
  refine ⟨R,?_,?_⟩
  · have hRS : R ⊆ evenTargets X X :=
      (Finset.sdiff_subset : R ⊆ bad X X M η seriesFull).trans (Finset.filter_subset _ _)
    have hmark : ∀ n ∈ R, η*M/4 < |r n| ∨ η/4 < t n := by
      intro n hn
      obtain ⟨hnBad,hnT⟩ := Finset.mem_sdiff.mp hn
      have hnS := hRS hn
      have hb := bracket_rCut (M := M) (N := n) (fun p => (hlu p).1) (fun p => (hlu p).2)
      have hL := (neg_le_abs (weightedPairSum l n-M*seriesFull n)).trans (h₁ n hnS hnT)
      have hU := (le_abs_self (weightedPairSum u n-M*seriesFull n)).trans (h₂ n hnS hnT)
      have hbad := (Finset.mem_filter.mp hnBad).2
      have hpoint : |rCut M n-M*seriesFull n| ≤ r n+M*t n+η*M/2 := by
        apply abs_le.2
        dsimp [r,t]
        constructor <;> linarith only [hb.1,hb.2,hL,hU,abs_nonneg (r₁ n),abs_nonneg (r₂ n)]
      by_contra! he
      have ht := mul_le_mul_of_nonneg_left he.2 hMp.le
      have hrle : r n ≤ η*M/4 := (le_abs_self _).trans he.1
      linarith only [hpoint,hbad,hrle,ht]
    have hcard := card_le_two_moments hRS hMp hη
      (fun n _ => (show 0 ≤ t n by dsimp [t]; positivity)) hmark
    obtain ⟨hb,ht⟩ := paper7_sqrt_mesh_bounds hX hMlog hMX hκ hκ₁ hD hQ
    have hr : ∑ n ∈ evenTargets X X, (r n)^2 ≤
        4*(A*X*M^2)*(K₁*leadingGoldbachRate X M) := by
      calc
        _ ≤ ∑ n ∈ evenTargets X X, 2*((r₁ n)^2 + (r₂ n)^2) := by
          apply Finset.sum_le_sum
          intro n _
          dsimp [r]
          nlinarith only [sq_nonneg (|r₁ n|-|r₂ n|),sq_abs (r₁ n),sq_abs (r₂ n)]
        _ ≤ 4*(A*X*M^2)*globalBudget X M Q D := by
          rw [← Finset.mul_sum,Finset.sum_add_distrib]; linarith only [hr₁,hr₂]
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
    have hr' := div_le_div_of_nonneg_right hr (sq_nonneg (η*M/4))
    have htail' : ∑ n ∈ evenTargets X X, t n ≤ 2*(C*X)*(K₂*leadingGoldbachRate X M) := by
      simp only [t,← Finset.mul_sum,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (htail X Q hX₂ (by omega)).trans
      rw [show C*(X*Real.log (2*(Q:ℝ))/Q+Real.log X) =
        C*X*(Real.log (2*(Q:ℝ))/Q+Real.log X/X) by
          have : X ≠ 0 := by linarith
          field_simp]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ C*X)
    have htail'' := div_le_div_of_nonneg_right htail' (show 0 ≤ η/4 by positivity)
    apply hcard.trans
    calc
      _ ≤ _ := add_le_add hr' htail''
      _ = _ := by dsimp [K]; field_simp; ring
  · intro n hn hnT hnR
    exact le_of_not_gt fun h => hnR (Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨hn,h⟩,hnT⟩)



private theorem paper7_choose_common_sets (M₀ : ℝ → ℝ)
    (hsmall : ∀ u : ℝ, 0 < u → ∀ᶠ X in atTop, ∃ E : Finset ℕ,
      E ⊆ evenTargets X X ∧ (E.card:ℝ) ≤ X*u ∧
      ∀ n ∈ evenTargets X X, n ∉ E → ∀ M ∈ Set.Icc (M₀ X) X,
        |rCut M n-M*seriesFull n| ≤ u*M) :
    ∃ E : ℝ → Finset ℕ, ∃ η : ℝ → ℝ,
      (∀ X, E X ⊆ evenTargets X X) ∧
      Tendsto (fun X => ((E X).card:ℝ)/X) atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ X in atTop, ∀ n ∈ evenTargets X X, n ∉ E X → ∀ M ∈ Set.Icc (M₀ X) X,
        |rCut M n-M*seriesFull n| ≤ η X*M := by
  classical
  let Predicate := fun (X : ℝ) (k : ℕ) (E : Finset ℕ) =>
    E ⊆ evenTargets X X ∧ (E.card:ℝ) ≤ X*(1/(k+1:ℝ)) ∧
    ∀ n ∈ evenTargets X X, n ∉ E → ∀ M ∈ Set.Icc (M₀ X) X,
      |rCut M n-M*seriesFull n| ≤ (1/(k+1:ℝ))*M
  let P := fun (X : ℝ) (k : ℕ) => ∃ E : Finset ℕ, Predicate X k E
  let j := fun X : ℝ => Nat.findGreatest (P X) ⌊X⌋₊
  let η := fun X : ℝ => 1 / (j X + 1 : ℝ)
  have hsmall' (k : ℕ) : ∀ᶠ X in atTop, P X k :=
    hsmall _ (show 0 < 1 / ((k:ℝ)+1) by positivity)
  have hj : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k:ℝ),hsmall' k] with X hX hk
    exact Nat.le_findGreatest (Nat.le_floor hX) hk
  have hj' : ∀ᶠ X in atTop, P X (j X) := by
    filter_upwards [hsmall' 0] with X hX
    exact Nat.findGreatest_spec (Nat.zero_le _) hX
  have hη : Tendsto η atTop (𝓝 0) := by
    have h : Tendsto (fun X : ℝ => (j X : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop.comp hj)
    simpa only [η,one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp h
  let E (X : ℝ) := if hp : P X (j X) then Classical.choose hp else ∅
  have hgood : ∀ᶠ X in atTop, Predicate X (j X) (E X) := by
    filter_upwards [hj'] with X hX
    simp only [E,dite_eq_left hX]
    exact Classical.choose_spec hX
  refine ⟨E,η,?_,?_,hη,?_⟩
  · intro X
    by_cases hX : P X (j X)
    · simpa only [E,dite_eq_left hX] using (Classical.choose_spec hX).1
    · simp only [E,dite_eq_right hX,Finset.empty_subset]
  · apply squeeze_zero' _ _ hη
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with X hX
      positivity
    · filter_upwards [hgood,eventually_gt_atTop (0:ℝ)] with X hG hX
      exact (div_le_iff₀ hX).2 (by simpa only [mul_comm X] using hG.2.1)
  · filter_upwards [hgood] with X hX
    exact hX.2.2

/-- A common set of retained targets for every real cutoff in the full
admissible range. The set is chosen before quantifying over M. -/
theorem theorem1_global_of_grh (inputs : GlobalAnalyticInputs)
    (grh : DirichletGRH) (M₀ : ℝ → ℝ)
    (hupper : ∀ᶠ X in atTop, M₀ X ≤ X)
    (hwide : Tendsto (fun X => M₀ X / ((Real.log X)^2*
      (Real.log (Real.log X))^4)) atTop atTop) :
    ∃ E : ℝ → Finset ℕ, ∃ η : ℝ → ℝ,
      (∀ X, E X ⊆ evenTargets X X) ∧
      Tendsto (fun X => ((E X).card:ℝ)/X) atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ X in atTop, ∀ n ∈ evenTargets X X, n ∉ E X → ∀ M ∈ Set.Icc (M₀ X) X,
        |rCut M n-M*seriesFull n| ≤ η X*M := by
  classical
  apply paper7_choose_common_sets M₀
  intro ε hε
  obtain ⟨A,hA,hMean⟩ := paper7_series_global_mean
  obtain ⟨D,g,_,hg,hRates⟩ := leading_budget_vanishes M₀ hwide
  let B := 1+4*A/ε
  let η := ε/4
  let τ := min 1 (ε/(4*B))
  have hB : 0 < B := by dsimp [B]; positivity
  have hη : 0 < η := by positivity
  have hτ : 0 < τ := lt_min one_pos (by positivity)
  have hτ₁ : τ ≤ 1 := min_le_left _ _
  have hτB : τ*B ≤ ε/4 := by
    apply (le_div_iff₀ hB).1
    rw [show (ε/4)/B = ε/(4*B) by ring]
    exact min_le_right _ _
  obtain ⟨K,hK,hcount⟩ := paper7_global_bracket_count inputs grh hB hη
  let G := K*(30/τ+1)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hg' : Tendsto (fun X => G*g X) atTop (𝓝 0) := by simpa only [mul_zero] using hg.const_mul G
  filter_upwards [hcount,hRates,hupper,hwide.eventually_ge_atTop 1,
    eventually_ge_atTop (Real.exp (Real.exp 1)),
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 8),
    hg'.eventually_lt_const (show (0:ℝ) < ε/2 by positivity)]
    with X hcount hR hupper hwide hX hLarge hgX
  obtain ⟨hX₂,hL,hℓ,_⟩ := paper7_log_bounds hX
  have hM₀ : paper7Scale X ≤ M₀ X := by
    have hLp : 0 < Real.log X := (Real.exp_pos _).trans_le hL
    have hℓp : 0 < Real.log (Real.log X) := zero_lt_one.trans_le hℓ
    have hp : 0 < paper7Scale X := by unfold paper7Scale; positivity
    simpa only [one_mul] using (le_div_iff₀ hp).1 hwide
  have hM₀e : Real.exp 8 ≤ M₀ X := by
    have hL₁ : 1 ≤ Real.log X := (Real.one_lt_exp_iff.2 one_pos).le.trans hL
    have hLQ : (Real.log X)^2 ≤ paper7Scale X := by
      unfold paper7Scale
      exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hℓ)
    have h := mul_le_mul_of_nonneg_right hL₁ (show 0 ≤ Real.log X by linarith)
    exact hLarge.trans ((show Real.log X ≤ (Real.log X)^2 by nlinarith only [h]).trans (hLQ.trans hM₀))
  let S := evenTargets X X
  let T := S.filter (fun n => B < seriesFull n)
  obtain ⟨hT,hBnd⟩ := paper7_mark_series hX₂ hB (hMean X hX₂)
  have hBnd' : ∀ n ∈ evenTargets X X, n ∉ T → |seriesFull n| ≤ B := by
    intro n hn hnot
    obtain ⟨h₁,h₂⟩ := hBnd n hn hnot
    rw [abs_of_nonneg h₁]
    exact h₂
  obtain ⟨E,hE,hSize,hGood⟩ := paper7_common_grid (show 1 ≤ X by linarith)
    hM₀e hupper hτ hτ₁ hη.le hK T hBnd
    (fun M hM => hcount M (hM₀.trans hM.1) hM.2 T hBnd')
  refine ⟨E,hE,?_,?_⟩
  · have h₁ : A/B ≤ ε/4 := by
      apply (div_le_iff₀ hB).2
      dsimp [B]
      have h := div_mul_cancel₀ (4*A) hε.ne'
      nlinarith only [h,hε]
    have hT' := hT.trans (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ X by linarith))
    have hF₀ : 0 ≤ leadingGoldbachRate X (M₀ X) := by
      unfold leadingGoldbachRate
      have : 0 ≤ Real.log X := by linarith [Real.exp_pos (1:ℝ)]
      positivity
    have hF₁ : leadingGoldbachRate X (M₀ X) ≤ g X := by
      exact (le_mul_of_one_le_left hF₀ hR.1).trans (hR.2.2 _ le_rfl)
    have hGe : G*leadingGoldbachRate X (M₀ X) ≤ ε/2 :=
      (mul_le_mul_of_nonneg_left hF₁ hG).trans hgX.le
    have h₂ := mul_le_mul_of_nonneg_left hGe (show 0 ≤ X by linarith)
    dsimp [G] at h₂
    nlinarith only [hSize,hT',h₂,show 0 ≤ X*ε by positivity]
  · intro n hn hnot M hM
    have hcoef : (1+τ)*η+τ*B ≤ ε := by
      have hτ' := mul_le_mul_of_nonneg_right hτ₁ hη.le
      dsimp [η] at *
      linarith only [hτ',hτB,hε]
    have hMp : 0 ≤ M := ((Real.exp_pos _).le.trans hM₀e).trans hM.1
    exact (hGood n hn hnot M hM).trans (mul_le_mul_of_nonneg_right hcoef hMp)

end

noncomputable section

/-! ## Prescribed-window reductions -/

/-- Normalized second moment over all even targets of a closed window. -/
def binaryWindowVariance (X H M : ℝ) : ℝ :=
  (∑ n ∈ evenTargets X H, (rCut M n - M * seriesFull n)^2) / (H * M^2)

private theorem evenTargets_data {X H : ℝ} {n : ℕ} (hn : n ∈ evenTargets X H) :
    X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + H ∧ Even n :=
  (Finset.mem_filter.mp hn).2

private theorem evenTargets_intro {X H : ℝ} {n : ℕ}
    (h₁ : X ≤ (n : ℝ)) (h₂ : (n : ℝ) ≤ X+H) (he : Even n) : n ∈ evenTargets X H :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h₂)), h₁, h₂, he⟩

private theorem evenTargets_card_bound (X H : ℝ) (hH : 0 ≤ H) :
    ((evenTargets X H).card : ℝ) ≤ H+1 := by
  simpa using (multiples_in_window (S := evenTargets X H) (d := 1) hH
    (fun _ hn => ⟨(evenTargets_data hn).1, (evenTargets_data hn).2.1⟩) (by decide))

/-- Fourier coefficient on one period, with both real and imaginary parts retained. -/
def windowFourierCoeff (F : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ α in (0 : ℝ)..1, F α * e (-(n : ℝ) * α)

/-- Partner sum in §4.2. The exponent compensates for the short sum's damping. -/
def projectionPartner (U h M : ℝ) (v : ℕ → ℝ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊U+h⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * (v n : ℂ) *
    (Real.exp (-((n : ℝ)-U)/M) : ℂ) * e (α*n)

/-- The Farey-cell piecewise main model for the short exponentially damped sum. -/
def projectionFareyMain (M : ℝ) (c : ℝ → RatCenter) (α : ℝ) : ℂ :=
  let r := c α
  (ArithmeticFunction.moebius r.q : ℂ) / (r.q.totient : ℂ) /
    (Complex.exp ((1/M : ℝ) - (2*Real.pi*wrap (α-r.val) : ℝ)*Complex.I) - 1)

/-- The error term [E_A B]_n of (17), after removing the common damping. -/
def projectionFourierError (U h M : ℝ) (v : ℕ → ℝ)
    (c : ℝ → RatCenter) (n : ℕ) : ℝ :=
  Real.exp (((n : ℝ)-U)/M) *
    (windowFourierCoeff (fun α =>
      (dampedCharacterSum (1 : DirichletCharacter ℂ 1) M α -
        projectionFareyMain M c α) * projectionPartner U h M v α) n).re

/-- The completed model discrepancy (19) with its residue-class model subtracted. -/
def projectionArithmeticError (U h : ℝ) (Q : ℕ) (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ q ∈ Finset.Icc 1 Q, (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) *
     ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
       e (-(a : ℝ)*n/q) *
       (∑ j ∈ Finset.Icc 1 ⌊U+h⌋₊, (v j : ℂ) *
         ((ArithmeticFunction.vonMangoldt j : ℂ) * e ((a : ℝ)*j/q) -
          (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)))).re

private def windowSmallError (X : ℝ) : ℝ :=
  (Real.log X)⁻¹ + (Real.log X)^20 / Real.sqrt X

/-- Imported §4.2 estimates for the two individual Fourier terms. The
pointwise remainder records geometric completion, the mass adjustment and
prime-power deletion; the infinite singular-series tail is treated separately. -/
structure ShortProjectionInputs : Prop where
  lp : LPCharacterMeanSquare
  explicitFormula : SmoothedExplicitFormula
  grhPrefix : GRHPrefixInput
  brunTitchmarsh : BrunTitchmarshInput
  bounds : LPCharacterMeanSquare → SmoothedExplicitFormula → GRHPrefixInput →
    BrunTitchmarshInput → AdditiveLargeSieveInput → DirichletGRH →
    ∃ C X₀ : ℝ, 0 < C ∧ Real.exp 2 ≤ X₀ ∧
    ∀ X U h M : ℝ, X₀ ≤ X → X ≤ U → U+h ≤ 2*X → 4 ≤ h →
      h ≤ (Real.log X)^9 → Real.sqrt X ≤ M → M ≤ X →
      h * (Real.log X)^3 ≤ M / 2 →
      ∃ (v : ℕ → ℝ) (c : ℝ → RatCenter),
        (∀ j, 0 ≤ v j ∧ v j ≤ 1 ∧ ((j : ℝ) < U-M ∨ U+h < j → v j = 0)) ∧
        (∀ α, (c α).q ≤ ⌊Real.sqrt h⌋₊ ∧
          |wrap (α-(c α).val)| ≤ 1/(((c α).q : ℝ) * (⌊Real.sqrt h⌋₊ : ℕ))) ∧
        (∑ n ∈ evenTargets U h, projectionFourierError U h M v c n ^ 2) ≤
          C * (h*M^2) * ((Real.log X)^3 / Real.sqrt h) ∧
        (∑ n ∈ evenTargets U h, projectionArithmeticError U h ⌊Real.sqrt h⌋₊ v n ^ 2) ≤
          C * (h*M^2) * (X*(Real.log X)^2*(Real.log (Real.log X))^3/M^2 +
            windowSmallError X ^ 2) ∧
        ∀ n ∈ evenTargets U h,
          |rCut M n - M * seriesCut ⌊Real.sqrt h⌋₊ n -
            projectionFourierError U h M v c n -
            projectionArithmeticError U h ⌊Real.sqrt h⌋₊ v n| ≤ C*M*windowSmallError X

private def projectionBudget (X h M : ℝ) : ℝ :=
  (Real.log X)^3 / Real.sqrt h +
  X*(Real.log X)^2*(Real.log (Real.log X))^3/M^2 +
  windowSmallError X ^ 2 + 1/Real.sqrt h + (Real.log X)^2/h

private theorem square_le_four_terms {x a b c t : ℝ}
    (ht : 0 ≤ t) (h : |x-a-b-c| ≤ t) :
    x^2 ≤ 4*(a^2+b^2+c^2+t^2) := by
  have hsq : (x-a-b-c)^2 ≤ t^2 := by
    rw [← sq_abs (x-a-b-c)]
    exact (sq_le_sq₀ (abs_nonneg _) ht).mpr h
  nlinarith only [hsq, sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c),
    sq_nonneg (a-(x-a-b-c)), sq_nonneg (b-(x-a-b-c)), sq_nonneg (c-(x-a-b-c))]

private def WindowSeriesL2 (C : ℝ) : Prop :=
  ∀ (S : Finset ℕ) (X U h : ℝ) (Q : ℕ),
    2 ≤ X → X ≤ U → U+h ≤ 2*X → 1 ≤ h → 1 ≤ Q →
    (∀ n ∈ S, U ≤ (n : ℝ) ∧ (n : ℝ) ≤ U+h) →
    Real.sqrt ((∑ n ∈ S, |seriesFull n-seriesCut Q n|^2)/h) ≤
      C * (1/Real.sqrt (Q : ℝ) + Real.log X/Real.sqrt h)

private theorem shortLocalMoment (inputs : ShortProjectionInputs) (grh : DirichletGRH)
    {A : ℝ} (hA : 0 < A) (tail : WindowSeriesL2 A) :
    ∃ C X₀ : ℝ, 0 < C ∧ Real.exp 2 ≤ X₀ ∧
    ∀ X U h M : ℝ, X₀ ≤ X → X ≤ U → U+h ≤ 2*X → 4 ≤ h →
      h ≤ (Real.log X)^9 → Real.sqrt X ≤ M → M ≤ X → h*(Real.log X)^3 ≤ M/2 →
      (∑ n ∈ evenTargets U h, (rCut M n-M*seriesFull n)^2) ≤
        C * (h*M^2) * projectionBudget X h M := by
  classical
  obtain ⟨B, X₀, hB, hX₀, hb⟩ := inputs.bounds inputs.lp inputs.explicitFormula
    inputs.grhPrefix inputs.brunTitchmarsh additive_large_sieve_input grh
  refine ⟨4*(B+4*A^2+2*B^2), X₀, by positivity, hX₀, ?_⟩
  intro X U h M hX hXU hUh hh hhl hMs hMX hhM
  obtain ⟨v, c, _, _, hF, hP, hPoint⟩ := hb X U h M hX hXU hUh hh hhl hMs hMX hhM
  have hXp : 2 ≤ X := by
    have := Real.add_one_le_exp (2 : ℝ)
    linarith only [this, hX₀, hX]
  have hL := Real.log_nonneg (show 1 ≤ X by linarith)
  have hh0 : 0 < h := by linarith
  have hM : 0 < M := (Real.sqrt_pos.2 (by linarith)).trans_le hMs
  have hE : 0 ≤ windowSmallError X := by unfold windowSmallError; positivity
  let S := evenTargets U h
  let Q : ℕ := ⌊Real.sqrt h⌋₊
  have hsq : 2 ≤ Real.sqrt h := by exact Real.le_sqrt_of_sq_le (by linarith)
  have hQ : 1 ≤ Q := Nat.le_floor (by push_cast; linarith)
  have hQpos : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hQapprox : Real.sqrt h / 2 ≤ (Q : ℝ) := by
    have := Nat.lt_floor_add_one (Real.sqrt h)
    dsimp [Q]
    linarith
  have hQt : 1 / (Q : ℝ) ≤ 2 / Real.sqrt h := by
    apply (div_le_div_iff₀ hQpos (by positivity)).mpr
    linarith
  have ht0 := tail S X U h Q hXp hXU hUh (by linarith) hQ
    (fun n hn => ⟨(evenTargets_data hn).1, (evenTargets_data hn).2.1⟩)
  let F : ℕ → ℝ := projectionFourierError U h M v c
  let P : ℕ → ℝ := projectionArithmeticError U h Q v
  let T : ℕ → ℝ := fun n => M*(seriesCut Q n-seriesFull n)
  let a : ℝ := (Real.log X)^3 / Real.sqrt h
  let b : ℝ := X*(Real.log X)^2*(Real.log (Real.log X))^3/M^2
  let d : ℝ := 1/Real.sqrt h + (Real.log X)^2/h
  have hloglog : 0 ≤ Real.log (Real.log X) := by
    apply Real.log_nonneg
    have := Real.log_le_log (Real.exp_pos 2) (hX₀.trans hX)
    rw [Real.log_exp] at this
    linarith
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb' : 0 ≤ b := by dsimp [b]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hSm : 0 ≤ h*M^2 := by positivity
  have hF' : (∑ n ∈ S, F n^2) ≤ B*(h*M^2)*a := hF
  have hP' : (∑ n ∈ S, P n^2) ≤ B*(h*M^2)*(b+windowSmallError X^2) := hP
  have ht : (∑ n ∈ S, T n^2) ≤ 4*A^2*(h*M^2)*d := by
    let V := ∑ n ∈ S, |seriesFull n-seriesCut Q n|^2
    have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hs : V/h ≤ (A * (1/Real.sqrt (Q:ℝ)+Real.log X/Real.sqrt h))^2 := by
      change Real.sqrt (V/h) ≤ _ at ht0
      rw [← Real.sq_sqrt (div_nonneg hV hh0.le)]
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr ht0
    have hss : (1/Real.sqrt (Q:ℝ)+Real.log X/Real.sqrt h)^2 ≤ 4*d := by
      have hh₁ : (1/Real.sqrt (Q:ℝ))^2 = 1/(Q:ℝ) := by
        rw [div_pow, Real.sq_sqrt hQpos.le, one_pow]
      have hh₂ : (Real.log X/Real.sqrt h)^2 = (Real.log X)^2/h := by
        rw [div_pow, Real.sq_sqrt hh0.le]
      calc
        _ ≤ 2*((1/Real.sqrt (Q:ℝ))^2+(Real.log X/Real.sqrt h)^2) := by
          nlinarith only [sq_nonneg (1/Real.sqrt (Q:ℝ)-Real.log X/Real.sqrt h)]
        _ ≤ _ := by
          rw [hh₁, hh₂]
          dsimp [d]
          have hQt' : 1 / (Q:ℝ) ≤ 2*(1 / Real.sqrt h) := by rwa [mul_one_div]
          linarith only [hQt', show 0 ≤ (Real.log X)^2/h by positivity]
    have hVm : V/h ≤ 4*A^2*d := calc
      _ ≤ _ := hs
      _ = A^2*(1/Real.sqrt (Q:ℝ)+Real.log X/Real.sqrt h)^2 := by ring
      _ ≤ 4*A^2*d := by linarith only [mul_le_mul_of_nonneg_left hss (sq_nonneg A)]
    have hTV : (∑ n ∈ S, T n^2) = M^2*V := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      dsimp [T]
      rw [sq_abs]
      ring
    rw [hTV]
    have := mul_le_mul_of_nonneg_left ((div_le_iff₀ hh0).mp hVm) (sq_nonneg M)
    linarith only [this]
  have hp : (∑ _n ∈ S, (B*M*windowSmallError X)^2) ≤
      (2*B^2)*(h*M^2)*windowSmallError X^2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (S.card : ℝ) ≤ 2*h := (evenTargets_card_bound U h hh0.le).trans (by linarith)
    have := mul_le_mul_of_nonneg_right hcard (sq_nonneg (B*M*windowSmallError X))
    linarith only [this]
  calc
    _ ≤ ∑ n ∈ S, 4*(F n^2+P n^2+T n^2+(B*M*windowSmallError X)^2) := by
      apply Finset.sum_le_sum
      intro n hn
      apply square_le_four_terms (by positivity)
      convert hPoint n hn using 2
      dsimp [F,P,T,Q]
      ring
    _ = 4*((∑ n ∈ S, F n^2)+(∑ n ∈ S, P n^2)+(∑ n ∈ S, T n^2)+
        ∑ _n ∈ S, (B*M*windowSmallError X)^2) := by
      rw [← Finset.mul_sum]
      simp only [Finset.sum_add_distrib]
    _ ≤ 4*(B*(h*M^2)*a+B*(h*M^2)*(b+windowSmallError X^2)+
        4*A^2*(h*M^2)*d+(2*B^2)*(h*M^2)*windowSmallError X^2) := by
      gcongr
    _ ≤ _ := by
      have ha' : a+(b+windowSmallError X^2)+d = projectionBudget X h M := by
        dsimp [projectionBudget,a,b,d]
        ring
      have hbudget0 : 0 ≤ projectionBudget X h M := by rw [← ha']; positivity
      have h1 : a+(b+windowSmallError X^2) ≤ projectionBudget X h M := by linarith
      have h2 : d ≤ projectionBudget X h M := by linarith [sq_nonneg (windowSmallError X)]
      have h3 : windowSmallError X^2 ≤ projectionBudget X h M := by linarith
      nlinarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ B*(h*M^2) by positivity),
        mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4*A^2*(h*M^2) by positivity),
        mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2*B^2*(h*M^2) by positivity)]

private theorem sum_evenTargets_append {X a b : ℝ} (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ evenTargets X (a+b), f n) ≤
      (∑ n ∈ evenTargets X a, f n) + ∑ n ∈ evenTargets (X+a) b, f n := by
  classical
  let A := evenTargets X a
  let B := evenTargets (X+a) b
  have hsub : evenTargets X (a+b) ⊆ A ∪ B := by
    intro n hn
    obtain ⟨hl, hu, he⟩ := evenTargets_data hn
    apply Finset.mem_union.mpr
    by_cases h : (n : ℝ) ≤ X+a
    · exact Or.inl (evenTargets_intro hl h he)
    · exact Or.inr (evenTargets_intro (le_of_lt (not_le.mp h)) (by linarith) he)
  calc
    _ ≤ ∑ n ∈ A ∪ B, f n := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf n)
    _ ≤ _ := by
      have hi : 0 ≤ ∑ n ∈ A ∩ B, f n := Finset.sum_nonneg fun n _ => hf n
      linarith only [(Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)), hi]

private theorem sum_evenTargets_partition {X h B : ℝ} (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) {k : ℕ} (hk : 0 < k)
    (localBound : ∀ j : ℕ, j < k → ∑ n ∈ evenTargets (X+(j:ℝ)*h) h, f n ≤ B) :
    (∑ n ∈ evenTargets X ((k:ℝ)*h), f n) ≤ k*B := by
  induction k with
  | zero => omega
  | succ j ih =>
    by_cases hj : j = 0
    · subst j
      simpa using localBound 0 (by decide)
    · have h₀ : 0 < j := by omega
      have h₁ := ih h₀ (fun i hi => localBound i (Nat.lt_succ_of_lt hi))
      have h₂ := sum_evenTargets_append (X := X) (a := (j:ℝ)*h) (b := h) f hf
      have h₃ := localBound j (Nat.lt_succ_self j)
      push_cast
      rw [add_mul, one_mul]
      linarith only [h₁,h₂,h₃]

private theorem shortPartition {X H M C X₀ : ℝ}
    (hX : X₀ ≤ X) (_hX0 : 0 ≤ X) (hHX : H ≤ X) (hH : 4 ≤ H)
    (hMs : Real.sqrt X ≤ M) (hM : 0 < M) (hMX : M ≤ X)
    (hL : 1 ≤ Real.log X) (h12 : (Real.log X)^12 ≤ M/2)
    (hLarge : 8 ≤ min H ((Real.log X)^9))
    (localMoment : ∀ X' U h M' : ℝ, X₀ ≤ X' → X' ≤ U → U+h ≤ 2*X' →
      4 ≤ h → h ≤ (Real.log X')^9 → Real.sqrt X' ≤ M' → M' ≤ X' →
      h*(Real.log X')^3 ≤ M'/2 →
      (∑ n ∈ evenTargets U h, (rCut M' n-M'*seriesFull n)^2) ≤
        C*(h*(M')^2)*projectionBudget X' h M') :
    ∃ h : ℝ, min H ((Real.log X)^9)/2 ≤ h ∧ h ≤ min H ((Real.log X)^9) ∧
      binaryWindowVariance X H M ≤ C*projectionBudget X h M := by
  let b := min H ((Real.log X)^9)
  let k := ⌈H/b⌉₊
  let h := H/(k:ℝ)
  have hb : 0 < b := by dsimp [b]; linarith
  have hbh : b ≤ H := min_le_left ..
  have h₁ : 1 ≤ H/b := (le_div_iff₀ hb).mpr (by simpa using hbh)
  have hklo : H/b ≤ (k:ℝ) := Nat.le_ceil _
  have hkhi : (k:ℝ) ≤ 2*(H/b) := by
    have ht := Nat.ceil_lt_add_one (show 0 ≤ H/b by linarith)
    dsimp [k]
    linarith
  have hk : 0 < (k:ℝ) := by linarith
  have hk' : 0 < k := by exact_mod_cast hk
  have hhlo : b/2 ≤ h := by
    apply (le_div_iff₀ hk).mpr
    have ht := mul_le_mul_of_nonneg_left hkhi (show 0 ≤ b/2 by positivity)
    have he : b/2*(2*(H/b)) = H := by field_simp
    linarith
  have hhhi : h ≤ b := by
    apply (div_le_iff₀ hk).mpr
    have ht := (div_le_iff₀ hb).mp hklo
    linarith only [ht]
  have hh4 : 4 ≤ h := by dsimp [b] at hhlo; linarith
  have hheq : (k:ℝ)*h = H := by dsimp [h]; field_simp
  have hp : 0 ≤ h := by linarith
  have hhl : h ≤ (Real.log X)^9 := hhhi.trans (min_le_right ..)
  refine ⟨h, hhlo, hhhi, ?_⟩
  have hhM : h*(Real.log X)^3 ≤ M/2 :=
    (mul_le_mul_of_nonneg_right hhl (by positivity)).trans (by simpa [← pow_add] using h12)
  have hsum := sum_evenTargets_partition
    (X := X) (h := h) (B := C*(h*M^2)*projectionBudget X h M)
    (fun n => (rCut M n-M*seriesFull n)^2) (fun n => sq_nonneg _) hk'
    (fun j hj => by
      have hj1 : (j:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
      have hu1 := mul_le_mul_of_nonneg_right hj1 hp
      have hu0 : X ≤ X+(j:ℝ)*h := le_add_of_nonneg_right (by positivity)
      have hu : X+(j:ℝ)*h+h ≤ 2*X := by nlinarith only [hu1, hheq, hHX]
      exact localMoment X _ h M hX hu0 hu hh4 hhl hMs hMX hhM)
  rw [hheq] at hsum
  have hE : (k:ℝ)*(C*(h*M^2)*projectionBudget X h M) =
      C*projectionBudget X h M*(H*M^2) := by
    linear_combination (C*M^2*projectionBudget X h M)*hheq
  rw [binaryWindowVariance]
  exact (div_le_iff₀ (by positivity)).mpr (hsum.trans_eq hE)

private theorem window_log_power_div {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Tendsto (fun X : ℝ => (Real.log X)^d / X^c) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast] using
    (isLittleO_log_rpow_rpow_atTop (d:ℝ) hc).tendsto_div_nhds_zero

private def projectionWidthScale (X K : ℝ) : ℝ := (Real.log X)^6*K^2
private def projectionCutoffScale (X K : ℝ) : ℝ :=
  Real.sqrt X * Real.log X * (Real.log (Real.log X)) ^ (3/2:ℝ) * Real.sqrt K

private theorem windowSmallErrorSq_bound {X K : ℝ} (hX : 0 < X)
    (hL : 1 ≤ Real.log X) (hK : 0 ≤ K) (hKL : K ≤ Real.log X) :
    K*(windowSmallError X)^2 ≤
      2*((Real.log X)⁻¹ + (Real.log X)^41/X) := by
  let L := Real.log X
  have hL0 : 0 < L := by dsimp [L]; linarith
  let u := L⁻¹
  let v := L^20/Real.sqrt X
  have hleft : K*(u+v)^2 ≤ L*(2*(u^2+v^2)) :=
    (mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (u-v)]) hK).trans
      (mul_le_mul_of_nonneg_right hKL (by positivity))
  calc
    _ ≤ L*(2*(u^2+v^2)) := hleft
    _ = _ := by
      have h₁ : L*u^2=L⁻¹ := by dsimp [u]; field_simp
      have h₂ : L*v^2=L^41/X := by dsimp [v]; rw [div_pow, Real.sq_sqrt hX.le]; ring
      change L*(2*(u^2+v^2)) = 2*(L⁻¹+L^41/X)
      linear_combination 2*h₁+2*h₂

private theorem projectionBudget_weighted {X H h M K : ℝ}
    (hX : 0 < X) (hL : 1 ≤ Real.log X) (hK : 1 ≤ K) (hKL : K ≤ Real.log X)
    (hH : 0 < H) (hh : 4 ≤ h) (hhlo : min H ((Real.log X)^9)/2 ≤ h) :
    K*projectionBudget X h M ≤
      3*Real.sqrt (2*(projectionWidthScale X K/H+(Real.log X)⁻¹)) +
      (projectionCutoffScale X K/M)^2 +
      2*((Real.log X)⁻¹+(Real.log X)^41/X) := by
  let L := Real.log X
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hh0 : 0 < h := by linarith
  have hk0 : 0 ≤ K := by linarith
  have hs : 1 ≤ Real.sqrt h := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hpow : L^2 ≤ L^3 := pow_le_pow_right₀ hL (by decide)
  have hLp : 1 ≤ L^3 := one_le_pow₀ hL
  have h₁ : 1/Real.sqrt h ≤ L^3/Real.sqrt h :=
    div_le_div_of_nonneg_right hLp (Real.sqrt_nonneg _)
  have h₂ : L^2/h ≤ L^3/Real.sqrt h := by
    have hhs : Real.sqrt h ≤ h := by nlinarith only [Real.sq_sqrt hh0.le, hs]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hhs).trans
      (div_le_div_of_nonneg_right hpow (by positivity))
  have hf₁ : L^6*K^2/L^9 ≤ L⁻¹ := by
    have hs' : K^2 ≤ L^2 := (sq_le_sq₀ hk0 hL0.le).mpr hKL
    have hmono := mul_le_mul_of_nonneg_left hs' (show 0 ≤ L^6 by positivity)
    apply (div_le_iff₀ (show 0 < L^9 by positivity)).mpr
    calc
      L^6*K^2 ≤ L^6*L^2 := hmono
      _ = L⁻¹*L^9 := by field_simp
  have hf₂ : L^6*K^2/h ≤ 2*(L^6*K^2/H+L⁻¹) := by
    rcases le_total H (L^9) with hb | hb
    · rw [min_eq_left hb] at hhlo
      have hdiv := div_le_div_of_nonneg_left (show 0 ≤ L^6*K^2 by positivity)
        (show 0 < H/2 by positivity) hhlo
      have hden : L^6*K^2/(H/2) = 2*(L^6*K^2/H) := by ring
      rw [hden] at hdiv
      linarith only [hdiv, (inv_nonneg.mpr hL0.le)]
    · rw [min_eq_right hb] at hhlo
      have hdiv := div_le_div_of_nonneg_left (show 0 ≤ L^6*K^2 by positivity)
        (show 0 < L^9/2 by positivity) hhlo
      have hden : L^6*K^2/(L^9/2) = 2*(L^6*K^2/L^9) := by ring
      rw [hden] at hdiv
      linarith only [hdiv, hf₁, show 0 ≤ L^6*K^2/H by positivity]
  have hhf : K*(L^3/Real.sqrt h) ≤ Real.sqrt (2*(L^6*K^2/H+L⁻¹)) := by
    rw [← Real.sqrt_sq (show 0 ≤ K*(L^3/Real.sqrt h) by positivity)]
    apply Real.sqrt_le_sqrt
    rw [mul_pow,div_pow,Real.sq_sqrt hh0.le]
    convert hf₂ using 1
    ring
  have hd : (projectionCutoffScale X K/M)^2 =
      K*(X*L^2*(Real.log L)^3/M^2) := by
    have hl0 : 0 ≤ Real.log L := Real.log_nonneg hL
    have he : ((Real.log L)^(3/2:ℝ))^2 = (Real.log L)^3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl0]
      norm_num
    unfold projectionCutoffScale
    rw [div_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hX.le,Real.sq_sqrt hk0,he]
    dsimp [L]
    ring
  have hsmall := windowSmallErrorSq_bound hX hL hk0 hKL
  change K*(L^3/Real.sqrt h+X*L^2*Real.log L^3/M^2+
    windowSmallError X^2+1/Real.sqrt h+L^2/h) ≤ _
  rw [hd]
  change _ ≤ 3*Real.sqrt (2*(L^6*K^2/H+L⁻¹)) + _ + _
  linarith only [hhf, hsmall, mul_le_mul_of_nonneg_left h₁ hk0,
    mul_le_mul_of_nonneg_left h₂ hk0]

private theorem projection_variance_limit {ι : Type*} {l : Filter ι}
    {X H M K : ι → ℝ}
    (inputs : ShortProjectionInputs) (grh : DirichletGRH)
    {A : ℝ} (hA : 0 < A) (tail : WindowSeriesL2 A)
    (hX : Tendsto X l atTop)
    (hf : ∀ᶠ i in l, 1 ≤ H i ∧ H i ≤ X i ∧ M i ≤ X i ∧ 1 ≤ K i ∧ K i ≤ Real.log (X i))
    (hfirst : Tendsto (fun i => H i / projectionWidthScale (X i) (K i)) l atTop)
    (hsecond : Tendsto (fun i => M i / projectionCutoffScale (X i) (K i)) l atTop) :
    Tendsto (fun i => K i * binaryWindowVariance (X i) (H i) (M i)) l (𝓝 0) := by
  obtain ⟨C, X₀, hC, _, hl⟩ := shortLocalMoment inputs grh hA tail
  have hlog := Real.tendsto_log_atTop.comp hX
  have hloglog := Real.tendsto_log_atTop.comp hlog
  have heX : ∀ᶠ i in l, 1 ≤ X i := hX.eventually_ge_atTop 1
  have heL : ∀ᶠ i in l, 2 ≤ Real.log (X i) := hlog.eventually_ge_atTop 2
  have heLL : ∀ᶠ i in l, 1 ≤ Real.log (Real.log (X i)) := hloglog.eventually_ge_atTop 1
  have he1 : ∀ᶠ i in l, 8 ≤ H i := by
    filter_upwards [hf, heL, hfirst.eventually_ge_atTop 1] with i hi hL hr
    have hK : 1 ≤ (K i)^2 := one_le_pow₀ hi.2.2.2.1
    have hL6 : 8 ≤ (Real.log (X i))^6 := by
      have := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) hL 6
      norm_num at this
      linarith
    have hD : 0 < projectionWidthScale (X i) (K i) := by unfold projectionWidthScale; positivity
    have hh := (le_div_iff₀ hD).mp hr
    unfold projectionWidthScale at hh
    nlinarith only [hh,hL6,mul_le_mul_of_nonneg_left hK (show 0 ≤ (Real.log (X i))^6 by positivity)]
  have heM : ∀ᶠ i in l, Real.sqrt (X i) ≤ M i := by
    filter_upwards [hf, heX, heL, heLL, hsecond.eventually_ge_atTop 1] with i hi hXi hL hLL hr
    have hf₁ : 1 ≤ (Real.log (Real.log (X i)))^(3/2:ℝ) := Real.one_le_rpow hLL (by norm_num)
    have hf₂ : 1 ≤ Real.sqrt (K i) := by simpa using Real.sqrt_le_sqrt hi.2.2.2.1
    have hpos : 0 < projectionCutoffScale (X i) (K i) := by
      unfold projectionCutoffScale
      positivity
    have hh := (le_div_iff₀ hpos).mp hr
    unfold projectionCutoffScale at hh
    calc
      _ = Real.sqrt (X i)*1*1*1 := by ring
      _ ≤ Real.sqrt (X i)*Real.log (X i)*(Real.log (Real.log (X i)))^(3/2:ℝ)*Real.sqrt (K i) := by
        have hL1 : 1 ≤ Real.log (X i) := by linarith
        gcongr
      _ ≤ _ := by simpa using hh
  have hpow := (window_log_power_div (d:=12) (c := 1/2) (by norm_num)).comp hX
  have hp12 : ∀ᶠ i in l, (Real.log (X i))^12 ≤ M i/2 := by
    filter_upwards [hpow.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)), heM, heX]
      with i hi hMi hXi
    have hs : 0 < Real.sqrt (X i) := by positivity
    change (Real.log (X i))^12 / (X i)^(1/2:ℝ) < 1/2 at hi
    rw [← Real.sqrt_eq_rpow] at hi
    have := (div_lt_iff₀ hs).mp hi
    linarith
  have hW : Tendsto (fun i => projectionWidthScale (X i) (K i)/H i) l (𝓝 0) := by
    refine hfirst.inv_tendsto_atTop.congr' (Eventually.of_forall fun i => ?_)
    change (H i/projectionWidthScale (X i) (K i))⁻¹ = _
    rw [inv_div]
  have hM : Tendsto (fun i => (projectionCutoffScale (X i) (K i)/M i)^2) l (𝓝 0) := by
    simpa only [Pi.inv_apply, inv_div, zero_pow (by decide : (2:ℕ) ≠ 0)] using hsecond.inv_tendsto_atTop.pow 2
  have hLi := hlog.inv_tendsto_atTop
  have hP : Tendsto (fun i => (Real.log (X i))^41 / X i) l (𝓝 0) := by
    simpa [Function.comp_def] using (window_log_power_div (d:=41) zero_lt_one).comp hX
  have hsum : Tendsto (fun i => 2*(projectionWidthScale (X i) (K i)/H i+
      (Real.log (X i))⁻¹)) l (𝓝 0) := by
    simpa [Function.comp_def] using (hW.add hLi).const_mul (2:ℝ)
  have hR := ((Real.continuous_sqrt.tendsto 0).comp hsum).const_mul (3:ℝ)
  simp only [mul_zero, Real.sqrt_zero, Function.comp_def] at hR
  have hUpper := ((hR.add hM).add ((hLi.add hP).const_mul 2)).const_mul C
  simp only [add_zero,mul_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · filter_upwards [hf, heM] with i hi hm
    unfold binaryWindowVariance
    exact mul_nonneg (by linarith [hi.2.2.2.1])
      (div_nonneg (Finset.sum_nonneg fun n _ => sq_nonneg _) (mul_nonneg (by linarith [hi.1]) (sq_nonneg _)))
  · filter_upwards [hf,heM,he1,heL,hp12,hX.eventually_ge_atTop X₀,heX] with i hi hm hh hL h12 hXi hXp
    have hL9 : 8 ≤ (Real.log (X i))^9 := by
      have := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) hL 9
      norm_num at this
      linarith
    obtain ⟨s, hsl, hsh, hvar⟩ := shortPartition hXi (by linarith) hi.2.1 (by linarith)
      hm ((Real.sqrt_pos.2 (by linarith)).trans_le hm) hi.2.2.1 (by linarith) h12
      (le_min hh hL9) hl
    exact (mul_le_mul_of_nonneg_left hvar (by linarith [hi.2.2.2.1])).trans
      (by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (projectionBudget_weighted (by linarith) (by linarith) hi.2.2.2.1 hi.2.2.2.2
            (by linarith) (by linarith [le_min hh hL9]) hsl) hC.le)

/-- The same vanishing tolerance bounds the exceptions and the relative error
without prescribing the rate at which the assumptions approach their limits. -/
def WindowAlmostAll (H M : ℝ → ℝ) : Prop :=
  ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧ (∀ᶠ X in atTop, 0 < η X) ∧
    Tendsto (fun X => ((bad X (H X) (M X) (η X) seriesFull).card : ℝ) / H X)
      atTop (𝓝 0)

private theorem window_exceptions_of_moments {H M A B D : ℝ → ℝ}
    (hX : ∀ᶠ X : ℝ in atTop, 1 ≤ X ∧ 0 < H X ∧ 0 < M X)
    (hA : Tendsto A atTop (𝓝 0)) (hB : Tendsto B atTop (𝓝 0))
    (hD : Tendsto D atTop (𝓝 0))
    (moments : ∀ᶠ X in atTop, ∃ f t : ℕ → ℝ,
      (∀ n ∈ evenTargets X (H X), 0 ≤ t n ∧
        |rCut (M X) n - M X*seriesFull n| ≤ |f n| + M X * (t n+D X)) ∧
      (∑ n ∈ evenTargets X (H X), (f n)^2) ≤ H X*(M X)^2*A X ∧
      (∑ n ∈ evenTargets X (H X), t n) ≤ H X*B X) :
    WindowAlmostAll H M := by
  let ρ : ℝ → ℝ := fun X => Real.sqrt (Real.sqrt (A X)) + Real.sqrt (B X) + |D X| + X⁻¹
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    unfold ρ
    have hs : Tendsto (fun X => Real.sqrt (A X)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hA
    simpa [Function.comp_def] using ((((Real.continuous_sqrt.tendsto 0).comp hs).add
      ((Real.continuous_sqrt.tendsto 0).comp hB)).add hD.abs).add tendsto_inv_atTop_zero
  refine ⟨fun X => 4*ρ X, by simpa using hρ.const_mul (4:ℝ), ?_, ?_⟩
  · filter_upwards [hX] with X h
    have hXp : 0 < X := by linarith [h.1]
    dsimp [ρ]
    positivity
  have hupper : Tendsto (fun X => Real.sqrt (A X)+Real.sqrt (B X)) atTop (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp hA).add
      ((Real.continuous_sqrt.tendsto 0).comp hB)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hX] with X h
    exact div_nonneg (by positivity) h.2.1.le
  · filter_upwards [hX,moments] with X hx hmom
    obtain ⟨f,t,hpoint,hf,ht⟩ := hmom
    obtain ⟨hXp,hH,hM⟩ := hx
    have hXpos : 0 < X := by linarith
    have hρp : 0 < ρ X := by dsimp [ρ]; positivity
    have hA0 : 0 ≤ A X := by
      have hh : 0 ≤ H X*(M X)^2*A X := (Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans hf
      exact nonneg_of_mul_nonneg_right hh (by positivity)
    have hB0 : 0 ≤ B X := by
      exact nonneg_of_mul_nonneg_right
        ((Finset.sum_nonneg (fun n hn => (hpoint n hn).1)).trans ht) hH
    let S := evenTargets X (H X)
    let U := bad X (H X) (M X) (4*ρ X) seriesFull
    have hside : U ⊆ S := Finset.filter_subset _ _
    have hmark : ∀ n ∈ U, (4*ρ X)*M X/4 < |f n| ∨ (4*ρ X)/4 < t n := by
      intro n hn
      have hbad := (Finset.mem_filter.mp hn).2
      have hp := (hpoint n (hside hn)).2
      have hDρ : D X ≤ ρ X := (le_abs_self _).trans (by
        dsimp [ρ]
        linarith [Real.sqrt_nonneg (Real.sqrt (A X)), Real.sqrt_nonneg (B X), inv_nonneg.mpr hXpos.le])
      by_contra! hsmall
      have hmult := mul_le_mul_of_nonneg_left (add_le_add hsmall.2 hDρ) hM.le
      nlinarith only [hbad,hp,hsmall.1,hmult,mul_pos hρp hM]
    have hc := card_le_two_moments hside hM (show 0 < 4*ρ X by positivity)
      (fun n hn => (hpoint n hn).1) hmark
    have hAc : Real.sqrt (A X) ≤ (ρ X)^2 := by
      rw [← Real.sq_sqrt (Real.sqrt_nonneg (A X))]
      apply (sq_le_sq₀ (by positivity) hρp.le).mpr
      unfold ρ
      linarith [Real.sqrt_nonneg (B X), abs_nonneg (D X), inv_nonneg.mpr hXpos.le]
    have hBc : Real.sqrt (B X) ≤ ρ X := by
      unfold ρ
      linarith only [Real.sqrt_nonneg (Real.sqrt (A X)), abs_nonneg (D X),
        inv_nonneg.mpr (show 0 ≤ X by linarith)]
    have hf' : H X*(M X)^2*A X / ((4*ρ X)*M X/4)^2 ≤ H X*Real.sqrt (A X) := by
      apply (div_le_iff₀ (by positivity)).mpr
      have hh := mul_le_mul_of_nonneg_right hAc (Real.sqrt_nonneg (A X))
      rw [← pow_two, Real.sq_sqrt hA0] at hh
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ H X * (M X)^2 by positivity)]
    have ht' : H X*B X / ((4*ρ X)/4) ≤ H X*Real.sqrt (B X) := by
      apply (div_le_iff₀ (by positivity)).mpr
      have hh := mul_le_mul_of_nonneg_right hBc (Real.sqrt_nonneg (B X))
      rw [← pow_two, Real.sq_sqrt hB0] at hh
      nlinarith only [mul_le_mul_of_nonneg_left hh hH.le]
    exact (div_le_iff₀ hH).mpr
      (hc.trans ((add_le_add
        ((div_le_div_of_nonneg_right hf (sq_nonneg _)).trans hf')
        ((div_le_div_of_nonneg_right ht (by positivity)).trans ht')).trans_eq (by ring)))

/-- Window regime (5), with the dyadic-scale guards. -/
theorem theorem2_projection_of_grh (grh : DirichletGRH) (inputs : ShortProjectionInputs)
    (H M : ℝ → ℝ)
    (hwindow : ∀ᶠ X in atTop, 1 ≤ H X ∧ H X ≤ X ∧ M X ≤ X)
    (hfirst : Tendsto (fun X => H X / (Real.log X)^6) atTop atTop)
    (hsecond : Tendsto (fun X => M X /
      (Real.sqrt X * Real.log X * (Real.log (Real.log X)) ^ (3/2:ℝ))) atTop atTop) :
    WindowAlmostAll H M := by
  obtain ⟨A,hA,tail⟩ := series_window_l2_tail
  have hV := projection_variance_limit (X := id) (H := H) (M := M) (K := fun _ => 1)
    inputs grh hA tail tendsto_id
    (by
      filter_upwards [hwindow,Real.tendsto_log_atTop.eventually_ge_atTop 1] with X h hL
      exact ⟨h.1,h.2.1,h.2.2,le_rfl,hL⟩)
    (by simpa [projectionWidthScale] using hfirst)
    (by simpa [projectionCutoffScale] using hsecond)
  have hv : Tendsto (fun X => binaryWindowVariance X (H X) (M X)) atTop (𝓝 0) := by
    simpa using hV
  have hp : ∀ᶠ X : ℝ in atTop, 1 ≤ X ∧ 0 < H X ∧ 0 < M X := by
    have heL := Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1)
    filter_upwards [hwindow,eventually_ge_atTop 2,hsecond.eventually_ge_atTop 1,heL] with X h hX hh hL
    have hLL : 1 ≤ Real.log (Real.log X) := by
      have := Real.log_le_log (Real.exp_pos 1) hL
      simpa using this
    have hLp : 0 < Real.log X := (Real.exp_pos 1).trans_le hL
    have hd : 0 < Real.sqrt X * Real.log X * (Real.log (Real.log X))^(3/2:ℝ) := by positivity
    exact ⟨by linarith,by linarith [h.1],hd.trans_le (by simpa using (le_div_iff₀ hd).mp hh)⟩
  refine window_exceptions_of_moments hp hv (B:=fun _ => 0) (D:=fun _ => 0)
    tendsto_const_nhds tendsto_const_nhds ?_
  filter_upwards [hp] with X h
  refine ⟨(fun n => rCut (M X) n - M X*seriesFull n), fun _ => 0,
    (by simp), ?_, by simp⟩
  have hmul : H X * (M X)^2 ≠ 0 := mul_ne_zero h.2.1.ne' (pow_ne_zero _ h.2.2.ne')
  rw [binaryWindowVariance, mul_div_cancel₀ _ hmul]

/-- Parameters and normalized Fourier cost in the directly transported region (4). -/
def transportD (X : ℝ) : ℝ := 1 + 2 * Real.log (Real.log (Real.log X))
def transportQ (X M : ℝ) : ℕ := ⌊Real.sqrt M/(8*transportD X)⌋₊
def transportBudget (X H M : ℝ) : ℝ :=
  X*(Real.log X)^2*Real.log (2*(transportQ X M:ℝ))/(H*M) +
  ((H+M)/H)*(Real.log X)^2/(Real.log (2*(H+M)))*
    ((Real.log (2*M))^2*transportD X/Real.sqrt M +
      (Real.log (Real.log (3*(transportQ X M:ℝ))))^2/(transportQ X M:ℝ)^2)

private def transportPointError (X M : ℝ) : ℝ :=
  (Real.log (Real.log X))⁻¹ + Real.log X / Real.sqrt M + (Real.log X)^3/Real.sqrt X +
    ((transportD X)⁻¹)^2

/-- An unweighted model or Mangoldt exponential polynomial with specified cutoff. -/
def transportPoly (Z : ℝ) (w : ℕ → ℝ) (useMangoldt : Bool) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊Z⌋₊,
    (w n : ℂ) * (if useMangoldt then (ArithmeticFunction.vonMangoldt n : ℂ) else 1) *
      e (α*n)

/-- The exact difference of the transported product and its arc model. -/
def transportResidual (X M : ℝ) (w v : ℕ → ℝ) (c : ℝ → Option RatCenter) (α : ℝ) : ℂ :=
  let short := transportPoly (2*M) w
  let long := transportPoly (3*X) v
  short true α * long true α -
    match c α with
    | none => 0
    | some r =>
        let β := wrap (α-r.val)
        ((ArithmeticFunction.moebius r.q : ℂ) / (r.q.totient : ℂ))^2 *
          short false β * long false β

/-- The transported Fourier-square estimate and the deterministic completion
bound on each smoothed bracket. No assertion here concerns sharp-cutoff
asymptotics or the infinite series. -/
structure LongTransportInputs : Prop where
  selberg : CharacterSelbergInputs
  lp : LPCharacterMeanSquare
  explicitFormula : SmoothedExplicitFormula
  brunTitchmarsh : BrunTitchmarshInput
  bounds : CharacterSelbergInputs → LPCharacterMeanSquare → SmoothedExplicitFormula →
    BrunTitchmarshInput → DirichletGRH → ∃ C X₀ : ℝ, 0 < C ∧ Real.exp 3 ≤ X₀ ∧
    ∀ X H M : ℝ, X₀ ≤ X → 1 ≤ H → H ≤ X → (Real.log X)^2 ≤ M →
      M ≤ X/4 → 2 ≤ transportQ X M →
      ∃ (wLower wUpper v : ℕ → ℝ) (c : ℝ → Option RatCenter),
        (∀ p, wLower p ≤ (if (p:ℝ) ≤ M then 1 else 0) ∧
          (if (p:ℝ) ≤ M then 1 else 0) ≤ wUpper p) ∧
        (∀ p, 0 ≤ wLower p ∧ wUpper p ≤ 1 ∧ 0 ≤ v p ∧ v p ≤ 1) ∧
        (∀ α r, c α = some r → r.q ≤ transportQ X M ∧
          α ∈ majorArc M (Real.sqrt M*transportD X/8) r) ∧
        (∀ (w : ℕ → ℝ), w = wLower ∨ w = wUpper →
          (∑ n ∈ evenTargets X H, ‖windowFourierCoeff (transportResidual X M w v c) n‖^2) ≤
            C*(H*M^2)*transportBudget X H M ∧
          ∀ n ∈ evenTargets X H,
            |weightedPairSum w n - M*seriesCut (transportQ X M) n -
              (windowFourierCoeff (transportResidual X M w v c) n).re| ≤
              C*M*transportPointError X M)

private theorem transport_point_vanishes {M : ℝ → ℝ}
    (hm : Tendsto (fun X => M X/(Real.log X)^2) atTop atTop) :
    Tendsto (fun X => transportPointError X (M X)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).inv_tendsto_atTop
  have h2 : Tendsto (fun X => Real.log X/Real.sqrt (M X)) atTop (𝓝 0) := by
    have him := hm.inv_tendsto_atTop
    have hs := (Real.continuous_sqrt.tendsto 0).comp him
    simp only [Real.sqrt_zero] at hs
    refine hs.congr' ?_
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hX
    have hp : 0 ≤ Real.log X := by linarith
    change Real.sqrt (M X / (Real.log X)^2)⁻¹ = _
    rw [inv_div, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hp]
  have h3 : Tendsto (fun X : ℝ => (Real.log X)^3/Real.sqrt X) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using (window_log_power_div (d:=3) (c:=1/2) (by norm_num))
  have hD : Tendsto transportD atTop atTop := by
    unfold transportD
    exact tendsto_atTop_add_const_left atTop 1
      ((Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).const_mul_atTop
        (by norm_num : (0:ℝ) < 2))
  simpa [transportPointError,Function.comp_def] using ((h1.add h2).add h3).add
    (hD.inv_tendsto_atTop.pow 2)

private theorem transport_Q_atTop {M : ℝ → ℝ}
    (hm : Tendsto (fun X => M X/(Real.log X)^2) atTop atTop) :
    Tendsto (fun X => (transportQ X (M X):ℝ)) atTop atTop := by
  have he := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have hthird := Real.tendsto_log_atTop.comp he
  have hlog : Tendsto (fun X : ℝ => transportD X/(Real.log X)) atTop (𝓝 0) := by
    have logratio := (isLittleO_log_rpow_atTop (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero
    have hlogratio : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by simpa using logratio
    have hs := hlogratio.comp Real.tendsto_log_atTop
    have ht := Real.tendsto_log_atTop.inv_tendsto_atTop.add (hs.const_mul 2)
    simp only [mul_zero,add_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [hthird.eventually_ge_atTop 0, Real.tendsto_log_atTop.eventually_ge_atTop 1]
        with X hLLL hL
      change 0 ≤ Real.log (Real.log (Real.log X)) at hLLL
      unfold transportD
      positivity
    · filter_upwards [he.eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1]
        with X hLL hL
      change 1 ≤ Real.log (Real.log X) at hLL
      have hn : Real.log (Real.log (Real.log X)) ≤ Real.log (Real.log X) := Real.log_le_self (by linarith)
      change transportD X/Real.log X ≤ (Real.log X)⁻¹ + 2*(Real.log (Real.log X)/Real.log X)
      unfold transportD
      rw [add_div, one_div, mul_div_assoc]
      gcongr
  have hDen : Tendsto (fun X => (8*transportD X/Real.log X)⁻¹) atTop atTop := by
    have hePos : Tendsto (fun X => 8*(transportD X/Real.log X)) atTop (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨by simpa using hlog.const_mul (8:ℝ), ?_⟩
      filter_upwards [hthird.eventually_ge_atTop 0, Real.tendsto_log_atTop.eventually_ge_atTop 1]
        with X hLLL hL
      change 0 < 8*(transportD X/Real.log X)
      change 0 ≤ Real.log (Real.log (Real.log X)) at hLLL
      have hd : 0 < transportD X := by unfold transportD; linarith
      positivity
    simpa [Function.comp_def, mul_div_assoc] using tendsto_inv_nhdsGT_zero.comp hePos
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-1:ℝ) hDen)
  filter_upwards [hm.eventually_ge_atTop 1,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hthird.eventually_ge_atTop 0] with X hM hL hD
  change 0 ≤ Real.log (Real.log (Real.log X)) at hD
  have hd : 0 < transportD X := by unfold transportD; linarith
  have hL0 : 0 ≤ Real.log X := by linarith
  have hLsq : 0 < (Real.log X)^2 := by positivity
  have hm' := (le_div_iff₀ hLsq).mp hM
  have hroot : Real.log X ≤ Real.sqrt (M X) :=
    Real.le_sqrt_of_sq_le (by simpa using hm')
  have hfl := Nat.lt_floor_add_one (Real.sqrt (M X)/(8*transportD X))
  have hf : Real.log X/(8*transportD X) ≤ Real.sqrt (M X)/(8*transportD X) :=
    div_le_div_of_nonneg_right hroot (by positivity)
  change (8*transportD X/Real.log X)⁻¹ + (-1) ≤ (transportQ X (M X):ℝ)
  rw [inv_div]
  unfold transportQ
  linarith only [hf,hfl]

/-- Window regime (4), using the direct transport to the long partner envelope. -/
theorem theorem2_transport_of_grh (grh : DirichletGRH) (inputs : LongTransportInputs)
    (H M : ℝ → ℝ)
    (hwindow : ∀ᶠ X in atTop, 1 ≤ H X ∧ H X ≤ X ∧ 0 < M X ∧ M X ≤ X/4)
    (hm : Tendsto (fun X => M X/(Real.log X)^2) atTop atTop)
    (hh : Tendsto (fun X => H X/Real.log X) atTop atTop)
    (hb : Tendsto (fun X => transportBudget X (H X) (M X)) atTop (𝓝 0)) :
    WindowAlmostAll H M := by
  classical
  obtain ⟨C,X₀,hC,hX₀,hbounds⟩ := inputs.bounds inputs.selberg inputs.lp
    inputs.explicitFormula inputs.brunTitchmarsh grh
  obtain ⟨A,hA,htail⟩ := series_window_tail
  let q : ℝ → ℝ := fun X => transportQ X (M X)
  have hq : Tendsto q atTop atTop := transport_Q_atTop hm
  have ht₁ : Tendsto (fun X => Real.log (2*q X)/q X) atTop (𝓝 0) := by
    have ht := (isLittleO_log_rpow_atTop (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero
    have hs := ht.comp (hq.const_mul_atTop (show (0:ℝ)<2 by norm_num))
    have ht' := hs.const_mul (2:ℝ)
    simp only [mul_zero] at ht'
    refine ht'.congr' (Eventually.of_forall fun X => ?_)
    change 2*(Real.log (2*q X)/(2*q X)^(1:ℝ)) = _
    rw [Real.rpow_one]
    ring
  have ht₂ : Tendsto (fun X => Real.log X/H X) atTop (𝓝 0) := by
    refine hh.inv_tendsto_atTop.congr' (Eventually.of_forall fun X => ?_)
    change (H X/Real.log X)⁻¹ = _
    rw [inv_div]
  have ht := (ht₁.add ht₂).const_mul A
  have hp := (transport_point_vanishes hm).const_mul C
  have hb' := hb.const_mul (4*C)
  simp only [mul_zero,add_zero] at ht hp hb'
  refine window_exceptions_of_moments ?_ hb' ht hp ?_
  · filter_upwards [eventually_ge_atTop 1,hwindow] with X hX hx
    exact ⟨hX,by linarith [hx.1],hx.2.2.1⟩
  filter_upwards [eventually_ge_atTop X₀, hwindow, hq.eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, hm.eventually_ge_atTop 1] with X hX hx hq' hL hm'
  obtain ⟨hH,hHX,hM,hMX⟩ := hx
  have hQ : 2 ≤ transportQ X (M X) := by
    change (2:ℝ) ≤ (transportQ X (M X):ℝ) at hq'
    exact_mod_cast hq'
  have hX2 : 2 ≤ X := by linarith only [Real.add_one_le_exp (3:ℝ),hX,hX₀]
  have hms := (le_div_iff₀ (show 0 < (Real.log X)^2 by positivity)).mp hm'
  simp only [one_mul] at hms
  obtain ⟨wLower,wUpper,v,c,hW,_,_,he⟩ := hbounds X (H X) (M X) hX hH hHX hms hMX hQ
  let F (w : ℕ → ℝ) (n : ℕ) := windowFourierCoeff (transportResidual X (M X) w v c) n
  let T (n : ℕ) := ∑' j : ℕ, ‖seriesTerm (j+(transportQ X (M X)+1)) n‖
  obtain ⟨hELower,hPLower⟩ := he wLower (Or.inl rfl)
  obtain ⟨hEUpper,hPUpper⟩ := he wUpper (Or.inr rfl)
  refine ⟨fun n => ‖F wLower n‖+‖F wUpper n‖,T,?_,?_,?_⟩
  · intro n hn
    have hlo := (evenTargets_data hn).1
    have hn' : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ (n:ℝ) by linarith)
    have hs : |seriesFull n-seriesCut (transportQ X (M X)) n| ≤ T n :=
      paper7_abs_tail_le hn'
    have hbd := bracket_rCut (M := M X) (N := n) (fun p => (hW p).1) (fun p => (hW p).2)
    have h₁ := (neg_le_abs _).trans (hPLower n hn)
    have h₂ := (le_abs_self _).trans (hPUpper n hn)
    have he₁ := (neg_le_abs (F wLower n).re).trans (Complex.abs_re_le_norm _)
    have he₂ := (le_abs_self (F wUpper n).re).trans (Complex.abs_re_le_norm _)
    have ht₁ := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hs) hM.le
    have ht₂ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hs) hM.le
    refine ⟨tsum_nonneg (fun j => norm_nonneg _), ?_⟩
    rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),abs_le]
    exact ⟨by nlinarith only [h₁,he₁,hbd.1,ht₂,norm_nonneg (F wUpper n)],
      by nlinarith only [h₂,he₂,hbd.2,ht₁,norm_nonneg (F wLower n)]⟩
  · calc
      _ ≤ ∑ n ∈ evenTargets X (H X), 2*(‖F wLower n‖^2+‖F wUpper n‖^2) := by
        apply Finset.sum_le_sum
        intro n _
        nlinarith only [sq_nonneg (‖F wLower n‖-‖F wUpper n‖)]
      _ ≤ _ := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib]
        have ha := add_le_add hELower hEUpper
        change (∑ n ∈ evenTargets X (H X), ‖F wLower n‖^2) +
          (∑ n ∈ evenTargets X (H X), ‖F wUpper n‖^2) ≤ _ at ha
        nlinarith only [ha]
  · have hsum := htail (evenTargets X (H X)) X X (H X) (transportQ X (M X))
      hX2 le_rfl (by linarith) (by linarith) (by omega)
      (fun n hn => ⟨(evenTargets_data hn).1,(evenTargets_data hn).2.1⟩)
    exact hsum.trans_eq (by
      have hc : H X * (Real.log X/H X) = Real.log X :=
        mul_div_cancel₀ _ (show H X ≠ 0 by linarith)
      dsimp [q]
      linear_combination (-A)*hc)

private theorem power_reciprocal_growth {f g : ℝ → ℝ}
    (hsmall : Tendsto (fun X ↦ f X / g X) atTop (𝓝 0))
    (hpos : ∀ᶠ X in atTop, 0 < f X / g X) :
    Tendsto (fun X ↦ g X / f X) atTop atTop := by
  have hs : Tendsto (fun X ↦ f X / g X) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hsmall, hpos⟩
  exact (tendsto_inv_nhdsGT_zero.comp hs).congr' <|
    Eventually.of_forall fun _ ↦ inv_div _ _

private theorem power_cutoff_growth (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun X : ℝ ↦ X^a / (Real.log X)^k) atTop atTop := by
  refine power_reciprocal_growth (window_log_power_div (d := k) ha) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  have hlog := Real.log_pos hX
  positivity

private theorem power_projection_limits {θ m : ℝ} (hθ : 0 < θ) (hm : 1/2 < m) :
    Tendsto (fun X : ℝ ↦ X^θ / (Real.log X)^6) atTop atTop ∧
    Tendsto (fun X : ℝ ↦ X^m /
      (Real.sqrt X * Real.log X * (Real.log (Real.log X))^(3/2 : ℝ))) atTop atTop := by
  refine ⟨power_cutoff_growth 6 hθ, power_reciprocal_growth ?_ ?_⟩
  · have ha : 0 < m - 1/2 := sub_pos.mpr hm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (window_log_power_div (d := 3) ha) ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ),
        (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1] with X hX hel
      change 1 ≤ Real.log (Real.log X) at hel
      have hlog := Real.log_pos hX
      positivity
    · filter_upwards [eventually_gt_atTop (1 : ℝ),
        (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1] with X hX hel
      change 1 ≤ Real.log (Real.log X) at hel
      have hXpos : 0 < X := by linarith
      have hlog := Real.log_pos hX
      have hLow := hel.trans (Real.log_le_self hlog.le)
      have hp : (Real.log (Real.log X))^(3/2 : ℝ) ≤ (Real.log X)^2 := by
        have hr : (Real.log X)^(3/2 : ℝ) ≤ (Real.log X)^(2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hLow (by norm_num)
        rw [Real.rpow_two] at hr
        exact (Real.rpow_le_rpow (by linarith) (Real.log_le_self hlog.le) (by norm_num)).trans hr
      have hrpow : X^(m - 1/2) = X^m / Real.sqrt X := by
        rw [Real.rpow_sub hXpos, Real.sqrt_eq_rpow]
      rw [hrpow, div_div_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ Real.sqrt X * Real.log X * (Real.log X)^2 :=
          mul_le_mul_of_nonneg_left hp (by positivity)
        _ = _ := by ring
  · filter_upwards [eventually_gt_atTop (1 : ℝ),
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1] with X hX hel
    change 1 ≤ Real.log (Real.log X) at hel
    have hlog := Real.log_pos hX
    positivity

private theorem power_window_guards {θ m : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hm₁ : m ≤ 1) :
    ∀ᶠ X : ℝ in atTop, 1 ≤ X^θ ∧ X^θ ≤ X ∧ 0 < X^m ∧ X^m ≤ X := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  exact ⟨Real.one_le_rpow hX hθ₀.le, Real.rpow_le_self_of_one_le hX hθ₁,
    Real.rpow_pos_of_pos (by linarith) m, Real.rpow_le_self_of_one_le hX hm₁⟩

private theorem power_transport_guards {θ m : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hm₁ : m < 1) :
    ∀ᶠ X : ℝ in atTop, 1 ≤ X^θ ∧ X^θ ≤ X ∧ 0 < X^m ∧ X^m ≤ X/4 := by
  filter_upwards [power_window_guards hθ₀ hθ₁ hm₁.le, eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hm₁)).eventually_ge_atTop 4] with X hX hX1 hpow
  refine ⟨hX.1, hX.2.1, hX.2.2.1, (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2 ?_⟩
  calc
    _ ≤ X^m * X^(1-m) := mul_le_mul_of_nonneg_left hpow hX.2.2.1.le
    _ = _ := by rw [← Real.rpow_add (by linarith), add_sub_cancel, Real.rpow_one]


private theorem power_transport_budget {θ m : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ < 1) (hθm : m ≤ θ)
    (hgap : 1 - θ < m) (hm₁ : m ≤ 1) :
    Tendsto (fun X : ℝ ↦ transportBudget X (X^θ) (X^m)) atTop (𝓝 0) := by
  have hmp : 0 < m := by linarith
  have ha : 0 < θ + m - 1 := by linarith
  have hb : 0 < m/2 := by linarith
  let F (X : ℝ) : ℝ := 2 * ((Real.log X)^3 / X^(θ+m-1)) +
    408 * ((Real.log X)^5 / X^(m/2))
  have hF : Tendsto F atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((window_log_power_div (d := 3) ha).const_mul (2 : ℝ)).add
        ((window_log_power_div (d := 5) hb).const_mul (408 : ℝ))
  have hbds : ∀ᶠ X : ℝ in atTop,
      0 ≤ transportBudget X (X^θ) (X^m) ∧ transportBudget X (X^θ) (X^m) ≤ F X := by
    filter_upwards [eventually_ge_atTop (3 : ℝ),
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
      (tendsto_rpow_atTop hθ).eventually_ge_atTop 2,
      (power_cutoff_growth 1 hb).eventually_ge_atTop 48] with X hX hel hHlarge hslarge
    let L : ℝ := Real.log X
    let H : ℝ := X^θ
    let M : ℝ := X^m
    let J : ℝ := H + M
    let D : ℝ := transportD X
    let S : ℝ := Real.sqrt M
    let q : ℝ := (transportQ X M : ℝ)
    have hXL : 0 < X := by linarith
    change 1 ≤ Real.log L at hel
    have hL : 0 < L := Real.log_pos (by linarith)
    have hL1 := hel.trans (Real.log_le_self hL.le)
    have hH : 0 < H := by change 0 < X^θ; positivity
    have hM : 0 < M := by change 0 < X^m; positivity
    have hS : 0 < S := Real.sqrt_pos.mpr hM
    have hD : 1 ≤ D := by
      have he := Real.log_nonneg hel
      change 1 ≤ 1 + 2 * Real.log (Real.log L)
      linarith
    have hD3 : D ≤ 3 * L := by
      have he := (Real.log_le_self (show 0 ≤ Real.log L by linarith)).trans
        (Real.log_le_self hL.le)
      change 1 + 2 * Real.log (Real.log L) ≤ 3 * L
      linarith
    have hDpos : 0 < D := by linarith
    have hEqS : S = X^(m/2) := by
      change Real.sqrt (X^m) = _
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXL.le]
      congr 1
      ring
    have hs48 : 48 * L ≤ S := by
      rw [← hEqS, pow_one] at hslarge
      exact (le_div_iff₀ hL).1 hslarge
    have hFloor2 : 2 ≤ S / (8 * D) := (le_div_iff₀ (by positivity)).2 (by linarith)
    have hq2' : 2 ≤ transportQ X M := Nat.le_floor (by exact hFloor2)
    have hq2 : 2 ≤ q := by
      change (2 : ℝ) ≤ (transportQ X M : ℝ)
      exact_mod_cast hq2'
    have hq : 0 < q := by linarith
    have hqU : q ≤ S / (8 * D) := Nat.floor_le (by positivity)
    have hqL : S ≤ 16 * D * q := by
      have hf : S / (8 * D) < q+1 := Nat.lt_floor_add_one _
      have hden : 0 < 8 * D := by positivity
      have he := (div_le_iff₀ hden).1 (show S/(8*D) ≤ 2*q by linarith)
      nlinarith only [he]
    have hqinv : 1 / q^2 ≤ 16 * D / S := by
      calc
        _ ≤ 1 / q := one_div_le_one_div_of_le hq (by nlinarith only [hq2])
        _ ≤ _ := (div_le_div_iff₀ hq hS).2 (by simpa only [one_mul] using hqL)
    have hqX : q ≤ X :=
      hqU.trans ((div_le_self hS.le (by linarith)).trans
        (hEqS.le.trans (Real.rpow_le_self_of_one_le (by linarith) (by linarith))))
    have hMX : M ≤ X := Real.rpow_le_self_of_one_le (by linarith) hm₁
    have hM_H : M ≤ H := Real.rpow_le_rpow_of_exponent_le (by linarith) hθm
    have hLogJ : 1 ≤ Real.log (2 * J) := by
      rw [← Real.log_exp 1]
      apply Real.log_le_log (Real.exp_pos _)
      have hHlarge' : 2 ≤ H := hHlarge
      dsimp only [J]
      linarith [Real.exp_one_lt_d9]
    have hLogq : 1 ≤ Real.log (3 * q) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
    have hLLq_nonneg : 0 ≤ Real.log (Real.log (3 * q)) := Real.log_nonneg hLogq
    have hlog_scale {v t : ℝ} (hv : 0 < v) (hvX : v ≤ X)
        (ht0 : 0 < t) (htX : t ≤ X) : Real.log (t * v) ≤ 2 * L := by
      rw [Real.log_mul ht0.ne' hv.ne']
      linarith only [Real.log_le_log hv hvX, Real.log_le_log ht0 htX]
    have hLogM : Real.log (2 * M) ≤ 2 * L := hlog_scale hM hMX (by norm_num) (by linarith)
    have hLogMnonneg : 0 ≤ Real.log (2 * M) := by
      have hM1 : 1 ≤ M := Real.one_le_rpow (by linarith) hmp.le
      exact Real.log_nonneg (by linarith)
    have hLogQ : Real.log (2 * q) ≤ 2 * L := hlog_scale hq hqX (by norm_num) (by linarith)
    have hLogQnonneg : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by linarith)
    have hLLQ : Real.log (Real.log (3 * q)) ≤ 2 * L :=
      (Real.log_le_self (by linarith)).trans (hlog_scale hq hqX (by norm_num) hX)
    have hJdiv : J / H ≤ 2 := (div_le_iff₀ hH).2 (by dsimp [J]; linarith)
    have hLogJN : 0 < Real.log (2 * J) := by linarith
    have hFactor : J / H * L^2 / Real.log (2*J) ≤ 2 * L^2 := by
      apply (div_le_iff₀ hLogJN).2
      calc
        _ ≤ 2 * L^2 := mul_le_mul_of_nonneg_right hJdiv (sq_nonneg _)
        _ = 2 * L^2 * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hLogJ (by positivity)
    have hPiece1 : (Real.log (2*M))^2 * D / S ≤ 12 * L^3 / S := by
      apply div_le_div_of_nonneg_right _ hS.le
      calc
        _ ≤ (2*L)^2 * (3*L) :=
          mul_le_mul (pow_le_pow_left₀ hLogMnonneg hLogM 2) hD3 hDpos.le (by positivity)
        _ = _ := by ring
    have hPiece2 : (Real.log (Real.log (3*q)))^2 / q^2 ≤ 192 * L^3 / S := by
      calc
        _ = (Real.log (Real.log (3*q)))^2 * (1 / q^2) := by ring
        _ ≤ (2*L)^2 * (16*D/S) :=
          mul_le_mul (pow_le_pow_left₀ hLLq_nonneg hLLQ 2) hqinv (by positivity) (by positivity)
        _ ≤ (2*L)^2 * (16*(3*L)/S) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hD3 (by norm_num)) hS.le) (by positivity)
        _ = _ := by ring
    have hT1 : X*L^2*Real.log (2*q)/(H*M) ≤ 2 * (L^3 / X^(θ+m-1)) := by
      calc
        _ ≤ X*L^2*(2*L)/(H*M) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLogQ (by positivity)) (by positivity)
        _ = _ := by
          dsimp [H, M]
          rw [Real.rpow_sub hXL, Real.rpow_add hXL, Real.rpow_one]
          have hHp : 0 < X^θ := hH
          have hMp : 0 < X^m := hM
          field_simp
    have hT2 :
        J/H*L^2/(Real.log (2*J)) *
          ((Real.log (2*M))^2 * D/S + (Real.log (Real.log (3*q)))^2/q^2) ≤
        408 * (L^5 / X^(m/2)) := by
      calc
        _ ≤ (2 * L^2) * (12*L^3/S + 192*L^3/S) :=
          mul_le_mul hFactor (add_le_add hPiece1 hPiece2) (by positivity) (by positivity)
        _ = _ := by rw [hEqS]; ring
    change 0 ≤ X*L^2*Real.log (2*q)/(H*M) +
      J/H*L^2/(Real.log (2*J)) *
        ((Real.log (2*M))^2*D/S + (Real.log (Real.log (3*q)))^2/q^2) ∧ _ ≤ F X
    exact ⟨by positivity, add_le_add hT1 hT2⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hF
    (hbds.mono fun _ hx ↦ hx.1) (hbds.mono fun _ hx ↦ hx.2)


/-- The power region of Theorem 2(c), using (5) above m = 1/2 and (4) below it. -/
theorem theorem2_power_phase_of_grh (grh : DirichletGRH)
    (projection : ShortProjectionInputs) (transport : LongTransportInputs)
    {θ m : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hm₀ : min (1/2) (1-θ) < m) (hm₁ : m ≤ 1) :
    WindowAlmostAll (fun X : ℝ ↦ X^θ) (fun X : ℝ ↦ X^m) := by
  rcases phase_union hθ₀ hθ₁ hm₀ with hp | ⟨ht, _, hm, hmHalf⟩
  · obtain ⟨hh, hM⟩ := power_projection_limits hθ₀ hp
    exact theorem2_projection_of_grh grh projection _ _
      ((power_window_guards hθ₀ hθ₁.le hm₁).mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.2⟩)
      hh hM
  · have hmPos : 0 < m := by linarith
    exact theorem2_transport_of_grh grh transport _ _
      (power_transport_guards hθ₀ hθ₁.le (by linarith)) (power_cutoff_growth 2 hmPos)
      (by simpa only [pow_one] using power_cutoff_growth 1 hθ₀)
      (power_transport_budget hθ₀ hθ₁ (by linarith) hm hm₁)

def oddAtTop : Filter ℕ := atTop ⊓ Filter.principal {N : ℕ | Odd N}

structure TernaryScaleConditions (H M : ℕ → ℝ) : Prop where
  window : ∀ᶠ N in oddAtTop, 1 ≤ H N ∧ H N ≤ (N : ℝ) / 4
  first : Tendsto (fun N => H N / ((Real.log (N : ℝ))^6 * (Real.log (2*H N))^2)) oddAtTop atTop
  second : Tendsto (fun N => M N / (Real.sqrt (N : ℝ) * Real.log (N : ℝ) *
    (Real.log (Real.log (N : ℝ))) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log (2*H N)))) oddAtTop atTop

noncomputable def oddPrimeMass (H : ℝ) (q b : ℕ) : ℝ :=
  ∑ p ∈ oddOuterPrimes H, if p % q = b then Real.log (p : ℝ) else 0

/-- The GRH prime-prefix estimate for a reduced progression, after discarding
prime powers and the prime 2. Its constant is uniform in the progression. -/
structure TernaryAnalyticInputs : Prop where
  bound : DirichletGRH → ∃ C : ℝ, 0 < C ∧
    ∀ (H : ℝ) (q b : ℕ), 2 ≤ H → 0 < q → b < q → Nat.Coprime b q →
      |oddPrimeMass H q b - H / (q.totient : ℝ)| ≤
        C * Real.sqrt H * (Real.log (2 * (q : ℝ) * H)) ^ 2

private theorem complex_moebius_norm_le_one (q : ℕ) :
    ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or q with h | h | h <;> simp [h]

private theorem complex_ramanujan_norm_le_totient (q : ℕ) (n : ℤ) :
    ‖ramanujan q n‖ ≤ q.totient := by
  unfold ramanujan
  calc
    _ ≤ ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ‖e ((a : ℝ) * (n : ℝ) / q)‖ :=
      norm_sum_le _ _
    _ = _ := by
      simp [Nat.totient_eq_card_coprime, norm_e, Nat.coprime_comm]

private theorem ternary_tail_term_bound (q N : ℕ) :
    ‖(ternarySeriesTerm q N).re‖ ≤ 1 / (q.totient : ℝ)^2 := by
  have h := complex_ramanujan_norm_le_totient q (N : ℤ)
  have hmu := complex_moebius_norm_le_one q
  by_cases hq : q = 0
  · simp [hq, ternarySeriesTerm]
  have hφ : 0 < (q.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq))
  calc
    _ ≤ ‖ternarySeriesTerm q N‖ := Complex.abs_re_le_norm _
    _ = (‖(ArithmeticFunction.moebius q : ℂ)‖ * ‖ramanujan q (N : ℤ)‖) /
        (q.totient : ℝ)^3 := by simp [ternarySeriesTerm]
    _ ≤ (1 * (q.totient : ℝ)) / (q.totient : ℝ)^3 := by
      exact div_le_div_of_nonneg_right (mul_le_mul hmu h (norm_nonneg _) zero_le_one) (by positivity)
    _ = _ := by field_simp

private theorem ternary_partial_norm_bound (N a k : ℕ) (ha : 1 ≤ a) :
    (∑ j ∈ Finset.range k, ‖(ternarySeriesTerm (j+a) N).re‖) ≤
      4 * Real.exp 4 / (a : ℝ) := by
  calc
    _ ≤ ∑ j ∈ Finset.range k, 1 / (((j+a).totient : ℕ) : ℝ)^2 :=
      Finset.sum_le_sum (fun j _ => ternary_tail_term_bound (j+a) N)
    _ = ∑ j ∈ Finset.Icc a (a+k-1), 1 / (j.totient : ℝ)^2 :=
      sum_range_shift_pos ha k (fun j : ℕ => (1 : ℝ) / (j.totient : ℝ)^2)
    _ ≤ _ := inv_totient_sq_finite_tail ha _

private theorem ternary_absolute_summable (N : ℕ) :
    Summable (fun q : ℕ => ‖(ternarySeriesTerm q N).re‖) := by
  apply (summable_nat_add_iff 1).mp
  apply summable_of_sum_range_le (fun _ => norm_nonneg _) (c := 4 * Real.exp 4)
  intro k
  simpa only [Nat.cast_one, div_one] using ternary_partial_norm_bound N 1 k le_rfl

private theorem ternary_upper_norm {N a : ℕ} (ha : 1 ≤ a) :
    ‖∑' j : ℕ, (ternarySeriesTerm (j+a) N).re‖ ≤ 4 * Real.exp 4 / (a : ℝ) := by
  let f : ℕ → ℝ := fun j => (ternarySeriesTerm (j+a) N).re
  let g : ℕ → ℝ := fun q => ‖(ternarySeriesTerm q N).re‖
  let C : ℝ := 4 * Real.exp 4 / (a : ℝ)
  change ‖∑' j : ℕ, f j‖ ≤ C
  have hs : Summable g := ternary_absolute_summable N
  have hshift : Summable (fun j : ℕ => ‖f j‖) := (summable_nat_add_iff (f := g) a).2 hs
  have hfinite (k : ℕ) : (∑ j ∈ Finset.range k, ‖f j‖) ≤ C :=
    ternary_partial_norm_bound N a k ha
  have hbound : (∑' j : ℕ, ‖f j‖) ≤ C := hshift.tsum_le_of_sum_range_le hfinite
  exact (norm_tsum_le_tsum_norm (f := f) hshift).trans hbound

private theorem ternary_series_cut_reindex (N Q : ℕ) :
    (∑ i ∈ Finset.range (Q+1), (ternarySeriesTerm i N).re) =
      ∑ q ∈ Finset.Icc 1 Q, (ternarySeriesTerm q N).re := by
  let f (q : ℕ) := (ternarySeriesTerm q N).re
  change (∑ i ∈ Finset.range (Q+1), f i) = ∑ q ∈ Finset.Icc 1 Q, f q
  have h := Finset.add_sum_erase (Finset.range (Q+1)) f
    (Finset.mem_range.mpr (show 0 < Q+1 by omega))
  have hset : (Finset.range (Q+1)).erase 0 = Finset.Icc 1 Q := by
    ext q
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
    omega
  have hzero : f 0 = 0 := by simp [f, ternarySeriesTerm]
  rw [hzero, zero_add, hset] at h
  exact h.symm

private theorem ternary_series_tail {N Q : ℕ} (hQ : 1 ≤ Q) :
    |seriesThree N - ∑ q ∈ Finset.Icc 1 Q, (ternarySeriesTerm q N).re| ≤
      4 * Real.exp 4 / (Q : ℝ) := by
  let f (q : ℕ) := (ternarySeriesTerm q N).re
  have hf : Summable f := (ternary_absolute_summable N).of_norm
  have hsplit := hf.sum_add_tsum_nat_add (Q+1)
  rw [ternary_series_cut_reindex N Q] at hsplit
  have hdiff : seriesThree N - (∑ q ∈ Finset.Icc 1 Q, f q) = ∑' j : ℕ, f (j+(Q+1)) :=
    (sub_eq_iff_eq_add).2 (by rw [add_comm]; exact hsplit.symm)
  rw [hdiff, ← Real.norm_eq_abs]
  calc
    _ ≤ 4 * Real.exp 4 / ((Q+1 : ℕ) : ℝ) := ternary_upper_norm (show 1 ≤ Q+1 by omega)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hQ)
      (by exact_mod_cast Nat.le_succ Q)

private theorem odd_prime_mem_data {H : ℝ} (hH : 0 ≤ H)
    {p : ℕ} (hp : p ∈ oddOuterPrimes H) :
    (p : ℝ) ≤ H ∧ p.Prime ∧ Odd p := by
  obtain ⟨hr, hpr, ho⟩ := Finset.mem_filter.mp hp
  exact ⟨(Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).trans (Nat.floor_le hH), hpr, ho⟩

set_option maxHeartbeats 1000000 in
private theorem ternary_one_modulus_bound {H Δ : ℝ} (hH : 1 ≤ H) (hΔ : 0 ≤ Δ)
    {q N : ℕ} (hq : 0 < q) (hHN : H ≤ N)
    (hprefix : ∀ b : ℕ, b < q → b.Coprime q →
      |oddPrimeMass H q b - H / (q.totient : ℝ)| ≤ Δ) :
    ‖(ArithmeticFunction.moebius q : ℂ)^2 / (q.totient : ℂ)^2 *
        (∑ p ∈ oddOuterPrimes H, (Real.log (p : ℝ) : ℂ) * ramanujan q ((N-p : ℕ) : ℤ))
      - (H : ℂ) * ternarySeriesTerm q N‖ ≤ Δ + (q : ℝ) * Real.log (2 * (q : ℝ)) := by
  classical
  let φ : ℝ := q.totient
  let c (p : ℕ) : ℂ := ramanujan q ((N : ℤ) - p)
  let u := (Finset.range q).filter (fun b => b.Coprime q)
  let s := oddOuterPrimes H
  let w (p : ℕ) : ℂ := (Real.log (p : ℝ) : ℂ)
  let a : ℂ := (ArithmeticFunction.moebius q : ℂ)^2 / (q.totient : ℂ)^2
  have hφ : 0 < φ := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hφ₁ : 1 ≤ φ := by dsimp [φ]; exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr hq)
  have hu : (u.card : ℝ) = φ := by
    simp [u, φ, Nat.totient_eq_card_coprime, Nat.coprime_comm]
  have hw (p : ℕ) (hp : p ∈ s) : (p : ℝ) ≤ H ∧ p.Prime ∧ Odd p :=
    odd_prime_mem_data (by linarith) hp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hwq (p : ℕ) (hp : p ∈ s) (hpc : ¬p.Coprime q) : p ≤ q :=
    Nat.le_of_dvd hq ((hw p hp).2.1.dvd_iff_not_coprime.mpr hpc)
  have hc (p : ℕ) : ‖c p‖ ≤ φ := complex_ramanujan_norm_le_totient _ _
  have ha : ‖a‖ ≤ 1 / φ ^ 2 := by
    dsimp [a, φ]
    simp only [norm_div, norm_pow, Complex.norm_natCast]
    have hm := pow_le_pow_left₀ (norm_nonneg _) (complex_moebius_norm_le_one q) 2
    exact div_le_div_of_nonneg_right (by simpa only [one_pow] using hm) (by positivity)
  have hzz (p : ℕ) (hp : p ∈ s) : ((N-p : ℕ) : ℤ) = (N : ℤ) - p := by
    exact Int.ofNat_sub (Nat.cast_le.mp ((hw p hp).1.trans hHN))
  have hunit :
      (∑ p ∈ s, if p.Coprime q then w p * c p else 0) =
        ∑ b ∈ u, (oddPrimeMass H q b : ℂ) * c b := by
    rw [ternary_prime_residue_decomposition hq]
    apply Finset.sum_congr rfl
    intro b _
    rw [oddPrimeMass, Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p % q = b <;> simp [hp, c]
  have hmain : a * ∑ b ∈ u, ((H / φ : ℝ) : ℂ) * c b =
      (H : ℂ) * ternarySeriesTerm q N := by
    rw [← Finset.mul_sum, ramanujan_shift_units_sum hq]
    simp only [Complex.ofReal_div, Complex.ofReal_natCast, a, φ, ternarySeriesTerm]
    have hnz : (q.totient : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
    rcases ArithmeticFunction.moebius_eq_or q with h | h | h
    all_goals rw [h]
    all_goals push_cast
    all_goals field_simp
    ring
  let v := s.filter (fun p => ¬p.Coprime q)
  have hv : v ⊆ Finset.range (q+1) := by
    intro p hp
    obtain ⟨hps, hpc⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hwq p hps hpc))
  have hv' : v ⊆ (Finset.range (q+1)).erase 0 := by
    intro p hp
    exact Finset.mem_erase.mpr ⟨(hw p (Finset.mem_filter.mp hp).1).2.1.ne_zero, hv hp⟩
  have hcard : (v.card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_le_card hv').trans (by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
      simp)
  have hnonunit :
      ‖∑ p ∈ v, w p * c p‖ ≤ (q : ℝ) * Real.log (2 * q) * φ := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _p ∈ v, Real.log (2 * (q : ℝ)) * φ := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpS, hpC⟩ := Finset.mem_filter.mp hp
        have hp₁ : 1 ≤ (p : ℝ) := by exact_mod_cast (hw p hpS).2.1.one_le
        have hpq : (p : ℝ) ≤ q := Nat.cast_le.mpr (hwq p hpS hpC)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hp₁)]
        exact mul_le_mul (Real.log_le_log (by linarith) (by linarith)) (hc p) (norm_nonneg _) (Real.log_nonneg (by linarith))
      _ = (v.card : ℝ) * (Real.log (2 * (q : ℝ)) * φ) := by simp
      _ ≤ _ := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_right hcard
        apply mul_nonneg (Real.log_nonneg ?_) hφ.le
        exact_mod_cast (show 1 ≤ 2*q by omega)
  have huniterr :
      ‖∑ b ∈ u, ((oddPrimeMass H q b - H / φ : ℝ) : ℂ) * c b‖ ≤ Δ * φ^2 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _b ∈ u, Δ * φ := by
        apply Finset.sum_le_sum
        intro b hb
        obtain ⟨hbr, hbc⟩ := Finset.mem_filter.mp hb
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hprefix b (Finset.mem_range.mp hbr) hbc) (hc b) (norm_nonneg _) hΔ
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hu]; ring
  have hsplit : (∑ p ∈ s, w p * c p) =
      (∑ p ∈ s, if p.Coprime q then w p * c p else 0) + ∑ p ∈ v, w p * c p := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.Coprime q <;> simp [hp]
  rw [show (∑ p ∈ s, w p * ramanujan q ((N-p : ℕ) : ℤ)) = ∑ p ∈ s, w p * c p by
    exact Finset.sum_congr rfl fun p hp => by rw [hzz p hp]]
  change ‖a * (∑ p ∈ s, w p * c p) - (H : ℂ) * ternarySeriesTerm q N‖ ≤ _
  rw [hsplit, hunit, ← hmain]
  have hid :
      a * ((∑ b ∈ u, (oddPrimeMass H q b : ℂ) * c b) + ∑ p ∈ v, w p * c p) -
          a * ∑ b ∈ u, ((H / φ : ℝ) : ℂ) * c b =
        a * ((∑ b ∈ u, ((oddPrimeMass H q b - H / φ : ℝ) : ℂ) * c b) + ∑ p ∈ v, w p * c p) := by
    simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hid, norm_mul]
  have hl : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*q by omega))
  calc
    _ ≤ (1 / φ^2) * (Δ * φ^2 + (q : ℝ) * Real.log (2*q) * φ) :=
      mul_le_mul ha ((norm_add_le _ _).trans (add_le_add huniterr hnonunit)) (norm_nonneg _) (by positivity)
    _ = Δ + ((q : ℝ) * Real.log (2*q)) / φ := by field_simp
    _ ≤ _ := add_le_add_right (div_le_self (mul_nonneg hqR.le hl) hφ₁) _

private theorem ternary_prime_model_bound {H Δ : ℝ} (hH : 1 ≤ H) (hΔ : 0 ≤ Δ)
    {N Q : ℕ} (hQ : 1 ≤ Q) (hHN : H ≤ N)
    (hprefix : ∀ q b : ℕ, 1 ≤ q → q ≤ Q → b < q → b.Coprime q →
      |oddPrimeMass H q b - H / (q.totient : ℝ)| ≤ Δ) :
    |(∑ p ∈ oddOuterPrimes H, Real.log (p : ℝ) * seriesCut Q (N-p)) - H * seriesThree N| ≤
      (Q : ℝ) * (Δ + (Q : ℝ) * Real.log (2 * Q)) + H * (4 * Real.exp 4 / (Q : ℝ)) := by
  classical
  let s := oddOuterPrimes H
  let I := Finset.Icc 1 Q
  let A (q : ℕ) : ℂ := (ArithmeticFunction.moebius q : ℂ)^2 / (q.totient : ℂ)^2 *
    ∑ p ∈ s, (Real.log (p : ℝ) : ℂ) * ramanujan q ((N-p : ℕ) : ℤ)
  let B (q : ℕ) : ℂ := (H : ℂ) * ternarySeriesTerm q N
  have hA : (∑ p ∈ s, Real.log (p : ℝ) * seriesCut Q (N-p)) = (∑ q ∈ I, A q).re := by
    simp only [seriesCut, Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    rw [show A q = ∑ p ∈ s, ((Real.log (p : ℝ) : ℂ) * seriesTerm q (N-p)) by
      simp only [A, Finset.mul_sum, seriesTerm]
      apply Finset.sum_congr rfl
      intro p _
      ring]
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hB : H * (∑ q ∈ I, (ternarySeriesTerm q N).re) = (∑ q ∈ I, B q).re := by
    simp [B, Complex.re_sum, Complex.mul_re, Finset.mul_sum]
  have hQpow : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hnorm : ‖∑ q ∈ I, (A q - B q)‖ ≤ (Q : ℝ) * (Δ + (Q : ℝ) * Real.log (2 * Q)) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _q ∈ I, (Δ + (Q : ℝ) * Real.log (2 * Q)) := by
        apply Finset.sum_le_sum
        intro q hq
        have hq₁ := (Finset.mem_Icc.mp hq).1
        have hqQ := (Finset.mem_Icc.mp hq).2
        have hqR : 1 ≤ (q : ℝ) := by exact_mod_cast hq₁
        have hqQR : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
        refine (ternary_one_modulus_bound hH hΔ hq₁ hHN
          (fun b hb hc => hprefix q b hq₁ hqQ hb hc)).trans ?_
        apply add_le_add_right
        apply mul_le_mul hqQR (Real.log_le_log (by linarith) (by linarith))
          (Real.log_nonneg (by linarith)) hQpow.le
      _ = _ := by simp [I]; ring
  let S := ∑ q ∈ I, (ternarySeriesTerm q N).re
  have heq : (∑ p ∈ s, Real.log (p : ℝ) * seriesCut Q (N-p)) - H * S =
      (∑ q ∈ I, (A q - B q)).re := by
    rw [hA, hB, Finset.sum_sub_distrib, Complex.sub_re]
  calc
    _ ≤ |(∑ p ∈ s, Real.log (p : ℝ) * seriesCut Q (N-p)) - H*S| +
        |H * (S-seriesThree N)| := by
      change |(∑ p ∈ s, Real.log (p : ℝ) * seriesCut Q (N-p))-H*seriesThree N| ≤ _
      rw [show (∑ p ∈ s, Real.log (p : ℝ) * seriesCut Q (N-p))-H*seriesThree N =
        ((∑ p ∈ s, Real.log (p : ℝ) * seriesCut Q (N-p)) - H*S) + H*(S-seriesThree N) by ring]
      exact abs_add_le _ _
    _ ≤ _ := by
      rw [heq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ H), abs_sub_comm S]
      exact add_le_add ((Complex.abs_re_le_norm _).trans hnorm)
        (mul_le_mul_of_nonneg_left (ternary_series_tail hQ) (by linarith))

private theorem ternary_window_targets {N : ℕ} {H : ℝ}
    (n : ℕ) (hn : n ∈ evenTargets ((N : ℝ)-H) H) :
    (N : ℝ)-H ≤ n ∧ (n : ℝ) ≤ ((N : ℝ)-H)+H :=
  ⟨(Finset.mem_filter.mp hn).2.1, (Finset.mem_filter.mp hn).2.2.1⟩

private theorem odd_nat_eventually : ∀ᶠ N in oddAtTop, Odd N :=
  Filter.Eventually.filter_mono inf_le_right (Filter.mem_principal.mpr (Set.Subset.refl _))

private theorem odd_nat_cast_tendsto : Tendsto (fun N : ℕ => (N : ℝ)) oddAtTop atTop :=
  tendsto_natCast_atTop_atTop.mono_left inf_le_left

private theorem ternary_scale_eventually {H M : ℕ → ℝ} (h : TernaryScaleConditions H M) :
    ∀ᶠ (N : ℕ) in oddAtTop, 1 ≤ Real.log (N : ℝ) ∧ 1 ≤ Real.log (Real.log (N : ℝ)) ∧
      1 ≤ Real.log (2*H N) ∧ 2 ≤ H N ∧ 1 ≤ M N := by
  have hL := Real.tendsto_log_atTop.comp odd_nat_cast_tendsto
  have hℓ := Real.tendsto_log_atTop.comp hL
  have ha : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hD : 0 < 8 / Real.log (2 : ℝ)^2 := by positivity
  filter_upwards [hL.eventually_ge_atTop 1, hℓ.eventually_ge_atTop 1,
    odd_nat_cast_tendsto.eventually_ge_atTop 1, h.window,
    h.first.eventually_ge_atTop (8 / Real.log (2 : ℝ)^2), h.second.eventually_ge_atTop 1]
    with N hLn hℓN hN hWin hHratio hMratio
  change 1 ≤ Real.log (N : ℝ) at hLn
  change 1 ≤ Real.log (Real.log (N : ℝ)) at hℓN
  have hK₀ : Real.log 2 ≤ Real.log (2*H N) := Real.log_le_log two_pos (by linarith [hWin.1])
  have hLL : 1 ≤ Real.log (N : ℝ)^6 := one_le_pow₀ hLn
  have hKK : Real.log 2 ^ 2 ≤ Real.log (2*H N)^2 := pow_le_pow_left₀ ha.le hK₀ 2
  have hHH := (le_div_iff₀ (mul_pos (pow_pos (by linarith) 6) (pow_pos (ha.trans_le hK₀) 2))).mp hHratio
  have hsc := mul_le_mul hLL hKK (sq_nonneg _) (by positivity : 0 ≤ Real.log (N:ℝ)^6)
  have hprod := mul_le_mul_of_nonneg_left hsc hD.le
  have h8 : 8 ≤ H N := by
    rw [one_mul, div_mul_cancel₀ _ (pow_ne_zero 2 ha.ne')] at hprod
    exact hprod.trans hHH
  have hK : 1 ≤ Real.log (2*H N) := by
    have hc : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    exact (Real.le_log_iff_exp_le (by positivity)).2 (by linarith)
  have hP : 1 ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) *
      Real.log (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log (2 * H N)) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hN) hLn)
      (Real.one_le_rpow hℓN (by norm_num))) (Real.one_le_sqrt.mpr hK)
  have hM := (le_div_iff₀ (by linarith : 0 < Real.sqrt (N : ℝ) * Real.log (N : ℝ) *
      Real.log (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log (2 * H N)))).mp hMratio
  exact ⟨hLn, hℓN, hK, by linarith, hP.trans (by simpa only [one_mul] using hM)⟩

private theorem ternary_H_tendsto {H M : ℕ → ℝ} (h : TernaryScaleConditions H M) :
    Tendsto H oddAtTop atTop := by
  refine tendsto_atTop_mono' _ ?_ h.first
  filter_upwards [ternary_scale_eventually h] with N hN
  have hD : 1 ≤ Real.log (N:ℝ)^6 * Real.log (2*H N)^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN.1) (one_le_pow₀ hN.2.2.1)
  exact div_le_self (by linarith [hN.2.2.2.1]) hD

private theorem ternary_ell_window_decay {H M : ℕ → ℝ} (h : TernaryScaleConditions H M) :
    Tendsto (fun N => Real.sqrt (Real.log (2*H N)) * Real.log (N:ℝ) / Real.sqrt (H N))
      oddAtTop (𝓝 0) := by
  have hUpper := h.first.inv_tendsto_atTop.sqrt
  rw [Real.sqrt_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · filter_upwards [ternary_scale_eventually h] with N hN
    have hL := hN.1
    positivity
  · filter_upwards [ternary_scale_eventually h] with N hN
    let L := Real.log (N:ℝ)
    let K := Real.log (2*H N)
    have hL : 1 ≤ L := hN.1
    have hK : 1 ≤ K := hN.2.2.1
    have hH : 0 < H N := by linarith [hN.2.2.2.1]
    have hd : 0 < L^6*K^2 := by positivity
    change Real.sqrt K * L / Real.sqrt (H N) ≤ Real.sqrt (H N / (L^6*K^2))⁻¹
    rw [inv_div, Real.sqrt_div hd.le]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ K), Real.sq_sqrt hd.le]
    have hll : L^2 ≤ L^6 := pow_le_pow_right₀ hL (by norm_num)
    have hkk : K ≤ K^2 := by nlinarith [sq_nonneg (K-1)]
    exact mul_le_mul_of_nonneg' hkk hll (by positivity) (by positivity) |>.trans_eq (mul_comm _ _)

private theorem log_power_div_sqrt_tendsto (m : ℕ) :
    Tendsto (fun x : ℝ => Real.log (2*x)^m / Real.sqrt x) atTop (𝓝 0) := by
  have ht := (isLittleO_log_rpow_rpow_atTop (m : ℝ)
    (s := 1/2) (by norm_num)).tendsto_div_nhds_zero.comp
      (tendsto_id.const_mul_atTop (r := (2:ℝ)) (by norm_num))
  have h := ht.const_mul (Real.sqrt 2)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  simp only [Function.comp_apply, id_eq, Real.rpow_natCast, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
  field_simp

/-- Retain the whole projected moment in the reflected even window, with
the extra outer-prime logarithm from (30). -/
theorem ternary_projected_variance (grh : DirichletGRH) (inputs : ShortProjectionInputs)
    {H M : ℕ → ℝ} (scales : TernaryScaleConditions H M)
    (hcut : ∀ᶠ N in oddAtTop, M N ≤ (N:ℝ)-H N) :
    Tendsto (fun N : ℕ => Real.log (2*H N) *
      ((∑ n ∈ evenTargets ((N:ℝ)-H N) (H N), (rCut (M N) n-M N*seriesFull n)^2) /
        (H N*(M N)^2))) oddAtTop (𝓝 0) := by
  let X : ℕ → ℝ := fun n => (n:ℝ)-H n
  let K : ℕ → ℝ := fun n => Real.log (2*H n)
  have hNat := odd_nat_cast_tendsto
  have hX : Tendsto X oddAtTop atTop := by
    apply tendsto_atTop_mono' oddAtTop _ (hNat.const_mul_atTop (by norm_num : (0:ℝ)<3/4))
    filter_upwards [scales.window] with n hn
    dsimp [X]
    linarith [hn.2]
  have hL := Real.tendsto_log_atTop.comp hX
  have hLL := Real.tendsto_log_atTop.comp hL
  have hH := ternary_H_tendsto scales
  have hK : ∀ᶠ n in oddAtTop, 1 ≤ K n := by
    filter_upwards [hH.eventually_ge_atTop (Real.exp 1)] with n hn
    have ha := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ 2*H n by
      linarith [Real.exp_pos (1:ℝ)])
    simpa [K] using ha
  have hKX : ∀ᶠ n in oddAtTop, K n ≤ Real.log (X n) := by
    filter_upwards [scales.window] with n hn
    exact Real.log_le_log (by linarith [hn.1]) (by dsimp [X]; linarith [hn.2])
  have hFirst : Tendsto (fun n => H n / projectionWidthScale (X n) (K n)) oddAtTop atTop := by
    refine tendsto_atTop_mono' oddAtTop ?_ scales.first
    filter_upwards [scales.window, hL.eventually_ge_atTop 1,hX.eventually_ge_atTop 1,hK] with n hn hl hx hk
    have hxn : X n ≤ (n:ℝ) := by dsimp [X]; linarith [hn.1]
    change 1 ≤ Real.log (X n) at hl
    have hlp : 0 < Real.log (X n) := by linarith
    have hkp : 0 < K n := by linarith
    have hlogs := Real.log_le_log (show 0 < X n by linarith) hxn
    change H n / projectionWidthScale (n:ℝ) (K n) ≤ _
    unfold projectionWidthScale
    exact div_le_div_of_nonneg_left (by linarith [hn.1]) (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hlogs 6) (sq_nonneg _))
  have hSecond : Tendsto (fun n => M n / projectionCutoffScale (X n) (K n)) oddAtTop atTop := by
    refine tendsto_atTop_mono' oddAtTop ?_ scales.second
    filter_upwards [scales.window,hK,hX.eventually_ge_atTop 1,hL.eventually_ge_atTop 1,
      hLL.eventually_ge_atTop 1, scales.second.eventually_ge_atTop 1] with n hn hk hx hl hll hr
    have hxn : X n ≤ (n:ℝ) := by dsimp [X]; linarith [hn.1]
    change 1 ≤ Real.log (X n) at hl
    change 1 ≤ Real.log (Real.log (X n)) at hll
    have hxp : 0 < X n := by linarith
    have hlp : 0 < Real.log (X n) := by linarith
    have hllp : 0 < Real.log (Real.log (X n)) := by linarith
    have hkp : 0 < K n := by linarith
    have hlogs := Real.log_le_log hxp hxn
    have hloglogs := Real.log_le_log hlp hlogs
    have hden : 0 < projectionCutoffScale (X n) (K n) := by
      unfold projectionCutoffScale
      positivity
    have hmono : projectionCutoffScale (X n) (K n) ≤ projectionCutoffScale (n:ℝ) (K n) := by
      unfold projectionCutoffScale
      have hprod : Real.sqrt (X n) * Real.log (X n) ≤
          Real.sqrt (n : ℝ) * Real.log (n : ℝ) :=
        mul_le_mul (Real.sqrt_le_sqrt hxn) hlogs hlp.le (Real.sqrt_nonneg _)
      have hpow : Real.log (Real.log (X n))^(3/2 : ℝ) ≤
          Real.log (Real.log (n : ℝ))^(3/2 : ℝ) :=
        Real.rpow_le_rpow hllp.le hloglogs (by norm_num)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hprod hpow (by positivity)
          (mul_nonneg (Real.sqrt_nonneg _) (hlp.le.trans hlogs))) (Real.sqrt_nonneg _)
    change 1 ≤ M n / projectionCutoffScale (n:ℝ) (K n) at hr
    have hp := (le_div_iff₀ (hden.trans_le hmono)).mp hr
    change M n / projectionCutoffScale (n:ℝ) (K n) ≤ _
    exact div_le_div_of_nonneg_left (by linarith) hden hmono
  obtain ⟨A,hA,tail⟩ := series_window_l2_tail
  exact projection_variance_limit (X := X) (H := H) (M := M) (K := K) inputs grh hA tail hX
    (by
      filter_upwards [scales.window,hcut,hK,hKX] with n hn hm hk hkx
      exact ⟨hn.1,by dsimp [X]; linarith [hn.2],hm,hk,hkx⟩) hFirst hSecond

private theorem ternary_full_prime_model_bound (inputs : TernaryAnalyticInputs)
    (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (H : ℝ), Odd N → 4 ≤ (N : ℝ) →
      2 ≤ H → H ≤ (N : ℝ)/4 → 1 ≤ Real.log (2*H) →
      |(∑ p ∈ oddOuterPrimes H, Real.log (p : ℝ)*seriesFull (N-p)) -
          H*seriesThree N| / H ≤
        C * (1 / Real.sqrt (Real.log (2*H)) +
          Real.sqrt (Real.log (2*H)) * Real.log N / Real.sqrt H +
          Real.log (2*H)^5 / Real.sqrt H + 1 / Real.log (2*H)^2) := by
  rcases inputs.bound hGRH with ⟨B, hB, hprefix⟩
  rcases series_window_l2_tail with ⟨D, hD, hl2⟩
  let A := 4 * Real.exp 4
  let V := Real.sqrt (Real.log 4) * D
  refine ⟨V + (32*B + 16) + A, by dsimp [V, A]; positivity, ?_⟩
  intro N H hOdd hN hH hHN hK
  let K := Real.log (2*H)
  let Q := ⌈K^2⌉₊
  let Δ := 16*B*Real.sqrt H*K^2
  have hK₀ : 0 < K := by dsimp [K]; linarith
  have hK₁ : 1 ≤ K := hK
  have hKsq : 1 ≤ K^2 := one_le_pow₀ hK₁
  have hqLo : K^2 ≤ (Q : ℝ) := Nat.le_ceil _
  have hqHi : (Q : ℝ) ≤ 2*K^2 := by
    have h := Nat.ceil_lt_add_one (sq_nonneg K)
    dsimp [Q]
    linarith
  have hqOneR : 1 ≤ (Q : ℝ) := hKsq.trans hqLo
  have hqOne : 1 ≤ Q := by exact_mod_cast hqOneR
  have hqPos : (0 : ℝ) < Q := by exact_mod_cast hqOne
  have hHPos : 0 < H := by linarith
  have hNlog : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hlog2 : Real.log 2 ≤ K := Real.log_le_log two_pos (by linarith)
  have hlogQ : Real.log Q ≤ 3*K := calc
    _ ≤ Real.log (2*K^2) := Real.log_le_log hqPos hqHi
    _ = Real.log 2 + 2*Real.log K := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hK₀.ne'), Real.log_pow]
      norm_num
    _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos hK₀]
  have hlog2Q : Real.log (2*(Q : ℝ)) ≤ 4*K := by
    rw [Real.log_mul (by norm_num) hqPos.ne']
    linarith
  have hbound q b (hq : 1 ≤ q) (hqQ : q ≤ Q) (hb : b < q) (hc : b.Coprime q) :
      |oddPrimeMass H q b - H / (q.totient : ℝ)| ≤ Δ := by
    have hqPosR : (0 : ℝ) < q := by exact_mod_cast hq
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hqQR : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have hhlog : Real.log (2*(q : ℝ)*H) ≤ 4*K := by
      rw [show 2*(q : ℝ)*H = (q : ℝ)*(2*H) by ring,
        Real.log_mul hqPosR.ne' (by positivity)]
      have h := Real.log_le_log hqPosR hqQR
      change Real.log (q : ℝ) + K ≤ 4*K
      linarith
    refine (hprefix H q b hH hq hb hc).trans ?_
    calc
      _ ≤ B*Real.sqrt H*(4*K)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg (by nlinarith)) hhlog 2)
          (by positivity)
      _ = Δ := by dsimp [Δ]; ring
  have hmod := ternary_prime_model_bound (by linarith : 1 ≤ H) hΔ hqOne
    (by linarith : H ≤ (N : ℝ)) hbound
  let E := (∑ n ∈ evenTargets ((N : ℝ)-H) H, (seriesFull n - seriesCut Q n)^2) / H
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hx : 2 ≤ (N : ℝ)-H := by linarith
  have hl2' := hl2 (evenTargets ((N : ℝ)-H) H) ((N : ℝ)-H) ((N : ℝ)-H) H
    Q hx le_rfl (by linarith) (by linarith) hqOne ternary_window_targets
  have hEbound : Real.sqrt E ≤ D * (1/K + Real.log N / Real.sqrt H) := by
    simp only [sq_abs] at hl2'
    refine hl2'.trans ?_
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply add_le_add
    · apply one_div_le_one_div_of_le hK₀
      have h := Real.sqrt_monotone hqLo
      rwa [Real.sqrt_sq hK₀.le] at h
    · exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith))
        (Real.sqrt_nonneg _)
  have hOuter := ternary_outer_cs hOdd (show 1 ≤ H by linarith)
    (show H ≤ (N : ℝ) by linarith) (show 0 ≤ (1 : ℝ) by norm_num) hE
      (fun n => seriesFull n - seriesCut Q n) (by
        dsimp [E]
        rw [one_pow, mul_one, mul_div_cancel₀ _ hHPos.ne'])
  have hSqrt : Real.sqrt K / K = 1 / Real.sqrt K := by
    have h := Real.sq_sqrt hK₀.le
    field_simp
    nlinarith
  have hTail : |∑ p ∈ oddOuterPrimes H, Real.log (p : ℝ) *
      (seriesFull (N-p) - seriesCut Q (N-p))| / H ≤
      V * (1 / Real.sqrt K + Real.sqrt K * Real.log N / Real.sqrt H) := by
    apply (div_le_iff₀ hHPos).2
    refine hOuter.trans ?_
    rw [mul_one, mul_assoc (Real.log 4) (Real.log (2*H)), Real.sqrt_mul (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)),
      Real.sqrt_mul hK₀.le]
    change H * (Real.sqrt (Real.log 4) * (Real.sqrt K * Real.sqrt E)) ≤ _
    calc
      _ ≤ H * (Real.sqrt (Real.log 4) * (Real.sqrt K *
          (D * (1 / K + Real.log N / Real.sqrt H)))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hEbound (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hHPos.le
      _ = _ := by dsimp [V]; rw [← hSqrt]; ring
  have hAP : (Q : ℝ) * (Δ+(Q : ℝ)*Real.log (2*Q)) / H ≤
      (32*B+16)*(K^5 / Real.sqrt H) := by
    have hk4 : K^4 ≤ K^5 := pow_le_pow_right₀ hK₁ (by norm_num)
    have hsH : 1 ≤ Real.sqrt H := Real.one_le_sqrt.mpr (by linarith)
    have hlog0 : 0 ≤ Real.log (2*(Q : ℝ)) := Real.log_nonneg (by linarith)
    have hqΔ : (Q:ℝ)*Δ ≤ 32*B*Real.sqrt H*K^5 := calc
      _ ≤ (2*K^2)*Δ := mul_le_mul_of_nonneg_right hqHi hΔ
      _ = 32*B*Real.sqrt H*K^4 := by dsimp [Δ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk4 (by positivity)
    have hq2 : (Q:ℝ)*(Q:ℝ)*Real.log (2*(Q:ℝ)) ≤ 16*K^5*Real.sqrt H := calc
      _ ≤ (2*K^2)*(2*K^2)*(4*K) := by gcongr
      _ = 16*K^5 := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hsH
    apply (div_le_iff₀ hHPos).2
    calc
      _ ≤ 32*B*Real.sqrt H*K^5 + 16*K^5*Real.sqrt H := by
        rw [mul_add]
        exact add_le_add hqΔ (by simpa only [mul_assoc] using hq2)
      _ = _ := by
        have hsq := Real.sq_sqrt hHPos.le
        have hSq' : K^5 / Real.sqrt H * H = K^5 * Real.sqrt H := by
          apply (div_mul_eq_mul_div _ _ _).trans
          apply (div_eq_iff (Real.sqrt_ne_zero'.mpr hHPos)).2
          rw [mul_assoc, ← pow_two, hsq]
        rw [mul_assoc (32*B+16), hSq']
        ring
  have hA : A / (Q : ℝ) ≤ A / K^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hqLo
  let P := ∑ p ∈ oddOuterPrimes H, Real.log (p : ℝ)*seriesFull (N-p)
  let R := ∑ p ∈ oddOuterPrimes H, Real.log (p : ℝ)*seriesCut Q (N-p)
  have hDiff : P-R = ∑ p ∈ oddOuterPrimes H, Real.log (p : ℝ) *
      (seriesFull (N-p) - seriesCut Q (N-p)) := by simp [P, R, mul_sub, Finset.sum_sub_distrib]
  change |P - H*seriesThree N| / H ≤ _
  calc
    _ ≤ |P-R|/H + |R-H*seriesThree N|/H := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hHPos.le
      rw [show P-H*seriesThree N = (P-R)+(R-H*seriesThree N) by ring]
      exact abs_add_le _ _
    _ ≤ _ := by
      rw [hDiff]
      have hModel : |R-H*seriesThree N| / H ≤
          (32*B+16)*(K^5 / Real.sqrt H) + A/K^2 := calc
        _ ≤ ((Q : ℝ)*(Δ+(Q : ℝ)*Real.log (2*Q)) + H*(A/(Q:ℝ))) / H :=
          div_le_div_of_nonneg_right hmod hHPos.le
        _ = (Q : ℝ)*(Δ+(Q : ℝ)*Real.log (2*Q))/H + A/(Q:ℝ) := by field_simp
        _ ≤ _ := add_le_add hAP hA
      apply (add_le_add hTail hModel).trans
      have hv : 0 ≤ V := by dsimp [V]; positivity
      change V * (1 / Real.sqrt K + Real.sqrt K * Real.log N / Real.sqrt H) +
          ((32*B+16)*(K^5/Real.sqrt H) + A/K^2) ≤
        (V+(32*B+16)+A) *
          (1/Real.sqrt K + Real.sqrt K*Real.log N/Real.sqrt H + K^5/Real.sqrt H + 1/K^2)
      let C := V+(32*B+16)+A
      let a := 1/Real.sqrt K + Real.sqrt K*Real.log N/Real.sqrt H
      let b := K^5/Real.sqrt H
      let c := 1/K^2
      have ha : 0 ≤ a := by dsimp [a]; positivity
      have hb : 0 ≤ b := by dsimp [b]; positivity
      have hc : 0 ≤ c := by dsimp [c]; positivity
      have hA0 : 0 ≤ A := by dsimp [A]; positivity
      calc
        _ = V*a + ((32*B+16)*b + A*c) := by dsimp [a, b, c]; ring
        _ ≤ C*a + (C*b + C*c) := by
          exact add_le_add (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) ha)
            (add_le_add (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hb)
              (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hc))
        _ = _ := by dsimp [C, a, b, c]; ring

private theorem ternary_cut_splits {H M : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hH : 1 ≤ H) (hHN : H < N) :
    ternaryCut H M N =
      (∑ p ∈ oddOuterPrimes H, Real.log (p : ℝ) * rCut M (N-p)) +
      (if (2 : ℝ) ≤ H then Real.log 2 * rCut M (N-2) else 0) := by
  classical
  let s := (Finset.range N).filter (fun p : ℕ => (p : ℝ) ≤ H)
  let t := oddOuterPrimes H
  let u : Finset ℕ := if (2 : ℝ) ≤ H then {2} else ∅
  have hm (p : ℕ) : p ∈ t ↔ (p : ℝ) ≤ H ∧ p.Prime ∧ Odd p := by
    refine ⟨odd_prime_mem_data (by linarith), ?_⟩
    rintro ⟨hpH, hpP, hpO⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hpH)), hpP, hpO⟩
  have hs : s.filter Nat.Prime = t ∪ u := by
    ext p
    simp only [s, Finset.mem_filter, Finset.mem_range, Finset.mem_union, hm]
    have hpN : (p : ℝ) ≤ H → p < N := fun hp => Nat.cast_lt.mp (hp.trans_lt hHN)
    constructor
    · rintro ⟨⟨_, hpc⟩, hpr⟩
      rcases hpr.eq_two_or_odd' with rfl | ho
      · exact Or.inr (by simp only [u, ite_eq_left (show (2 : ℝ) ≤ H by exact_mod_cast hpc), Finset.mem_singleton])
      · exact Or.inl ⟨hpc, hpr, ho⟩
    · rintro (⟨hpc, hpr, _⟩ | hpu)
      · exact ⟨⟨hpN hpc, hpc⟩, hpr⟩
      · by_cases hh : (2 : ℝ) ≤ H
        · have hpeq : p = 2 := by simpa [u, hh] using hpu
          subst p
          exact ⟨⟨by omega, hh⟩, Nat.prime_two⟩
        · simp [u, hh] at hpu
  have hdu : Disjoint t u := by
    apply Finset.disjoint_left.2
    intro p hpt hpu
    by_cases hh : (2 : ℝ) ≤ H
    · have hp2 : p = 2 := by simpa [u, hh] using hpu
      subst p
      exact (by decide : ¬Odd (2 : ℕ)) ((hm _).mp hpt).2.2
    · simp [u, hh] at hpu
  have hmain : (∑ p ∈ s, weightedPrime p * rCut M (N-p)) =
      ∑ p ∈ s.filter Nat.Prime, weightedPrime p * rCut M (N-p) := by
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases pp : p.Prime <;> simp [weightedPrime, FareyGoldbach.primeWeight, pp]
  unfold ternaryCut
  change (∑ p ∈ s, _) = _
  rw [hmain, hs, Finset.sum_union hdu]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    simp [weightedPrime, FareyGoldbach.primeWeight, ((hm p).mp hp).2.1]
  · by_cases hh : (2 : ℝ) ≤ H <;> simp [u, hh, weightedPrime, FareyGoldbach.primeWeight, Nat.prime_two]

private theorem odd_binary_pointwise {N : ℕ} (hN : Odd N) (M : ℝ) :
    0 ≤ rCut M N ∧ rCut M N ≤ 2 * Real.log 2 * Real.log N := by
  classical
  let s := (positiveIndices N).filter (fun p : ℕ => (p : ℝ) ≤ M)
  have hs (p : ℕ) (hp : p ∈ s) : p < N ∧ (p : ℝ) ≤ M :=
    ⟨Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
      (Finset.mem_filter.mp hp).2⟩
  have hsub : s.filter (fun p => p.Prime ∧ (N-p).Prime) ⊆ {2,N-2} := by
    intro p hp
    obtain ⟨hpp, hpq⟩ := (Finset.mem_filter.mp hp).2
    have hpN := (hs p (Finset.mem_filter.mp hp).1).1
    rcases hpp.eq_two_or_odd' with h | h₁
    · simp [h]
    rcases hpq.eq_two_or_odd' with h | h₂
    · have : p = N-2 := by omega
      simp [this]
    · exfalso
      exact (Nat.not_even_iff_odd.mpr h₂) (Nat.Odd.sub_odd hN h₁)
  constructor
  · exact Finset.sum_nonneg (fun p _ => pairWeight_nonneg N p)
  change (∑ p ∈ s, pairWeight N p) ≤ _
  have htake : (∑ p ∈ s, pairWeight N p) =
      ∑ p ∈ s.filter (fun p => p.Prime ∧ (N-p).Prime), pairWeight N p := by
    symm
    apply Finset.sum_filter_of_ne
    intro p _ hp
    by_cases h₁ : p.Prime
    · refine ⟨h₁, ?_⟩
      by_contra h₂
      exact hp (by simp [pairWeight, weightedPrime, FareyGoldbach.primeWeight, h₂])
    · exact (hp (by simp [pairWeight, weightedPrime, FareyGoldbach.primeWeight, h₁])).elim
  rw [htake]
  have hlog (p : ℕ) (hp : p ≤ N) : weightedPrime p ≤ Real.log N := by
    by_cases h : p.Prime
    · simpa [weightedPrime, FareyGoldbach.primeWeight, h] using
        Real.log_le_log (by exact_mod_cast h.pos : (0 : ℝ) < p) (Nat.cast_le.mpr hp)
    · simpa [weightedPrime, FareyGoldbach.primeWeight, h] using
        Real.log_nonneg (by obtain ⟨k, hk⟩ := hN; exact_mod_cast (show 1 ≤ N by omega))
  calc
    _ ≤ ∑ p ∈ ({2,N-2} : Finset ℕ), pairWeight N p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => pairWeight_nonneg N p)
    _ ≤ ∑ _p ∈ ({2,N-2} : Finset ℕ), Real.log 2 * Real.log N := by
      apply Finset.sum_le_sum
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · simp only [pairWeight, weightedPrime, FareyGoldbach.primeWeight, Nat.prime_two, ite_true]
        apply mul_le_mul_of_nonneg_left
        · exact hlog (N-2) (Nat.sub_le ..)
        · exact Real.log_nonneg (by norm_num)
      · rw [Finset.mem_singleton.mp hp]
        by_cases hN₂ : 2 ≤ N
        · rw [pairWeight, show N-(N-2) = 2 by omega, mul_comm]
          have hw : weightedPrime 2 = Real.log 2 := by simp [weightedPrime, FareyGoldbach.primeWeight, Nat.prime_two]
          rw [hw]
          exact mul_le_mul_of_nonneg_left (hlog (N-2) (Nat.sub_le ..)) (Real.log_nonneg (by norm_num))
        · have h₁ : N = 1 := by obtain ⟨k, hk⟩ := hN; omega
          rw [h₁]
          simp [pairWeight, weightedPrime, FareyGoldbach.primeWeight]
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by
        apply mul_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg _)
        obtain ⟨k, hk⟩ := hN
        exact_mod_cast (show 1 ≤ N by omega))
      exact_mod_cast ((Finset.card_insert_le (a := 2) (s := ({N-2} : Finset ℕ))).trans
        (by simp))

/-- The GRH averaging of the binary singular series over reflected odd primes. -/
theorem ternary_series_prime_average (inputs : TernaryAnalyticInputs) (hGRH : DirichletGRH)
    {H M : ℕ → ℝ} (h : TernaryScaleConditions H M) :
    Tendsto (fun N => |(∑ p ∈ oddOuterPrimes (H N), Real.log (p : ℝ)*seriesFull (N-p)) -
      H N * seriesThree N| / H N) oddAtTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := ternary_full_prime_model_bound inputs hGRH
  have hH := ternary_H_tendsto h
  have hK := Real.tendsto_log_atTop.comp (hH.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hInvK := (Real.tendsto_sqrt_atTop.comp hK).inv_tendsto_atTop
  have hInvKsq := (hK.atTop_mul_atTop₀ hK).inv_tendsto_atTop
  have hh := (((hInvK.add (ternary_ell_window_decay h)).add
    ((log_power_div_sqrt_tendsto 5).comp hH)).add hInvKsq).const_mul C
  simp only [zero_add, mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [ternary_scale_eventually h] with N hN
    exact div_nonneg (abs_nonneg _) (by linarith [hN.2.2.2.1])
  · filter_upwards [odd_nat_eventually, odd_nat_cast_tendsto.eventually_ge_atTop 4,
      h.window, ternary_scale_eventually h] with N hOdd hN hW hS
    simpa only [one_div, pow_two, Function.comp_apply, Pi.inv_apply] using
      hbound N (H N) hOdd hN hS.2.2.2.1 hW.2 hS.2.2.1

/-- The unexceptional projected variance required for the reflection step. -/
noncomputable def ternaryVariance (H M : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ evenTargets ((N:ℝ)-H) H, (rCut M n - M * seriesFull n)^2) / (H*M^2)

set_option maxHeartbeats 600000 in
private theorem ternary_cut_tendsto_of_projection (inputs : TernaryAnalyticInputs)
    (hGRH : DirichletGRH) {H M : ℕ → ℝ} (h : TernaryScaleConditions H M)
    (hVariance : Tendsto (fun N => Real.log (2*H N)*ternaryVariance (H N) (M N) N)
      oddAtTop (𝓝 0)) :
    Tendsto (fun N => |ternaryCut (H N) (M N) N - H N * M N * seriesThree N| / (H N*M N))
      oddAtTop (𝓝 0) := by
  let A (N : ℕ) : ℝ := ∑ p ∈ oddOuterPrimes (H N), Real.log (p : ℝ)*seriesFull (N-p)
  let E (N : ℕ) := ternaryVariance (H N) (M N) N
  let P (N : ℕ) := Real.sqrt (Real.log 4 * (Real.log (2*H N)*E N))
  let Q (N : ℕ) := |A N - H N*seriesThree N|/H N
  let B := 2 * (Real.log 2)^2
  let R (N : ℕ) := B * (H N / ((Real.log (N : ℝ))^6*(Real.log (2*H N))^2))⁻¹
  have hP : Tendsto P oddAtTop (𝓝 0) := by
    simpa [P, E] using (hVariance.const_mul (Real.log 4)).sqrt
  have hQ : Tendsto Q oddAtTop (𝓝 0) := ternary_series_prime_average inputs hGRH h
  have hR : Tendsto R oddAtTop (𝓝 0) := by
    simpa [R] using h.first.inv_tendsto_atTop.const_mul B
  have hTotal := (hP.add hQ).add hR
  simp only [add_zero] at hTotal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTotal ?_ ?_
  · filter_upwards [ternary_scale_eventually h] with N hS
    exact div_nonneg (abs_nonneg _) (by have := hS.2.2.2.1; have := hS.2.2.2.2; positivity)
  · filter_upwards [odd_nat_eventually, odd_nat_cast_tendsto.eventually_ge_atTop 4,
      h.window, ternary_scale_eventually h] with N hOdd hN hW hS
    let L := Real.log (N:ℝ)
    let K := Real.log (2*H N)
    let U := H N * M N
    have hL : 1 ≤ L := hS.1
    have hK : 1 ≤ K := hS.2.2.1
    have hH : 0 < H N := by linarith [hW.1]
    have hM : 1 ≤ M N := hS.2.2.2.2
    have hMp : 0 < M N := by linarith
    have hU : 0 < U := mul_pos hH hMp
    have hHN : H N < N := by linarith [hW.2]
    have hNat : 3 ≤ N := by exact_mod_cast (show (3 : ℝ) ≤ N by linarith)
    have hN₂ : 2 ≤ N := by omega
    have hOdd₂ : Odd (N-2) := Nat.Odd.sub_even hN₂ hOdd (by decide)
    have hE₀ : 0 ≤ E N := by dsimp [E,ternaryVariance]; positivity
    let F := ∑ p ∈ oddOuterPrimes (H N), Real.log (p : ℝ) *
      (rCut (M N) (N-p) - M N * seriesFull (N-p))
    let G := if (2 : ℝ) ≤ H N then Real.log 2 * rCut (M N) (N-2) else 0
    have hF : |F| ≤ U * P N := by
      have hh := ternary_outer_cs hOdd hW.1 hHN.le hMp.le hE₀
        (fun n => rCut (M N) n - M N * seriesFull n) (by
          dsimp [E, ternaryVariance]
          rw [mul_div_cancel₀ _ (by positivity)])
      simpa only [mul_assoc, F, U, P] using hh
    have hG : |G| ≤ B * L := by
      obtain ⟨hr₀, hr₁⟩ := odd_binary_pointwise hOdd₂ (M N)
      have hlog : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
      have hn₂ : (0 : ℝ) < (N-2 : ℕ) := by exact_mod_cast (show 0 < N-2 by omega)
      have hl₂ : Real.log ((N-2 : ℕ) : ℝ) ≤ L :=
        Real.log_le_log hn₂ (Nat.cast_le.mpr (Nat.sub_le ..))
      by_cases hg : (2 : ℝ) ≤ H N
      · dsimp [G]
        rw [ite_eq_left hg, abs_of_nonneg (mul_nonneg hlog hr₀)]
        calc
          _ ≤ Real.log 2 * (2 * Real.log 2 * Real.log ((N-2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hr₁ hlog
          _ = B * Real.log ((N-2 : ℕ) : ℝ) := by dsimp [B]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hl₂ (by dsimp [B]; positivity)
      · dsimp [G]
        rw [ite_eq_right hg, abs_zero]
        exact mul_nonneg (by dsimp [B]; positivity) (by linarith)
    have hGr : |G| ≤ U * R N := calc
      _ ≤ B*L := hG
      _ ≤ B*(M N * (L^6*K^2)) := by
        apply mul_le_mul_of_nonneg_left _ (by dsimp [B]; positivity)
        have hL₆ : L ≤ L^6 := by simpa using (pow_le_pow_right₀ hL (show 1 ≤ (6:ℕ) by norm_num))
        exact hL₆.trans ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ hK)).trans
          (le_mul_of_one_le_left (by positivity) hM))
      _ = _ := by dsimp [R, U, K, L]; rw [inv_div]; field_simp
    have hExp : ternaryCut (H N) (M N) N - U*seriesThree N =
        F + M N*(A N-H N*seriesThree N) + G := by
      rw [ternary_cut_splits hNat hW.1 hHN]
      simp only [F, A, G, U, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      have hsum : (∑ p ∈ oddOuterPrimes (H N), Real.log (p : ℝ) *
          (M N * seriesFull (N-p))) =
        ∑ p ∈ oddOuterPrimes (H N), M N * (Real.log (p : ℝ)*seriesFull (N-p)) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hsum]
      ring
    change |ternaryCut (H N) (M N) N - U*seriesThree N| / U ≤ (P N + Q N) + R N
    apply (div_le_iff₀ hU).2
    rw [hExp]
    calc
      _ ≤ |F| + |M N*(A N-H N*seriesThree N)| + |G| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ _ := by
        have hm : |M N * (A N-H N*seriesThree N)| = U * Q N := by
          rw [abs_mul, abs_of_nonneg hMp.le]
          dsimp [U, Q]
          field_simp
        rw [hm]
        exact (add_le_add (add_le_add hF (le_refl (U*Q N))) hGr).trans_eq (by ring)

private theorem ternary_scale_double {H Y : ℕ → ℝ} (h : TernaryScaleConditions H Y) :
    TernaryScaleConditions H (fun N => 2*Y N) := by
  refine ⟨h.window,h.first,?_⟩
  simpa only [mul_div_assoc] using h.second.const_mul_atTop (by norm_num : (0 : ℝ) < 2)

private theorem ternary_scale_saturated {H M : ℕ → ℝ} (h : TernaryScaleConditions H M) :
    TernaryScaleConditions H (fun N => (N : ℝ) - H N) := by
  refine ⟨h.window,h.first,?_⟩
  have hBase := isLittleO_log_rpow_rpow_atTop (3:ℝ) (s := 1/2) (by norm_num)
  have hz : Tendsto (fun N : ℕ => (Real.log (N:ℝ))^3 / Real.sqrt (N:ℝ))
      oddAtTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [Function.comp_def, ← Real.sqrt_eq_rpow, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
        Real.rpow_natCast] using hBase.tendsto_div_nhds_zero.comp odd_nat_cast_tendsto
    · filter_upwards [ternary_scale_eventually h, odd_nat_cast_tendsto.eventually_ge_atTop 1] with N hS hN
      exact div_pos (pow_pos (show 0 < Real.log (N : ℝ) by linarith [hS.1]) 3)
        (Real.sqrt_pos.mpr (show 0 < (N : ℝ) by linarith))
  have hLower : Tendsto (fun N : ℕ => (3/4:ℝ)*(Real.sqrt (N : ℝ)/(Real.log (N:ℝ))^3))
      oddAtTop atTop := by
    simpa only [Function.comp_def, inv_div] using
      (tendsto_inv_nhdsGT_zero.comp hz).const_mul_atTop (by norm_num : 0 < (3/4:ℝ))
  refine tendsto_atTop_mono' _ ?_ hLower
  filter_upwards [ternary_scale_eventually h, h.window, odd_nat_cast_tendsto.eventually_ge_atTop 1]
    with N hS hW hN
  let L := Real.log (N:ℝ)
  let l := Real.log L
  let K := Real.log (2*H N)
  have hL : 1 ≤ L := hS.1
  have hl : 1 ≤ l := hS.2.1
  have hK : 1 ≤ K := hS.2.2.1
  have hLl : l ≤ L := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLK : K ≤ L := Real.log_le_log (by linarith [hW.1]) (by linarith [hW.2])
  have hNp : 0 < (N:ℝ) := by linarith
  have hL₀ : 0 < L := by linarith
  have hl₀ : 0 < l := by linarith
  have hK₀ : 0 < K := by linarith
  let D := Real.sqrt (N:ℝ) * L * l^(3/2:ℝ) * Real.sqrt K
  have hD : 0 < D := by dsimp [D]; positivity
  have hDd : D ≤ Real.sqrt (N:ℝ) * L^3 := by
    calc
      _ ≤ Real.sqrt (N:ℝ) * L * L^(3/2:ℝ) * Real.sqrt L := by
        dsimp [D]
        gcongr
      _ = (Real.sqrt (N:ℝ)*L)*(L^(3/2:ℝ)*Real.sqrt L) := by ring
      _ = _ := by
        have hroot : L^(3/2:ℝ)*Real.sqrt L = L^2 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL₀,
            show (3/2:ℝ)+1/2 = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
        rw [hroot]
        ring
  have hNum : (3/4:ℝ)*(N:ℝ) ≤ (N:ℝ)-H N := by linarith [hW.2]
  change (3/4:ℝ)*(Real.sqrt (N : ℝ)/L^3) ≤ ((N:ℝ)-H N)/D
  calc
    _ = ((3/4:ℝ)*(N:ℝ)) / (Real.sqrt (N:ℝ)*L^3) := by
      field_simp
      nlinarith [Real.sq_sqrt hNp.le]
    _ ≤ ((3/4:ℝ)*(N:ℝ)) / D :=
      div_le_div_of_nonneg_left (by positivity) hD hDd
    _ ≤ _ := div_le_div_of_nonneg_right hNum hD.le

private theorem ternary_cut_positive_rep {H M : ℝ} {N : ℕ} (hp : 0 < ternaryCut H M N) :
    ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁+p₂+p₃=N ∧
      (p₁ : ℝ) ≤ H ∧ (p₂ : ℝ) ≤ M := by
  classical
  unfold ternaryCut at hp
  obtain ⟨p₁,hp₁,hwp₁⟩ := Finset.sum_pos_iff_of_nonneg (fun p _ =>
    mul_nonneg (weightedPrime_nonneg p) (Finset.sum_nonneg (fun q _ => pairWeight_nonneg (N-p) q))) |>.mp hp
  have hP₁ : p₁.Prime := by
    by_contra h
    simp [weightedPrime, FareyGoldbach.primeWeight, h] at hwp₁
  have hR : 0 < rCut M (N-p₁) :=
    pos_of_mul_pos_right hwp₁ (weightedPrime_nonneg _)
  unfold rCut at hR
  obtain ⟨p₂,hp₂,hwp₂⟩ := Finset.sum_pos_iff_of_nonneg (fun p _ => pairWeight_nonneg (N-p₁) p) |>.mp hR
  have hP₂ : p₂.Prime := by
    by_contra h
    simp [pairWeight, weightedPrime, FareyGoldbach.primeWeight, h] at hwp₂
  have hP₃ : (N-p₁-p₂).Prime := by
    by_contra h
    simp [pairWeight, weightedPrime, FareyGoldbach.primeWeight, h] at hwp₂
  refine ⟨p₁,p₂,N-p₁-p₂,hP₁,hP₂,hP₃,?_,(Finset.mem_filter.mp hp₁).2,(Finset.mem_filter.mp hp₂).2⟩
  have hPN₁ := Finset.mem_range.mp (Finset.mem_filter.mp hp₁).1
  have hPN₂ := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1
  omega

private theorem ternary_cut_mono {H A B : ℝ} (N : ℕ) (h : A ≤ B) :
    ternaryCut H A N ≤ ternaryCut H B N := by
  unfold ternaryCut
  apply Finset.sum_le_sum
  intro p _
  exact mul_le_mul_of_nonneg_left (rCut_mono _ h) (weightedPrime_nonneg _)

/-- Pointwise ternary Goldbach with two restricted primes, assuming Dirichlet GRH. -/
theorem corollary2_ternary_of_grh (grh : DirichletGRH)
    (short : ShortProjectionInputs) (arithmetic : TernaryAnalyticInputs)
    {H M : ℕ → ℝ} (scales : TernaryScaleConditions H M)
    (hcut : ∀ᶠ (N : ℕ) in oddAtTop, M N ≤ (N:ℝ)-H N) :
    Tendsto (fun N => |ternaryCut (H N) (M N) N - H N * M N * seriesThree N| / (H N*M N))
      oddAtTop (𝓝 0) :=
  ternary_cut_tendsto_of_projection arithmetic grh scales
    (ternary_projected_variance grh short scales hcut)

/-- Dyadic second summand interval in the pointwise ternary asymptotic. -/
theorem corollary2_ternary_dyadic_of_grh (grh : DirichletGRH)
    (short : ShortProjectionInputs) (arithmetic : TernaryAnalyticInputs)
    {H Y : ℕ → ℝ} (scales : TernaryScaleConditions H Y)
    (hcut : ∀ᶠ (N : ℕ) in oddAtTop, 2*Y N ≤ (N:ℝ)-H N) :
    Tendsto (fun N => |ternaryCut (H N) (2*Y N) N - ternaryCut (H N) (Y N) N -
      H N*Y N*seriesThree N| / (H N*Y N)) oddAtTop (𝓝 0) := by
  have hc₁ : ∀ᶠ (N : ℕ) in oddAtTop, Y N ≤ (N:ℝ)-H N := by
    filter_upwards [hcut, ternary_scale_eventually scales] with N hcut hy
    linarith [hy.2.2.2.2]
  have ht₁ := corollary2_ternary_of_grh grh short arithmetic scales hc₁
  have ht₂ := corollary2_ternary_of_grh grh short arithmetic (ternary_scale_double scales) hcut
  have hTop := (ht₂.const_mul 2).add ht₁
  simp only [mul_zero,add_zero] at hTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTop ?_ ?_
  · filter_upwards [ternary_scale_eventually scales] with N hN
    exact div_nonneg (abs_nonneg _) (mul_nonneg (by linarith [hN.2.2.2.1])
      (by linarith [hN.2.2.2.2]))
  · filter_upwards [ternary_scale_eventually scales] with N hN
    let A := ternaryCut (H N) (2*Y N) N - H N*(2*Y N)*seriesThree N
    let B := ternaryCut (H N) (Y N) N - H N*Y N*seriesThree N
    have hH : 0 < H N := by linarith [hN.2.2.2.1]
    have hY : 0 < Y N := by linarith [hN.2.2.2.2]
    change |_|/(H N*Y N) ≤ 2*(|A|/(H N*(2*Y N))) + |B|/(H N*Y N)
    have hs : ternaryCut (H N) (2*Y N) N - ternaryCut (H N) (Y N) N -
        H N*Y N*seriesThree N = A-B := by dsimp [A,B]; ring
    rw [hs]
    calc
      _ ≤ (|A|+|B|)/(H N*Y N) := div_le_div_of_nonneg_right (by simpa [sub_eq_add_neg] using abs_add_le A (-B)) (by positivity)
      _ = _ := by field_simp

/-- The cumulative cutoff may be saturated when only existence is claimed. -/
theorem corollary2_ternary_large_cutoff_exists_of_grh (grh : DirichletGRH)
    (short : ShortProjectionInputs) (arithmetic : TernaryAnalyticInputs)
    {H M : ℕ → ℝ} (scales : TernaryScaleConditions H M)
    (hcut : ∀ᶠ (N : ℕ) in oddAtTop, (N:ℝ)-H N < M N) :
    ∀ᶠ (N : ℕ) in oddAtTop, ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
      p₁+p₂+p₃=N ∧ (p₁ : ℝ) ≤ H N ∧ (p₂ : ℝ) ≤ M N := by
  let A (N : ℕ) := (N:ℝ)-H N
  have ht := corollary2_ternary_of_grh grh short arithmetic (ternary_scale_saturated scales)
    (Eventually.of_forall (fun N : ℕ => show A N ≤ A N by rfl))
  have hs := ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))
  filter_upwards [hs, hcut, odd_nat_eventually, scales.window, odd_nat_cast_tendsto.eventually_ge_atTop 4]
    with N hε hM hOdd hW hN
  have hH₀ : 0 < H N := by linarith [hW.1]
  have hA₀ : 0 < A N := by dsimp [A]; linarith [hW.2]
  have hZ : 0 < H N*A N := by positivity
  have herr : |ternaryCut (H N) (A N) N - H N*A N*seriesThree N| < (1/4)*(H N*A N) :=
    (div_lt_iff₀ hZ).mp hε
  have hp := ternary_series_pos_of_odd hOdd
  have hp' := mul_le_mul_of_nonneg_left hp hZ.le
  have hLo := (abs_lt.mp herr).1
  have ht : 0 < ternaryCut (H N) (A N) N := by linarith
  obtain ⟨p₁,p₂,p₃,hp₁,hp₂,hp₃,heq,hpH,hpM⟩ := ternary_cut_positive_rep ht
  exact ⟨p₁,p₂,p₃,hp₁,hp₂,hp₃,heq,hpH,hpM.trans hM.le⟩

end

end FareyGoldbach.AsymmetricGoldbach
