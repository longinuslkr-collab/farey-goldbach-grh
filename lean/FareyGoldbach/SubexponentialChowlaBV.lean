import Mathlib

set_option warningAsError true

/-!
# Subexponential prime-modulus Bombieri--Vinogradov

The finite statements certify identities and inequalities used in Paper 28.
The final assembly accepts its analytic obligations as explicit data.
-/

open scoped BigOperators NNReal

noncomputable section

namespace FareyGoldbach.SubexponentialChowlaBV

/-! ## 1. Strict Pareto parameters and dyadic prefix bounds -/

/-- The real parameters used by the strict-interior allocation. -/
structure ParetoParams where
  theta : ℝ
  b : ℝ
  delta : ℝ
  alpha : ℝ
  beta : ℝ
  jmath : ℝ
  varrho : ℝ
  zeta : ℝ

/-- The analytic inequalities imposed on the allocated parameters. -/
structure ParetoInterior (P : ParetoParams) : Prop where
  theta_ge : 1 / 2 ≤ P.theta
  theta_lt : P.theta < 1
  b_pos : 0 < P.b
  delta_pos : 0 < P.delta
  alpha_pos : 0 < P.alpha
  alpha_lt_beta : P.alpha < P.beta
  beta_lt_half : P.beta < 1 / 2
  jmath_pos : 0 < P.jmath
  beta_add_jmath_lt : P.beta + P.jmath < P.varrho
  varrho_add_bands_lt : P.varrho + P.beta + P.jmath < 1
  beta_lt_zeta : P.beta < P.zeta
  zeta_lt_one : P.zeta < 1
  theta_lt_zeta : P.theta < P.zeta
  varrho_add_theta_lt : P.varrho + P.theta < 1
  b_lt_saving : P.b < 2 * (P.beta - P.alpha)

/-- Explicit allocation used on the continuous Pareto frontier. -/
def paretoAllocation (theta b delta : ℝ) : ParetoParams where
  theta := theta
  b := b
  delta := delta
  alpha := delta / 10
  beta := 1 - theta - 2 * delta
  jmath := delta / 2
  varrho := 1 - theta - delta
  zeta := (1 + theta) / 2

/-- Exact margins for the four limiting inequalities in the allocation. -/
theorem paretoAllocation_margins (theta b delta : ℝ) :
    let P := paretoAllocation theta b delta
    P.varrho - P.beta - P.jmath = delta / 2 ∧
    1 - P.varrho - P.beta - P.jmath = 2 * theta - 1 + (5 / 2) * delta ∧
    1 - P.varrho - P.theta = delta ∧
    2 * (P.beta - P.alpha) - P.b = 2 * (1 - theta) - (21 / 5) * delta - b := by
  dsimp [paretoAllocation]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- All four margins and all of the remaining parameter inequalities are strict. -/
theorem paretoAllocation_interior {theta b delta : ℝ}
    (ht : 1 / 2 ≤ theta) (ht' : theta < 1) (hb : 0 < b)
    (hb' : b < 2 * (1 - theta)) (hd : 0 < delta)
    (hd' : delta < min ((1 - theta) / (21 / 10)) ((2 * (1 - theta) - b) / (21 / 5))) :
    ParetoInterior (paretoAllocation theta b delta) := by
  have h₁ := lt_of_lt_of_le hd' (min_le_left _ _)
  have h₂ := lt_of_lt_of_le hd' (min_le_right _ _)
  have hMargin := sub_pos.mpr hb'
  refine ⟨ht, ht', hb, hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp [paretoAllocation] <;> linarith

/-- Every saving strictly below the frontier admits a strict interior allocation. -/
theorem exists_paretoAllocation {theta b : ℝ} (ht : 1 / 2 ≤ theta) (ht' : theta < 1)
    (hb : 0 < b) (hb' : b < 2 * (1 - theta)) :
    ∃ delta, ParetoInterior (paretoAllocation theta b delta) := by
  let m : ℝ := min ((1 - theta) / (21 / 10)) ((2 * (1 - theta) - b) / (21 / 5))
  have hm : 0 < m := lt_min (by linarith) (by linarith)
  refine ⟨m / 2, paretoAllocation_interior ht ht' hb hb' (by linarith) ?_⟩
  change m / 2 < m
  linarith

/-- A concrete sufficient threshold for the uniform dyadic cutoff rescaling. -/
theorem dyadic_cutoff_rescale {X x c theta : ℝ} (hX : 0 < X)
    (hL : 16 ≤ Real.log X) (hx : X / (Real.log X) ^ (2 : ℕ) ≤ x)
    (hc : 0 ≤ c) (ht : 0 ≤ theta) (ht' : theta ≤ 1) :
    c * (Real.log X / Real.log x) ^ theta ≤ 2 * c := by
  let L := Real.log X
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hxpos : 0 < x := lt_of_lt_of_le (div_pos hX (by positivity)) hx
  have hlog2 := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
  have hlog8 : Real.log (8 : ℝ) ≤ 3 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith
  have hr := Real.log_le_sub_one_of_pos (show 0 < L / 8 by positivity)
  rw [Real.log_div hLpos.ne' (by norm_num)] at hr
  have hsmall : Real.log L ≤ L / 4 := by dsimp [L] at *; linarith
  have hlogx := Real.log_le_log (show 0 < X / L ^ (2 : ℕ) from div_pos hX (by positivity)) hx
  rw [Real.log_div hX.ne' (pow_ne_zero _ hLpos.ne'), Real.log_pow] at hlogx
  have hlogxpos : 0 < Real.log x := by dsimp [L] at *; linarith
  have hratio : L / Real.log x ≤ 2 := (div_le_iff₀ hlogxpos).2 (by dsimp [L] at *; linarith)
  have hp : (L / Real.log x) ^ theta ≤ (2 : ℝ) ^ (1 : ℝ) :=
    (Real.rpow_le_rpow (by positivity) hratio ht).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht')
  simpa [L, mul_comm] using mul_le_mul_of_nonneg_left hp hc

/-- Nondegenerate residue representatives modulo a natural modulus. -/
def nondegenerateResidues (p : ℕ) : Finset ℕ :=
  (Finset.range p).filter fun a => a ≠ 0 ∧ (a + 1) % p ≠ 0

/-- The ordinary two-point Möbius sum on an arbitrary finite interval domain. -/
def chowlaResidueSum (I : Finset ℕ) (p a : ℕ) : ℝ :=
  ∑ n ∈ I, if n % p = a then
    (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + 1) : ℝ) else 0

/-- The largest absolute residue sum, valued at zero when there are no classes. -/
def worstNondegenerate (I : Finset ℕ) (p : ℕ) : ℝ :=
  if h : (nondegenerateResidues p).Nonempty then
    (nondegenerateResidues p).sup' h fun a => |chowlaResidueSum I p a|
  else 0

/-- On a modulus at least three, the displayed supremum is attained by an
actual nondegenerate class. -/
theorem worstNondegenerate_attained (I : Finset ℕ) {p : ℕ} (hp : 3 ≤ p) :
    ∃ a ∈ nondegenerateResidues p, worstNondegenerate I p = |chowlaResidueSum I p a| := by
  have h2 : (2 : ℕ) % p = 2 := Nat.mod_eq_of_lt (by omega)
  have h1 : 1 ∈ nondegenerateResidues p := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    constructor
    · decide
    · change 2 % p ≠ 0
      rw [h2]
      decide
  rw [worstNondegenerate, dite_eq_left ⟨1, h1⟩]
  exact Finset.exists_mem_eq_sup' ⟨1, h1⟩ (fun a => |chowlaResidueSum I p a|)

private theorem worstNondegenerate_nonneg (I : Finset ℕ) (p : ℕ) :
    0 ≤ worstNondegenerate I p := by
  unfold worstNondegenerate
  split
  · rename_i h
    obtain ⟨a, ha⟩ := h
    exact (abs_nonneg _).trans (Finset.le_sup' (fun r => |chowlaResidueSum I p r|) ha)
  · exact le_rfl

private theorem abs_chowlaResidueSum_le {I : Finset ℕ} {p a : ℕ}
    (ha : a ∈ nondegenerateResidues p) :
    |chowlaResidueSum I p a| ≤ worstNondegenerate I p := by
  rw [worstNondegenerate, dite_eq_left ⟨a, ha⟩]
  exact Finset.le_sup' (fun r => |chowlaResidueSum I p r|) ha

private theorem worstNondegenerate_le {I : Finset ℕ} {p : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ a ∈ nondegenerateResidues p, |chowlaResidueSum I p a| ≤ B) :
    worstNondegenerate I p ≤ B := by
  unfold worstNondegenerate
  split
  · exact Finset.sup'_le _ _ h
  · exact hB

/-- A split into adjacent integer intervals, allowing a new maximizing residue on each. -/
theorem worstNondegenerate_split (p : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    worstNondegenerate (Finset.Ioc a c) p ≤
      worstNondegenerate (Finset.Ioc a b) p + worstNondegenerate (Finset.Ioc b c) p := by
  apply worstNondegenerate_le
    (add_nonneg (worstNondegenerate_nonneg _ _) (worstNondegenerate_nonneg _ _))
  intro r hr
  have hsum : chowlaResidueSum (Finset.Ioc a c) p r =
      chowlaResidueSum (Finset.Ioc a b) p r + chowlaResidueSum (Finset.Ioc b c) p r := by
    unfold chowlaResidueSum
    rw [← Finset.Ioc_union_Ioc_eq_Ioc hab hbc,
      Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le (le_refl b))]
  rw [hsum]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_chowlaResidueSum_le hr) (abs_chowlaResidueSum_le hr))

/-- The integer slice from half a dyadic upper endpoint to the upper endpoint. -/
def dyadicSlice (N j : ℕ) : Finset ℕ :=
  Finset.Ioc (N / 2 ^ (j + 1)) (N / 2 ^ j)

/-- Dyadic prefix aggregation with an explicit unsliced tail for each modulus. -/
theorem worstNondegenerate_dyadic_le (N K p : ℕ) :
    worstNondegenerate (Finset.Ioc 0 N) p ≤
      worstNondegenerate (Finset.Ioc 0 (N / 2 ^ K)) p +
        ∑ j ∈ Finset.range K, worstNondegenerate (dyadicSlice N j) p := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hcut : N / 2 ^ (K + 1) ≤ N / 2 ^ K := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      exact Nat.div_le_self _ _
    have hs := worstNondegenerate_split p (Nat.zero_le (N / 2 ^ (K + 1))) hcut
    rw [Finset.sum_range_succ]
    change _ ≤ worstNondegenerate (Finset.Ioc 0 (N / 2 ^ (K + 1))) p +
      ((_ : ℝ) + worstNondegenerate (Finset.Ioc (N / 2 ^ (K + 1)) (N / 2 ^ K)) p)
    linarith

/-- Dyadic aggregation summed over any fixed set of prime moduli. -/
theorem sum_worstNondegenerate_dyadic_le (primes : Finset ℕ) (N K : ℕ) :
    (∑ p ∈ primes, worstNondegenerate (Finset.Ioc 0 N) p) ≤
      (∑ p ∈ primes, worstNondegenerate (Finset.Ioc 0 (N / 2 ^ K)) p) +
        ∑ j ∈ Finset.range K, ∑ p ∈ primes, worstNondegenerate (dyadicSlice N j) p := by
  calc
    _ ≤ ∑ p ∈ primes, (worstNondegenerate (Finset.Ioc 0 (N / 2 ^ K)) p +
          ∑ j ∈ Finset.range K, worstNondegenerate (dyadicSlice N j) p) :=
      Finset.sum_le_sum fun p _ => worstNondegenerate_dyadic_le N K p
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm (s := primes)]


/-! ## 2. Finite-field shear and determinant congruences -/

section FiniteField

variable {p : ℕ} [Fact p.Prime]

/-- Add a multiple of the first row to the second row of a two-by-two completion. -/
def shearSecondRow (u v r s t : ZMod p) : ZMod p × ZMod p :=
  (r + t * u, s + t * v)

/-- Shearing a completion preserves its determinant, in particular determinant one. -/
theorem shear_preserves_det (u v r s t : ZMod p) :
    u * (shearSecondRow u v r s t).2 - v * (shearSecondRow u v r s t).1 =
      u * s - v * r := by
  simp only [shearSecondRow]
  ring

/-- With a nonzero first coordinate, each determinant-preserving completion is reached by
a unique shear. The determinant can be one or any fixed field element. -/
theorem existsUnique_shear_of_det_eq {u v r s r' s' : ZMod p} (hu : u ≠ 0)
    (hdet : u * s' - v * r' = u * s - v * r) :
    ∃! t, shearSecondRow u v r s t = (r', s') := by
  have hr : (r' - r) / u * u = r' - r := div_mul_cancel₀ _ hu
  have hs : u * (s + (r' - r) / u * v) = u * s' := by
    calc
      u * (s + (r' - r) / u * v) = u * s + ((r' - r) / u * u) * v := by ring
      _ = u * s' := by rw [hr]; linear_combination -hdet
  have hpair : shearSecondRow u v r s ((r' - r) / u) = (r', s') := by
    apply Prod.ext
    · change r + (r' - r) / u * u = r'
      rw [hr]
      ring
    · exact mul_left_cancel₀ hu hs
  refine ⟨(r' - r) / u, hpair, ?_⟩
  intro t ht
  apply mul_right_cancel₀ hu
  have heq := congrArg Prod.fst (ht.trans hpair.symm)
  change r + t * u = r + (r' - r) / u * u at heq
  exact add_left_cancel heq

private def shearProbeEquiv {x x' s : ZMod p} (hx : x ≠ 0) (hx' : x' ≠ 0) :
    ZMod p ≃ ZMod p := by
  let b := x * x'
  have hb : b ≠ 0 := mul_ne_zero hx hx'
  refine
    { toFun := fun t => x * s + t * b
      invFun := fun z => (z - x * s) / b
      left_inv := ?_
      right_inv := ?_ }
  · intro t
    change (x * s + t * b - x * s) / b = t
    have heq : (x * s + t * b - x * s) = t * b := by ring
    rw [heq, mul_div_cancel_right₀ _ hb]
  · intro z
    change x * s + (z - x * s) / b * b = z
    rw [div_mul_cancel₀ _ hb]
    ring

private theorem shearProbeEquiv_apply {x x' s : ZMod p} (hx : x ≠ 0) (hx' : x' ≠ 0)
    (t : ZMod p) : shearProbeEquiv (s := s) hx hx' t = x * (s + t * x') := by
  change x * s + t * (x * x') = x * (s + t * x')
  ring

private def markHit (target z : ZMod p) : ℝ := if z = target then 1 else 0

private noncomputable def markPrincipal (z : ZMod p) : ℝ :=
  if z ≠ 0 then ((p : ℝ) - 1)⁻¹ else 0

/-- The marked congruence after requiring both upper coordinates to be units. -/
noncomputable def cStar (p : ℕ) [Fact p.Prime]
    (kappa d B x _y x' y' : ZMod p) : ℝ :=
  if x ≠ 0 ∧ x' ≠ 0 then markHit (kappa * d * B) (x * y') - markPrincipal (x * y') else 0

private theorem sum_markHit (target : ZMod p) : ∑ z : ZMod p, markHit target z = 1 := by
  classical
  simp [markHit]

private theorem sum_markPrincipal (hp : 3 ≤ p) :
    ∑ z : ZMod p, markPrincipal z = 1 := by
  classical
  have hp1 : 1 ≤ p := by omega
  have hp1r : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hcard : ((Finset.univ.erase (0 : ZMod p)).card : ℝ) = (p : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
      Nat.cast_sub hp1, Nat.cast_one]
  simp only [markPrincipal, ← Finset.sum_filter, Finset.filter_ne', Finset.sum_const,
    nsmul_eq_mul, hcard]
  exact mul_inv_cancel₀ (sub_ne_zero.mpr hp1r.ne')

/-- The signed mark sums to zero on each shear fibre. The fixed row can be resonant.
No special value of the determinant or the modular target is required. -/
theorem sum_shear_cStar_eq_zero (hp : 3 ≤ p) (kappa d B x y x' y' : ZMod p) :
    ∑ t : ZMod p, cStar p kappa d B x (y + t * x) x' (y' + t * x') = 0 := by
  classical
  by_cases h : x ≠ 0 ∧ x' ≠ 0
  · let e := shearProbeEquiv (s := y') h.1 h.2
    simp only [cStar, ite_eq_left h]
    simp_rw [← shearProbeEquiv_apply h.1 h.2]
    rw [Equiv.sum_comp e (fun z => markHit (kappa * d * B) z - markPrincipal z)]
    rw [Finset.sum_sub_distrib, sum_markHit, sum_markPrincipal hp, sub_self]
  · simp [cStar, h]

/-- The total absolute mark on a shear fibre is at most two. -/
theorem sum_shear_abs_cStar_le (hp : 3 ≤ p) (kappa d B x y x' y' : ZMod p) :
    ∑ t : ZMod p, |cStar p kappa d B x (y + t * x) x' (y' + t * x')| ≤ 2 := by
  classical
  by_cases h : x ≠ 0 ∧ x' ≠ 0
  · let e := shearProbeEquiv (s := y') h.1 h.2
    simp only [cStar, ite_eq_left h]
    simp_rw [← shearProbeEquiv_apply h.1 h.2]
    rw [Equiv.sum_comp e (fun z => |markHit (kappa * d * B) z - markPrincipal z|)]
    calc
      _ ≤ ∑ z : ZMod p, (markHit (kappa * d * B) z + markPrincipal z) := by
        apply Finset.sum_le_sum
        intro z _
        have hp1r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
        have hh : 0 ≤ markHit (kappa * d * B) z := by
          unfold markHit
          split <;> norm_num
        have hpr : 0 ≤ markPrincipal z := by
          unfold markPrincipal
          split
          · exact inv_nonneg.mpr (sub_nonneg.mpr hp1r)
          · rfl
        exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hh, abs_of_nonneg hpr])
      _ = 2 := by rw [Finset.sum_add_distrib, sum_markHit, sum_markPrincipal hp]; norm_num
  · simp [cStar, h]

/-- The average absolute value on the shear fibre is at most two divided by the prime. -/
theorem mean_shear_abs_cStar_le (hp : 3 ≤ p) (kappa d B x y x' y' : ZMod p) :
    (∑ t : ZMod p, |cStar p kappa d B x (y + t * x) x' (y' + t * x')|) / (p : ℝ)
      ≤ 2 / (p : ℝ) := by
  exact div_le_div_of_nonneg_right (sum_shear_abs_cStar_le hp kappa d B x y x' y') (by positivity)

/-- Solving the signed determinant for the eliminated label gives the fixed-column equation. -/
theorem fixed_column_linear_congruence
    {σ κ d A B x y x' y' : ZMod p} (hσ : σ ^ 2 = 1)
    (hdet : x * y' - x' * y = d * (σ * (A - B)))
    (hmark : x * y' = κ * d * B) :
    (1 + σ * κ) * x * y' - σ * κ * y * x' = κ * d * A := by
  linear_combination hmark + σ * κ * hdet + κ * d * (A - B) * hσ

/-- The fixed-column equation in the forward orientation and its two unit coefficients. -/
theorem forward_fixed_column {a d A B x y x' y' : ZMod p}
    (ha : a ≠ 0) (ha1 : a + 1 ≠ 0)
    (hdet : x * y' - x' * y = d * (A - B))
    (hmark : x * y' = a * d * B) :
    (1 + a) * x * y' - a * y * x' = a * d * A ∧
      IsUnit (1 + a) ∧ IsUnit (-a) := by
  refine ⟨?_, isUnit_iff_ne_zero.mpr (by simpa [add_comm] using ha1),
    isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr ha)⟩
  simpa using fixed_column_linear_congruence (σ := (1 : ZMod p)) (κ := a)
    (by simp) (by simpa using hdet) hmark

/-- The fixed-column equation in the reversed orientation and its two unit coefficients. -/
theorem backward_fixed_column {a d A B x y x' y' : ZMod p}
    (ha : a ≠ 0) (ha1 : a + 1 ≠ 0)
    (hdet : x * y' - x' * y = d * (-(A - B)))
    (hmark : x * y' = (a + 1) * d * B) :
    (1 + (-1 : ZMod p) * (a + 1)) * x * y' -
        (-1 : ZMod p) * (a + 1) * y * x' = (a + 1) * d * A ∧
      IsUnit (1 + (-1 : ZMod p) * (a + 1)) ∧ IsUnit (-(-1 : ZMod p) * (a + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact fixed_column_linear_congruence (σ := (-1 : ZMod p)) (κ := a + 1)
      (by simp) (by simpa using hdet) hmark
  · have : 1 + (-1 : ZMod p) * (a + 1) = -a := by ring
    rw [this]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr ha)
  · simpa using (isUnit_iff_ne_zero.mpr ha1)

/-! ## 3. Nondegenerate residue classes and the same-prime term -/

/-- A residue is nondegenerate exactly when both entries of the consecutive pair are units. -/
theorem nondegenerate_residue_iff (a : ZMod p) :
    a * (a + 1) ≠ 0 ↔ a ≠ 0 ∧ a + 1 ≠ 0 := by
  simp [mul_eq_zero]

/-- The representative-independent nondegeneracy criterion, expressed using divisibility. -/
theorem nondegenerate_nat_residue_iff (a : ℕ) :
    ¬p ∣ a * (a + 1) ↔ (a : ZMod p) ≠ 0 ∧ (a : ZMod p) + 1 ≠ 0 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
    (nondegenerate_residue_iff (a : ZMod p))

/-- Two simultaneous hits at the same exterior prime have equal labels in the field. -/
theorem same_outer_prime_cofactor {A B q₀ κ σ : ZMod p}
    (hunit : κ + σ ≠ 0) (hA : A * q₀ = κ + σ) (hB : B * q₀ = κ + σ) : A = B := by
  have hq : q₀ ≠ 0 := by
    intro hz
    exact hunit (by simpa [hz] using hA.symm)
  exact mul_right_cancel₀ hq (hA.trans hB.symm)

/-- Above three times the label bound, equality in the field forces equality of the labels. -/
theorem same_outer_prime_no_distinct_labels {A B Y : ℕ} {q₀ κ σ : ZMod p}
    (hAY : A ≤ Y) (hBY : B ≤ Y) (hpY : 3 * Y < p) (hunit : κ + σ ≠ 0)
    (hA : (A : ZMod p) * q₀ = κ + σ) (hB : (B : ZMod p) * q₀ = κ + σ) :
    A = B := by
  have h := congrArg ZMod.val (same_outer_prime_cofactor hunit hA hB)
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (show A < p by omega),
    Nat.mod_eq_of_lt (show B < p by omega)] using h

/-- If the two integral labels are coprime as well, both must equal one. -/
theorem same_outer_prime_coprime_labels_eq_one {A B Y : ℕ} {q₀ κ σ : ZMod p}
    (hc : A.Coprime B) (hAY : A ≤ Y) (hBY : B ≤ Y) (hpY : 3 * Y < p)
    (hunit : κ + σ ≠ 0) (hA : (A : ZMod p) * q₀ = κ + σ)
    (hB : (B : ZMod p) * q₀ = κ + σ) : A = 1 ∧ B = 1 := by
  have heq := same_outer_prime_no_distinct_labels hAY hBY hpY hunit hA hB
  subst B
  simpa using hc

end FiniteField


/-! ## 4. Exact random bipartition -/

private def pinnedColorEquiv {ι : Type*} [DecidableEq ι] {p q : ι} (hpq : p ≠ q) :
    (ι → Bool) ≃ Bool × Bool × {ε : ι → Bool // ε p = false ∧ ε q = true} where
  toFun ε := (ε p, ε q,
    ⟨Function.update (Function.update ε p false) q true, by simp [hpq]⟩)
  invFun a := Function.update (Function.update a.2.2.val p a.1) q a.2.1
  left_inv ε := by
    funext i
    by_cases hip : i = p
    · subst i
      simp [hpq]
    · by_cases hiq : i = q
      · subst i
        simp
      · simp [Function.update_of_ne, hip, hiq]
  right_inv a := by
    rcases a with ⟨x, y, ⟨ε, hεp, hεq⟩⟩
    refine Prod.ext (by simp [hpq]) (Prod.ext (by simp) ?_)
    apply Subtype.ext
    funext i
    by_cases hip : i = p
    · subst i
      simp [hpq, hεp]
    · by_cases hiq : i = q
      · subst i
        simp [hεq]
      · simp [Function.update_of_ne, hip, hiq]

private theorem four_mul_card_pinnedColor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : ι} (hpq : p ≠ q) :
    4 * (Finset.univ.filter (fun ε : ι → Bool => ε p = false ∧ ε q = true)).card =
      2 ^ Fintype.card ι := by
  have h := Fintype.card_congr (pinnedColorEquiv hpq)
  rw [Fintype.card_fun] at h
  simp only [Fintype.card_bool, Fintype.card_prod, Fintype.card_subtype] at h
  simpa [← mul_assoc] using h.symm

/-- The uniform mean of the oriented opposite-color part of a finite array is one
quarter of the off-diagonal sum. A finite set is accommodated by taking its subtype
as the finite index type. -/
theorem random_bipartition_offdiag_identity {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid E] [Module ℝ E] (M : ι → ι → E) :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ •
        (∑ ε : ι → Bool, ∑ p, ∑ q,
          if ε p = false ∧ ε q = true then M p q else 0) =
      (1 / 4 : ℝ) • (∑ p, ∑ q, if p ≠ q then M p q else 0) := by
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hpq : p = q
  · subst q
    simp
  · rw [← Finset.smul_sum, ← Finset.sum_filter, Finset.sum_const, ite_eq_left hpq,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    have h := four_mul_card_pinnedColor hpq
    exact_mod_cast (show
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
          (Finset.univ.filter (fun ε : ι → Bool => ε p = false ∧ ε q = true)).card =
        1 / 4 from by
          have hc : (4 : ℝ) *
              (Finset.univ.filter (fun ε : ι → Bool => ε p = false ∧ ε q = true)).card =
              (2 : ℝ) ^ Fintype.card ι := by exact_mod_cast h
          field_simp
          linarith)


/-! ## 5. Finite matrix norm and Gram estimates -/

section MatrixBounds

open scoped BigOperators Matrix

private theorem matrix_mulVec_norm_sq_le_column_sum {ι κ 𝕜 : Type*}
    [Fintype ι] [Fintype κ] [RCLike 𝕜] (A : Matrix ι κ 𝕜) (v : κ → 𝕜)
    (R : ℝ) (hR : ∀ i, (∑ j, ‖A i j‖) ≤ R) :
    (∑ i, ‖(A *ᵥ v) i‖ ^ 2) ≤ R * ∑ j, (∑ i, ‖A i j‖) * ‖v j‖ ^ 2 := by
  have hrow (i : ι) :
      ‖(A *ᵥ v) i‖ ≤ ∑ j, ‖A i j‖ * ‖v j‖ := by
    simpa only [Matrix.mulVec, dotProduct, norm_mul] using
      norm_sum_le (Finset.univ : Finset κ) (fun j => A i j * v j)
  calc
    (∑ i, ‖(A *ᵥ v) i‖ ^ 2) ≤ ∑ i, R * ∑ j, ‖A i j‖ * ‖v j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      calc
        ‖(A *ᵥ v) i‖ ^ 2 ≤ (∑ j, ‖A i j‖ * ‖v j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hrow i) _
        _ ≤ (∑ j, ‖A i j‖) * ∑ j, ‖A i j‖ * ‖v j‖ ^ 2 := by
          apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
          · intro j _
            exact norm_nonneg _
          · intro j _
            exact mul_nonneg (norm_nonneg _) (sq_nonneg _)
          · intro j _
            apply le_of_eq
            ring
        _ ≤ R * ∑ j, ‖A i j‖ * ‖v j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hR i)
            (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
    _ = R * ∑ j, (∑ i, ‖A i j‖) * ‖v j‖ ^ 2 := by
      simp only [← Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]

/-- The Gram quadratic form of a finite real or complex rectangular matrix is bounded
by its row absolute-sum bound times the diagonal of its column absolute sums. -/
theorem matrix_gram_quadratic_le {ι κ 𝕜 : Type*}
    [Fintype ι] [Fintype κ] [RCLike 𝕜] (A : Matrix ι κ 𝕜) (v : κ → 𝕜)
    (R : ℝ) (hR : ∀ i, (∑ j, ‖A i j‖) ≤ R) :
    RCLike.re (star v ⬝ᵥ (Aᴴ * A) *ᵥ v) ≤
      R * ∑ j, (∑ i, ‖A i j‖) * ‖v j‖ ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
    star_star]
  simpa only [dotProduct, map_sum, Pi.star_apply, RCLike.star_def, RCLike.conj_mul, RCLike.re_ofReal_pow]
    using matrix_mulVec_norm_sq_le_column_sum A v R hR

/-- The finite Schur bound over the reals or complexes, written in squared-coordinate
norms so that the row and column spaces may have different finite index types. -/
theorem matrix_schur_bound {ι κ 𝕜 : Type*}
    [Fintype ι] [Fintype κ] [RCLike 𝕜] (A : Matrix ι κ 𝕜)
    (u : ι → 𝕜) (v : κ → 𝕜) (R C : ℝ) (hR₀ : 0 ≤ R) (hC₀ : 0 ≤ C)
    (hR : ∀ i, (∑ j, ‖A i j‖) ≤ R) (hC : ∀ j, (∑ i, ‖A i j‖) ≤ C) :
    ‖star u ⬝ᵥ A *ᵥ v‖ ≤
      Real.sqrt (R * C) * Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ j, ‖v j‖ ^ 2) := by
  have henergy : (∑ i, ‖(A *ᵥ v) i‖ ^ 2) ≤ (R * C) * ∑ j, ‖v j‖ ^ 2 := by
    calc
      _ ≤ R * ∑ j, (∑ i, ‖A i j‖) * ‖v j‖ ^ 2 :=
        matrix_mulVec_norm_sq_le_column_sum A v R hR
      _ ≤ R * ∑ j, C * ‖v j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hC j) (sq_nonneg _)) hR₀
      _ = _ := by rw [← Finset.mul_sum, ← mul_assoc]
  calc
    ‖star u ⬝ᵥ A *ᵥ v‖ ≤ ∑ i, ‖u i‖ * ‖(A *ᵥ v) i‖ := by
      simpa only [dotProduct, norm_mul, Pi.star_apply, norm_star] using
        norm_sum_le (Finset.univ : Finset ι) (fun i => star (u i) * (A *ᵥ v) i)
    _ ≤ Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖(A *ᵥ v) i‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt ((R * C) * ∑ j, ‖v j‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt henergy) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul (mul_nonneg hR₀ hC₀)]; ring

end MatrixBounds


/-! ## 6. Band and label bookkeeping -/

/-- Closed lower endpoints and open upper endpoints make a band hit precisely
when the larger lower endpoint is below the smaller upper endpoint. -/
theorem halfOpen_shell_intersects_iff (F lo hi : ℝ) :
    ((Set.Ico F (2 * F)) ∩ Set.Ico lo hi).Nonempty ↔ max F lo < min (2 * F) hi := by
  constructor
  · rintro ⟨x, hx, hy⟩
    exact (max_le (Set.mem_Ico.mp hx).1 (Set.mem_Ico.mp hy).1).trans_lt
      (lt_min (Set.mem_Ico.mp hx).2 (Set.mem_Ico.mp hy).2)
  · intro h
    exact ⟨max F lo, ⟨le_max_left _ _, h.trans_le (min_le_left _ _)⟩,
      ⟨le_max_right _ _, h.trans_le (min_le_right _ _)⟩⟩

/-- In a separated bank of half-open intervals, a dyadic shell meets at most
two bands. The filter uses the nonempty-intersection test for half-open intervals. -/
theorem dyadic_shell_meets_at_most_two_bands (s : Finset ℕ) (lo hi : ℕ → ℝ) (F : ℝ)
    (hdis : ∀ ⦃i j⦄, i < j → hi i ≤ lo j)
    (hsep : ∀ ⦃i j⦄, i < j → 2 * lo i ≤ lo j) :
    (s.filter fun i => max F (lo i) < min (2 * F) (hi i)).card ≤ 2 := by
  let hit := fun i => max F (lo i) < min (2 * F) (hi i)
  have noThree {i j k : ℕ} (hi' : hit i) (hk : hit k) (hij : i < j) (hjk : j < k) :
      False := by
    have h₁ : F < lo j :=
      (le_max_left F (lo i)).trans_lt
        (hi'.trans_le ((min_le_right _ _).trans (hdis hij)))
    have h₂ : lo k < 2 * F :=
      (le_max_right F (lo k)).trans_lt (hk.trans_le (min_le_left _ _))
    linarith [hsep hjk]
  change (s.filter hit).card ≤ 2
  by_contra! h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  have hc' := (Finset.mem_filter.mp hc).2
  have hord : (a < b ∧ b < c) ∨ (a < c ∧ c < b) ∨ (b < a ∧ a < c) ∨
      (b < c ∧ c < a) ∨ (c < a ∧ a < b) ∨ (c < b ∧ b < a) := by omega
  rcases hord with h | h | h | h | h | h
  · exact noThree ha' hc' h.1 h.2
  · exact noThree ha' hb' h.1 h.2
  · exact noThree hb' hc' h.1 h.2
  · exact noThree hb' ha' h.1 h.2
  · exact noThree hc' hb' h.1 h.2
  · exact noThree hc' ha' h.1 h.2

/-- Group a finite weighted sum by the distinct values of its label. Each fiber
keeps the full multiplicity of original terms. -/
theorem sum_grouped_by_label {A B E : Type*} [DecidableEq B] [AddCommMonoid E]
    (s : Finset A) (label : A → B) (w : A → E) :
    (∑ y ∈ s.image label, ∑ x ∈ s.filter (fun x => label x = y), w x) =
      ∑ x ∈ s, w x := by
  classical
  exact Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem label hx) w

/-- A repeated zero-one test contributes once per distinct label to the product. -/
theorem product_label_tests_eq_product_image {A B : Type*} [DecidableEq B]
    (s : Finset A) (label : A → B) (test : B → Prop) [DecidablePred test] :
    (∏ a ∈ s, if test (label a) then (1 : ℕ) else 0) =
      ∏ b ∈ s.image label, if test b then (1 : ℕ) else 0 := by
  rw [Finset.prod_ite_zero, Finset.prod_ite_zero]
  have h : (∀ a ∈ s, test (label a)) ↔ ∀ b ∈ s.image label, test b := by
    constructor
    · intro h b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact h a ha
    · intro h a ha
      exact h (label a) (Finset.mem_image_of_mem label ha)
  simp only [h, Finset.prod_const_one]

/-- The fourth moment expands over ordered quadruples before repeated labels
are grouped. -/
theorem fourth_power_ordered_expansion {A R : Type*} [CommSemiring R]
    (s : Finset A) (w : A → R) :
    (∑ a ∈ s, w a) ^ 4 =
      ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, w a * w b * w c * w d := by
  simp only [pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ac_rfl

/-- Integer factorization count given by the \(k\)-fold Dirichlet convolution
of the unit counting function. -/
def generalizedDivisorCount (k m : ℕ) : ℕ :=
  (ArithmeticFunction.zeta ^ k) m

private theorem sigmaZero_eq_zeta_sq :
    (ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 2 = ArithmeticFunction.sigma 0 := by
  ext n
  rw [pow_two, ArithmeticFunction.zeta_mul_apply, ArithmeticFunction.sigma_zero_apply]
  calc
    (∑ a ∈ n.divisors, ArithmeticFunction.zeta a) = ∑ _a ∈ n.divisors, (1 : ℕ) :=
      Finset.sum_congr rfl fun a ha =>
        ArithmeticFunction.zeta_apply_ne (Nat.pos_of_mem_divisors ha).ne'
    _ = _ := by simp

/-- Summing the ordinary divisor count of the second factor over the ordered
factorizations \(p q r d=m\) gives the five-fold divisor count. Positivity of the
factors is enforced by the divisor-antidiagonal convention. -/
theorem tau_five_grouping_eq (m : ℕ) :
    (∑ P ∈ m.divisorsAntidiagonal, ∑ Q ∈ P.2.divisorsAntidiagonal,
        ∑ _R ∈ Q.2.divisorsAntidiagonal, Q.1.divisors.card) =
      generalizedDivisorCount 5 m := by
  have hp : (ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 5 =
      ArithmeticFunction.zeta *
        (ArithmeticFunction.sigma 0 * (ArithmeticFunction.zeta * ArithmeticFunction.zeta)) := by
    rw [← sigmaZero_eq_zeta_sq]
    ring
  rw [generalizedDivisorCount, hp, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [ArithmeticFunction.zeta_apply_ne (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hP),
    one_mul, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun Q _hQ => ?_
  rw [ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun R hR => ?_
  simp [ArithmeticFunction.zeta_apply_ne (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hR),
    ArithmeticFunction.zeta_apply_ne (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hR)]

/-- Restricting the first factor to primes only decreases the grouped divisor
coefficient. -/
theorem prime_tau_five_grouping_le (m : ℕ) :
    (∑ P ∈ m.divisorsAntidiagonal.filter (fun P => P.1.Prime),
        ∑ Q ∈ P.2.divisorsAntidiagonal, ∑ _R ∈ Q.2.divisorsAntidiagonal,
          Q.1.divisors.card) ≤ generalizedDivisorCount 5 m := by
  rw [← tau_five_grouping_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by omega)


/-! ## 7. Conditional analytic assembly -/

/-- The finite set of odd prime moduli up to the stated subexponential cutoff. -/
def subexpPrimeModuli (X c theta : ℝ) : Finset ℕ :=
  (Finset.range (⌊Real.exp (c * (Real.log X) ^ theta)⌋₊ + 1)).filter
    fun p => p.Prime ∧ 3 ≤ p

/-- Membership in the finite prime-modulus set is the real cutoff condition. -/
theorem mem_subexpPrimeModuli {p : ℕ} {X c theta : ℝ} :
    p ∈ subexpPrimeModuli X c theta ↔
      p.Prime ∧ 3 ≤ p ∧ (p : ℝ) ≤ Real.exp (c * (Real.log X) ^ theta) := by
  simp only [subexpPrimeModuli, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  rw [Nat.le_floor_iff (Real.exp_nonneg _)]
  tauto

/-- The left-hand side of Theorem 1, with a separate maximum for every prime. -/
def primeModulusChowlaBV (X c theta : ℝ) : ℝ :=
  ∑ p ∈ subexpPrimeModuli X c theta, worstNondegenerate (Finset.Ioc 0 ⌊X⌋₊) p

/-- The local summable budget at saving exponent b. -/
def dyadicLogBudget (X b : ℝ) (j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ j * (X * (Real.log X) ^ (-b))

/-- Analytic obligations measured on one dyadic slice. Each named estimate bounds
its own contribution after the determinant and Type I reductions. The reduction
field relates these five quantities to the actual correlation. The tail is kept
as a separate bound. Constructing this structure is the external analytic problem. -/
structure SubexpChowlaBVAnalyticInputs (P : ParetoParams) (c : ℝ) where
  threshold : ℝ
  threshold_ge : Real.exp 1 ≤ threshold
  depth : ℝ → ℕ
  majorArc : ℝ → ℕ → ℝ
  matrixContraction : ℝ → ℕ → ℝ
  fullCosetTransfer : ℝ → ℕ → ℝ
  typeI : ℝ → ℕ → ℝ
  doubleExceptional : ℝ → ℕ → ℝ
  majorConstant : ℝ≥0
  matrixConstant : ℝ≥0
  transferConstant : ℝ≥0
  typeIConstant : ℝ≥0
  doubleConstant : ℝ≥0
  tailConstant : ℝ≥0
  major_bound : ∀ X, threshold ≤ X → ∀ j, j < depth X →
    majorArc X j ≤ (majorConstant : ℝ) * dyadicLogBudget X P.b j
  matrix_bound : ∀ X, threshold ≤ X → ∀ j, j < depth X →
    matrixContraction X j ≤ (matrixConstant : ℝ) * dyadicLogBudget X P.b j
  transfer_bound : ∀ X, threshold ≤ X → ∀ j, j < depth X →
    fullCosetTransfer X j ≤ (transferConstant : ℝ) * dyadicLogBudget X P.b j
  typeI_bound : ∀ X, threshold ≤ X → ∀ j, j < depth X →
    typeI X j ≤ (typeIConstant : ℝ) * dyadicLogBudget X P.b j
  double_bound : ∀ X, threshold ≤ X → ∀ j, j < depth X →
    doubleExceptional X j ≤ (doubleConstant : ℝ) * dyadicLogBudget X P.b j
  accounting : ∀ X, threshold ≤ X → ∀ j, j < depth X →
    (∑ p ∈ subexpPrimeModuli X c P.theta, worstNondegenerate (dyadicSlice ⌊X⌋₊ j) p) ≤
      majorArc X j + matrixContraction X j + fullCosetTransfer X j +
        typeI X j + doubleExceptional X j
  tail_bound : ∀ X, threshold ≤ X →
    (∑ p ∈ subexpPrimeModuli X c P.theta,
      worstNondegenerate (Finset.Ioc 0 (⌊X⌋₊ / 2 ^ depth X)) p) ≤
      (tailConstant : ℝ) * (X * (Real.log X) ^ (-P.b))

private theorem dyadic_geom_sum_le_two (K : ℕ) :
    (∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j) ≤ 2 := by
  have h := geom_sum_mul (1 / 2 : ℝ) K
  have h₀ : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
  linarith

/-- Finite summation of the five explicit local estimates and the separate tail. -/
theorem prime_chowla_bv_at_allocated_saving {P : ParetoParams} {c : ℝ}
    (A : SubexpChowlaBVAnalyticInputs P c) :
    ∃ C > 0, ∃ X₀ ≥ Real.exp 1, ∀ X ≥ X₀,
      primeModulusChowlaBV X c P.theta ≤ C * X * (Real.log X) ^ (-P.b) := by
  let S : ℝ := (A.majorConstant : ℝ) + A.matrixConstant + A.transferConstant +
    A.typeIConstant + A.doubleConstant
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let C : ℝ := 1 + (A.tailConstant : ℝ) + 2 * S
  refine ⟨C, by dsimp [C]; positivity, A.threshold, A.threshold_ge, ?_⟩
  intro X hX
  let Q := subexpPrimeModuli X c P.theta
  let K := A.depth X
  let rate := X * (Real.log X) ^ (-P.b)
  have Xpos : 0 < X := (Real.exp_pos _).trans_le (A.threshold_ge.trans hX)
  have logX : 1 ≤ Real.log X := by
    simpa using Real.log_le_log (Real.exp_pos 1) (A.threshold_ge.trans hX)
  have hRate : 0 ≤ rate :=
    mul_nonneg Xpos.le (Real.rpow_nonneg (by linarith) _)
  have hSlice (j : ℕ) (hj : j ∈ Finset.range K) :
      (∑ p ∈ Q, worstNondegenerate (dyadicSlice ⌊X⌋₊ j) p) ≤
        (1 / 2 : ℝ) ^ j * (S * rate) := by
    have hj' : j < A.depth X := Finset.mem_range.mp hj
    have h₁ := A.major_bound X hX j hj'
    have h₂ := A.matrix_bound X hX j hj'
    have h₃ := A.transfer_bound X hX j hj'
    have h₄ := A.typeI_bound X hX j hj'
    have h₅ := A.double_bound X hX j hj'
    exact (A.accounting X hX j hj').trans
      ((add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅).trans_eq (by
        dsimp [S, rate, dyadicLogBudget]
        ring))
  have hsum :
      (∑ j ∈ Finset.range K, ∑ p ∈ Q, worstNondegenerate (dyadicSlice ⌊X⌋₊ j) p) ≤
        2 * (S * rate) := by
    calc
      _ ≤ ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j * (S * rate) := Finset.sum_le_sum hSlice
      _ = (∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j) * (S * rate) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (dyadic_geom_sum_le_two K) (mul_nonneg hS hRate)
  have hsplit := sum_worstNondegenerate_dyadic_le Q ⌊X⌋₊ K
  have htail := A.tail_bound X hX
  change (∑ p ∈ Q, worstNondegenerate (Finset.Ioc 0 ⌊X⌋₊) p) ≤ C * X * _
  change (∑ p ∈ Q, worstNondegenerate (Finset.Ioc 0 (⌊X⌋₊ / 2 ^ K)) p) ≤
    (A.tailConstant : ℝ) * rate at htail
  rw [mul_assoc]
  change _ ≤ C * rate
  calc
    _ ≤ (A.tailConstant : ℝ) * rate + 2 * (S * rate) := hsplit.trans (add_le_add htail hsum)
    _ = ((A.tailConstant : ℝ) + 2 * S) * rate := by ring
    _ ≤ C * rate := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hRate

/-- The conditional Pareto bound for arbitrary fixed positive cutoff constant and
epsilon. The input family must supply the listed analytic estimates at an
interior allocation. No analytic estimate is asserted by the assembly. -/
theorem subexponential_prime_chowla_bv_of_inputs {c theta ε : ℝ}
    (hc : 0 < c) (ht : 1 / 2 ≤ theta) (ht' : theta < 1) (hε : 0 < ε)
    (inputs : ∀ P : ParetoParams, 0 < c → ParetoInterior P → P.theta = theta →
      P.b = 2 * (1 - theta) - min (ε / 2) (1 - theta) → SubexpChowlaBVAnalyticInputs P c) :
    ∃ C > 0, ∃ X₀ ≥ Real.exp 1, ∀ X ≥ X₀,
      primeModulusChowlaBV X c theta ≤
        C * X * (Real.log X) ^ (-2 * (1 - theta) + ε) := by
  let b := 2 * (1 - theta) - min (ε / 2) (1 - theta)
  have hmin : 0 < min (ε / 2) (1 - theta) := lt_min (by linarith) (by linarith)
  have hb : 0 < b := by dsimp [b]; linarith [min_le_right (ε / 2) (1 - theta)]
  have hb' : b < 2 * (1 - theta) := by dsimp [b]; linarith
  obtain ⟨d, hP⟩ := exists_paretoAllocation ht ht' hb hb'
  let A := inputs (paretoAllocation theta b d) hc hP rfl rfl
  obtain ⟨C, hC, X₀, h₀, h⟩ := prime_chowla_bv_at_allocated_saving A
  refine ⟨C, hC, X₀, h₀, ?_⟩
  intro X hX
  have hxpos := (Real.exp_pos 1).trans_le (h₀.trans hX)
  have hlog : 1 ≤ Real.log X := by
    simpa using Real.log_le_log (Real.exp_pos 1) (h₀.trans hX)
  have he : -b ≤ -2 * (1 - theta) + ε := by
    dsimp [b]
    linarith [min_le_left (ε / 2) (1 - theta)]
  exact (h X hX).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlog he)
      (mul_nonneg hC.le hxpos.le))

/-- The conditional square-root-log corollary at theta equal to one half. -/
theorem sqrt_log_prime_chowla_bv_of_inputs {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (inputs : ∀ P : ParetoParams, 0 < c → ParetoInterior P → P.theta = (1 / 2 : ℝ) →
      P.b = 2 * (1 - (1 / 2 : ℝ)) - min (ε / 2) (1 - (1 / 2 : ℝ)) →
      SubexpChowlaBVAnalyticInputs P c) :
    ∃ C > 0, ∃ X₀ ≥ Real.exp 1, ∀ X ≥ X₀,
      primeModulusChowlaBV X c (1 / 2) ≤ C * X * (Real.log X) ^ (-1 + ε) := by
  have h := subexponential_prime_chowla_bv_of_inputs hc le_rfl
    (by norm_num : (1 / 2 : ℝ) < 1) hε inputs
  norm_num at h
  exact h

end FareyGoldbach.SubexponentialChowlaBV
