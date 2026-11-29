module

public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

/-!
# Parity-resolved Dirichlet ratios

This module certifies the finite identities, local analytic division, and
exponent comparisons in the ratios argument. The Goldbach corollary uses the
analytic scalar transfer estimate and a bound for its scalar error as hypotheses.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped BigOperators ENNReal NNReal Topology

namespace FareyGoldbach.DirichletRatios

noncomputable def primitiveParity (q : ℕ) (j : Fin 2) :
    Finset (DirichletCharacter ℂ q) := by
  classical
  exact Finset.univ.filter fun χ =>
    χ.IsPrimitive ∧ χ (-1 : ZMod q) = (-1 : ℂ) ^ j.val

def evenPrimitiveCount (q : ℕ) : ℕ := (q - 3) / 2

def oddPrimitiveCount (q : ℕ) : ℕ := (q - 1) / 2

theorem parity_count_sum (q : ℕ) (hq : 3 ≤ q) (hodd : q % 2 = 1) :
    evenPrimitiveCount q + oddPrimitiveCount q = q - 2 := by
  unfold evenPrimitiveCount oddPrimitiveCount
  omega

def ParityCountSpec : Prop :=
  ∀ q : ℕ, q.Prime → Odd q →
    (primitiveParity q 0).card = evenPrimitiveCount q ∧
    (primitiveParity q 1).card = oddPrimitiveCount q ∧
    evenPrimitiveCount q + oddPrimitiveCount q = q - 2

def ParityOrthogonalitySpec : Prop :=
  ∀ (q : ℕ), q.Prime → Odd q →
    ∀ (j : Fin 2) (u v : (ZMod q)ˣ),
      (∑ χ ∈ primitiveParity q j,
        χ (u : ZMod q) * star (χ (v : ZMod q))) =
        ((q - 1 : ℕ) : ℂ) / 2 *
          ((if (u : ZMod q) = (v : ZMod q) then 1 else 0) +
            (-1 : ℂ) ^ j.val *
            (if (u : ZMod q) = -(v : ZMod q) then 1 else 0)) -
          (if j = 0 then 1 else 0)

private theorem isPrimitive_iff_ne_one {q : ℕ} (hq : q.Prime)
    (χ : DirichletCharacter ℂ q) : χ.IsPrimitive ↔ χ ≠ 1 := by
  let : NeZero q := ⟨hq.ne_zero⟩
  have hd := χ.conductor_dvd_level
  by_cases h : χ = 1
  · have hc := (χ.eq_one_iff_conductor_eq_one).mp h
    rw [χ.isPrimitive_def, hc]
    simp [h, hq.ne_one.symm]
  · have hc : χ.conductor = q :=
      ((Nat.dvd_prime hq).mp hd).resolve_left
        (fun h' => h ((χ.eq_one_iff_conductor_eq_one).mpr h'))
    simp [χ.isPrimitive_def, hc, h]

open scoped Classical in
private theorem parity_projector (q : ℕ) (hq : q.Prime) (j : Fin 2)
    (χ : DirichletCharacter ℂ q) (u v : (ZMod q)ˣ) :
    (if χ.IsPrimitive ∧ χ (-1 : ZMod q) = (-1 : ℂ) ^ j.val then
      χ (u : ZMod q) * star (χ (v : ZMod q)) else 0) =
    (1 + (-1 : ℂ) ^ j.val * χ (-1 : ZMod q)) / 2 *
      (χ (u : ZMod q) * star (χ (v : ZMod q))) -
    (if χ = 1 then (if j = 0 then 1 else 0) else 0) := by
  classical
  rw [isPrimitive_iff_ne_one hq χ]
  by_cases h : χ = 1
  · subst χ
    have hneg : (1 : DirichletCharacter ℂ q) (-1 : ZMod q) = 1 :=
      DirichletCharacter.even_one
    fin_cases j <;> norm_num [hneg, MulChar.one_apply_coe]
  · rcases χ.even_or_odd with he | ho
    · have hh : χ (-1 : ZMod q) = 1 := he
      fin_cases j <;> norm_num [h, hh]
    · have hh : χ (-1 : ZMod q) = -1 := ho
      fin_cases j <;> norm_num [h, hh]

private theorem sum_char_mul_star {q : ℕ} (hq : q.Prime) (x : ZMod q)
    (v : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, χ x * star (χ (v : ZMod q))) =
      if x = (v : ZMod q) then ((q - 1 : ℕ) : ℂ) else 0 := by
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, χ (v : ZMod q)⁻¹ * χ x := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [MulChar.star_apply', MulChar.inv_apply', mul_comm]
    _ = _ := by
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ v.isUnit, Nat.totient_prime hq]
      simp only [show ((v : ZMod q) = x) ↔ (x = (v : ZMod q)) by exact eq_comm]

theorem parity_orthogonality : ParityOrthogonalitySpec := by
  classical
  intro q hq _ j u v
  unfold primitiveParity
  rw [Finset.sum_filter]
  simp_rw [parity_projector q hq j]
  rw [Finset.sum_sub_distrib]
  have hprincipal :
      (∑ χ : DirichletCharacter ℂ q, if χ = 1 then (if j = 0 then (1 : ℂ) else 0) else 0) =
        (if j = 0 then 1 else 0) := by simp
  rw [hprincipal]
  have hsum :
      (∑ χ : DirichletCharacter ℂ q, (1 + (-1 : ℂ) ^ j.val * χ (-1 : ZMod q)) / 2 *
        (χ (u : ZMod q) * star (χ (v : ZMod q)))) =
      ((∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q) * star (χ (v : ZMod q))) +
        (-1 : ℂ) ^ j.val *
          (∑ χ : DirichletCharacter ℂ q, χ (-(u : ZMod q)) * star (χ (v : ZMod q)))) / 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro χ _
    rw [show χ (-(u : ZMod q)) = χ (-1 : ZMod q) * χ (u : ZMod q) by
      rw [← neg_one_mul, map_mul]]
    ring
  rw [hsum, sum_char_mul_star hq, sum_char_mul_star hq]
  simp only [show (-(u : ZMod q) = (v : ZMod q)) ↔
    ((u : ZMod q) = -(v : ZMod q)) by exact neg_eq_iff_eq_neg]
  split_ifs <;> ring

theorem parity_count : ParityCountSpec := by
  classical
  intro q hq hodd
  have hmod : q % 2 = 1 := Nat.odd_iff.mp hodd
  have hge : 3 ≤ q := by
    have := hq.two_le
    omega
  let : Fact (2 < q) := ⟨hge⟩
  have hz : (1 : ZMod q) ≠ -1 := ZMod.neg_one_ne_one.symm
  have he := parity_orthogonality q hq hodd 0 1 1
  have ho := parity_orthogonality q hq hodd 1 1 1
  norm_num [hz, nsmul_eq_mul] at he ho
  have hEven : (2 : ℂ) * ((primitiveParity q 0).card : ℂ) + 2 = ((q - 1 : ℕ) : ℂ) := by
    linear_combination 2 * he
  have hOdd : (2 : ℂ) * ((primitiveParity q 1).card : ℂ) = ((q - 1 : ℕ) : ℂ) := by
    linear_combination 2 * ho
  have hEvenNat : 2 * (primitiveParity q 0).card + 2 = q - 1 := by
    exact_mod_cast hEven
  have hOddNat : 2 * (primitiveParity q 1).card = q - 1 := by
    exact_mod_cast hOdd
  refine ⟨?_, ?_, parity_count_sum q hge hmod⟩
  · unfold evenPrimitiveCount
    omega
  · unfold oddPrimitiveCount
    omega

theorem even_primitive_empty_three : primitiveParity 3 0 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact (parity_count 3 Nat.prime_three ⟨1, by decide⟩).1

structure DiagonalWitness where
  g : ℕ
  d₁ : ℕ
  e₁ : ℕ
  ell : ℕ

def DiagonalSpec : Prop :=
  ∀ d e m n : ℕ, 0 < d → 0 < e → 0 < m → 0 < n →
    (d * m = e * n ↔
      ∃! w : DiagonalWitness,
        w.g = Nat.gcd d e ∧ 0 < w.ell ∧ w.d₁.Coprime w.e₁ ∧
          d = w.g * w.d₁ ∧ e = w.g * w.e₁ ∧
          m = w.e₁ * w.ell ∧ n = w.d₁ * w.ell)

theorem diagonal_unique : DiagonalSpec := by
  intro d e m n hd he hm _
  constructor
  · intro h
    let g := d.gcd e
    let d₁ := d / g
    let e₁ := e / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
    have hd' : d = g * d₁ := by
      rw [mul_comm]
      exact (Nat.div_mul_cancel (Nat.gcd_dvd_left d e)).symm
    have he' : e = g * e₁ := by
      rw [mul_comm]
      exact (Nat.div_mul_cancel (Nat.gcd_dvd_right d e)).symm
    have hcop : d₁.Coprime e₁ := Nat.coprime_div_gcd_div_gcd hg
    have he₁ : 0 < e₁ := Nat.pos_of_ne_zero fun hz => by
      rw [he', hz, mul_zero] at he
      exact (lt_irrefl 0) he
    have hred : d₁ * m = e₁ * n := Nat.eq_of_mul_eq_mul_left hg (calc
      g * (d₁ * m) = d * m := by rw [← mul_assoc, ← hd']
      _ = e * n := h
      _ = g * (e₁ * n) := by rw [← mul_assoc, ← he'])
    have hdiv : e₁ ∣ m :=
      hcop.symm.dvd_of_dvd_mul_left (hred ▸ dvd_mul_right e₁ n)
    obtain ⟨ell, hm'⟩ := hdiv
    have hell : 0 < ell := Nat.pos_of_ne_zero fun hz => by
      rw [hm', hz, mul_zero] at hm
      exact (lt_irrefl 0) hm
    have hn' : n = d₁ * ell := Nat.eq_of_mul_eq_mul_left he₁ (calc
      e₁ * n = d₁ * m := hred.symm
      _ = e₁ * (d₁ * ell) := by rw [hm', mul_left_comm])
    refine ⟨⟨g, d₁, e₁, ell⟩, ⟨rfl, hell, hcop, hd', he', hm', hn'⟩, ?_⟩
    rintro ⟨g', d₂, e₂, ell'⟩ ⟨hg', _, _, hd₂, he₂, hm₂, _⟩
    change g' = g at hg'
    subst g'
    have hdd : d₂ = d₁ := Nat.eq_of_mul_eq_mul_left hg (hd₂.symm.trans hd')
    have hee : e₂ = e₁ := Nat.eq_of_mul_eq_mul_left hg (he₂.symm.trans he')
    subst d₂
    subst e₂
    have hll : ell' = ell := Nat.eq_of_mul_eq_mul_left he₁ (hm₂.symm.trans hm')
    subst ell'
    rfl
  · rintro ⟨⟨g, d₁, e₁, ell⟩, ⟨_, _, _, hd', he', hm', hn'⟩, _⟩
    rw [hd', he', hm', hn']
    ac_rfl

noncomputable def localA (x y z : ℂ) : ℂ :=
  (1 - x - y + z) * (1 - z) / ((1 - x) * (1 - y))

theorem local_factor_numerator (x y z : ℂ) :
    (1 - x - y + z) * (1 - z) =
      (1 - x) * (1 - y) - (z - x) * (z - y) := by
  ring

theorem local_factorization (x y z : ℂ) (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0) :
    localA x y z = 1 - (z - x) * (z - y) / ((1 - x) * (1 - y)) := by
  unfold localA
  rw [local_factor_numerator, sub_div, div_self (mul_ne_zero hx hy)]

theorem finite_factorization {ι : Type*} (P : Finset ι) (x y z : ι → ℂ) :
    (∏ p ∈ P, (1 - x p - y p + z p)) * (∏ p ∈ P, (1 - z p)) =
      ∏ p ∈ P, ((1 - x p) * (1 - y p) - (z p - x p) * (z p - y p)) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  exact local_factor_numerator (x p) (y p) (z p)

theorem direct_cancel_local (z : ℂ) (hz : 1 - z ≠ 0) :
    (1 - z - z + z) / (1 - z) = 1 := by
  rw [show (1 - z - z + z : ℂ) = 1 - z by ring, div_self hz]

theorem degenerate_swap (invZeta : ℂ → ℂ) (h : invZeta 1 = 0) (B : ℂ) :
    B * invZeta 1 * invZeta 1 = 0 := by
  simp [h]

noncomputable def Xfac (q : ℕ) (j : Fin 2) (a : ℂ) : ℂ :=
  Complex.exp (((1 / 2 : ℂ) - a) * (Real.log ((q : ℝ) / Real.pi) : ℂ)) *
    (Complex.Gamma ((1 - a + (j.val : ℂ)) / 2) /
     Complex.Gamma ((a + (j.val : ℂ)) / 2))

def GammaReflectionSpec : Prop :=
  ∀ (q : ℕ) (j : Fin 2) (a : ℂ), 0 < q → 0 < a.re → a.re < 1 →
    Xfac q j a * Xfac q j (1 - a) = 1

theorem gamma_reflection : GammaReflectionSpec := by
  intro q j a _ ha₀ ha₁
  have hj : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
  have hG₁ : Complex.Gamma ((1 - a + (j.val : ℂ)) / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.sub_re, Complex.one_re,
      Complex.natCast_re]
    linarith
  have hG₂ : Complex.Gamma ((a + (j.val : ℂ)) / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.natCast_re]
    linarith
  unfold Xfac
  rw [show (1 - (1 - a) + (j.val : ℂ)) / 2 = (a + (j.val : ℂ)) / 2 by ring]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  have hexp (L : ℂ) : ((1 / 2 : ℂ) - a) * L + (1 / 2 - (1 - a)) * L = 0 := by
    ring
  rw [hexp, Complex.exp_zero, one_mul]
  field_simp

theorem reflected_pole_arguments (a b : ℂ) :
    let w₀ := (1 - a - b) / 2
    1 - b - w₀ = a + w₀ ∧ 1 - a - w₀ = b + w₀ ∧
      1 - a - b - w₀ = w₀ := by
  dsimp
  exact ⟨by ring, by ring, by ring⟩

theorem pole_residue_sum (w f g : ℂ) (hm : f = g) :
    f / w + g / (-w) = 0 := by
  rw [← hm, div_neg, add_neg_cancel]

theorem distinct_pole_residue_sum (w₀ f g : ℂ) (_hw : w₀ ≠ 0) (hm : f = g) :
    f / w₀ + g / (-w₀) = 0 :=
  pole_residue_sum w₀ f g hm

noncomputable def zetaAway (q : ℕ) (z : ℂ) : ℂ :=
  (1 - (q : ℂ) ^ (-z)) * riemannZeta z

def ReciprocalZetaAtOneSpec : Prop :=
  ∀ q : ℕ, q.Prime → ∃ f : ℂ → ℂ,
    AnalyticAt ℂ f 1 ∧ f 1 = 0 ∧
      HasDerivAt f ((1 - (q : ℂ)⁻¹)⁻¹) 1 ∧
      ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball (1 : ℂ) r, z ≠ 1 →
        f z = (zetaAway q z)⁻¹

/-- The value at one of the Euler-deleted reciprocal is its removable value. -/
theorem reciprocal_zeta_at_one : ReciprocalZetaAtOneSpec := by
  intro q hq
  let G := Function.update (fun z : ℂ ↦ (z - 1) * riemannZeta z) 1 1
  have hG : AnalyticAt ℂ G 1 := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change z ≠ 1 at hz
      apply DifferentiableAt.congr_of_eventuallyEq
        (((differentiableAt_id.sub_const (1 : ℂ)).mul (differentiableAt_riemannZeta hz)))
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
      exact Function.update_of_ne hw _ _
    · simpa only [G, continuousAt_update_same] using riemannZeta_residue_one
  let K : ℂ → ℂ := fun z ↦ 1 - (q : ℂ) ^ (-z)
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hq1 : (q : ℂ) ≠ 1 := by exact_mod_cast hq.ne_one
  have hK : AnalyticAt ℂ K 1 := by
    have hc : Differentiable ℂ (fun z : ℂ ↦ (q : ℂ) ^ (-z)) :=
      differentiable_neg.const_cpow (Or.inl hq0)
    exact ((differentiable_const (c := (1 : ℂ))).sub hc).analyticAt 1
  have hKG : (fun z ↦ K z * G z) 1 = 1 - (q : ℂ)⁻¹ := by
    simp [K, G, Complex.cpow_neg_one]
  have hKG0 : (fun z ↦ K z * G z) 1 ≠ 0 := by
    rw [hKG, sub_ne_zero]
    exact fun h ↦ hq1 (inv_eq_one.mp h.symm)
  have hInv : AnalyticAt ℂ (fun z ↦ (K z * G z)⁻¹) 1 :=
    (hK.mul hG).inv hKG0
  let f : ℂ → ℂ := fun z ↦ (z - 1) * (K z * G z)⁻¹
  refine ⟨f, (analyticAt_id.sub analyticAt_const).mul hInv, by simp [f], ?_, 1, zero_lt_one, ?_⟩
  · have hf := (hasDerivAt_id' (1 : ℂ)).sub_const 1
    simpa [f, hKG] using hf.fun_mul hInv.differentiableAt.hasDerivAt
  · intro z _ hz
    change (z - 1) * (K z * G z)⁻¹ = (K z * riemannZeta z)⁻¹
    rw [show G z = (z - 1) * riemannZeta z by exact Function.update_of_ne hz _ _,
      show K z * ((z - 1) * riemannZeta z) = (K z * riemannZeta z) * (z - 1) by ring,
      mul_inv_rev, mul_inv_cancel_left₀ (sub_ne_zero.mpr hz)]

private noncomputable def zeroSecond : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).prod 0

private theorem zeroSecond_apply (z : ℂ × ℂ) : zeroSecond z = (z.1, 0) := rfl

private theorem norm_zeroSecond_le : ‖zeroSecond‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [zeroSecond_apply, one_mul]
  simp [Prod.norm_def]

private noncomputable def quotientSlot {n : ℕ}
    (p : (ℂ × ℂ) [×(n + 1)]→L[ℂ] ℂ) (i : Fin (n + 1)) :
    (ℂ × ℂ) [×n]→L[ℂ] ℂ :=
  (p.curryMid i (0, 1)).compContinuousLinearMap fun j =>
    if (i.succAbove j).val < i.val then ContinuousLinearMap.id ℂ (ℂ × ℂ) else zeroSecond

private theorem norm_quotientSlot_le {n : ℕ}
    (p : (ℂ × ℂ) [×(n + 1)]→L[ℂ] ℂ) (i : Fin (n + 1)) :
    ‖quotientSlot p i‖ ≤ ‖p‖ := by
  unfold quotientSlot
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod :
      (∏ j : Fin n, ‖if (i.succAbove j).val < i.val
          then ContinuousLinearMap.id ℂ (ℂ × ℂ) else zeroSecond‖) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
    split
    · simp
    · exact norm_zeroSecond_le
  refine (mul_le_of_le_one_right (norm_nonneg _) hprod).trans ?_
  simpa [ContinuousMultilinearMap.norm_curryMid, Prod.norm_def] using
    (p.curryMid i).le_opNorm ((0, 1) : ℂ × ℂ)

/-- The quotient coefficients telescope as the second coordinate is restored one slot at a time. -/
private noncomputable def divisionSeries
    (p : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ) :
    FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ :=
  fun n => ∑ i : Fin (n + 1), quotientSlot (p (n + 1)) i

private theorem divisionSeries_apply (p : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ)
    (n : ℕ) (z : ℂ × ℂ) :
    z.2 * divisionSeries p n (fun _ => z) =
      p (n + 1) (fun _ => z) - p (n + 1) (fun _ => zeroSecond z) := by
  let stage (k : ℕ) (i : Fin (n + 1)) := if i.val < k then z else zeroSecond z
  let evaluate (k : ℕ) := p (n + 1) (stage k)
  have hstep (i : Fin (n + 1)) :
      z.2 * quotientSlot (p (n + 1)) i (fun _ => z) =
        evaluate (i.val + 1) - evaluate i.val := by
    let tail (j : Fin n) := stage i.val (i.succAbove j)
    have hslot (j : Fin n) :
        (if (i.succAbove j).val < i.val then ContinuousLinearMap.id ℂ (ℂ × ℂ)
          else zeroSecond) z = tail j := by
      dsimp only [tail, stage]
      split <;> rfl
    have hbefore : i.insertNth (zeroSecond z) tail = stage i.val := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [stage]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        rw [Fin.insertNth_apply_succAbove]
    have hafter : i.insertNth z tail = stage (i.val + 1) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [stage]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        rw [Fin.insertNth_apply_succAbove]
        have hne : (i.succAbove j).val ≠ i.val :=
          fun h => Fin.succAbove_ne i j (Fin.ext h)
        dsimp only [tail, stage]
        have hlt : (i.succAbove j).val < i.val + 1 ↔ (i.succAbove j).val < i.val := by omega
        simp only [hlt]
    simp only [quotientSlot, ContinuousMultilinearMap.compContinuousLinearMap_apply, hslot]
    change (z.2 • ((p (n + 1)).curryMid i (0, 1)) : (ℂ × ℂ) [×n]→L[ℂ] ℂ) tail = _
    rw [← map_smul, show z.2 • ((0, 1) : ℂ × ℂ) = z - zeroSecond z by
      rcases z with ⟨x, y⟩
      simp [zeroSecond_apply]]
    rw [map_sub, sub_apply]
    simp only [ContinuousMultilinearMap.curryMid_apply, hafter, hbefore, evaluate]
  have hstart : stage 0 = fun _ => zeroSecond z := by
    funext i
    simp [stage]
  have hend : stage (n + 1) = fun _ => z := by
    funext i
    simp [stage, i.isLt]
  simp only [divisionSeries, sum_apply, Finset.mul_sum, hstep]
  rw [Fin.sum_univ_eq_sum_range fun k => evaluate (k + 1) - evaluate k,
    Finset.sum_range_sub]
  simp only [evaluate, hstart, hend]

private theorem divisionSeries_radius
    (p : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ) {R : ℝ≥0}
    (hR : 0 < R) (hRp : (R : ℝ≥0∞) < p.radius) :
    ((R / 2 : ℝ≥0) : ℝ≥0∞) ≤ (divisionSeries p).radius := by
  have hg := p.summable_norm_mul_pow hRp
  have htail := (summable_nat_add_iff 1).2 hg
  have hmajor := htail.mul_left ((R : ℝ)⁻¹)
  apply (divisionSeries p).le_radius_of_summable
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hmajor
  have hnorm : ‖divisionSeries p n‖ ≤ (n + 1 : ℝ) * ‖p (n + 1)‖ := by
    unfold divisionSeries
    refine (norm_sum_le _ _).trans ?_
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin (n + 1)))) =>
        norm_quotientSlot_le (p (n + 1)) i)
  have hn : (n + 1 : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (by simpa using Nat.choose_succ_le_two_pow n 1 : n + 1 ≤ 2 ^ n)
  have hdiv : (‖p (n + 1)‖ * ((R : ℝ) / 2) ^ n) * 2 ^ n =
      (R : ℝ)⁻¹ * (‖p (n + 1)‖ * (R : ℝ) ^ (n + 1)) := by
    rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), pow_succ]
    field_simp [(show (R : ℝ) ≠ 0 from NNReal.coe_ne_zero.mpr hR.ne')]
  calc
    _ ≤ ((n + 1 : ℝ) * ‖p (n + 1)‖) * ((R : ℝ) / 2) ^ n :=
      mul_le_mul_of_nonneg_right hnorm (by positivity)
    _ ≤ ((2 : ℝ) ^ n * ‖p (n + 1)‖) * ((R : ℝ) / 2) ^ n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (norm_nonneg _)) (by positivity)
    _ = _ := by rw [← hdiv]; ring

def CoalescedPoleDivisionSpec : Prop :=
  ∀ (a₀ b₀ : ℂ) (f : ℂ × ℂ → ℂ),
    (1 - a₀ - b₀) / 2 = 0 →
    AnalyticAt ℂ f (a₀, 0) →
    (∃ r : ℝ, 0 < r ∧ ∀ a ∈ Metric.ball a₀ r, f (a, 0) = 0) →
    ∃ r : ℝ, 0 < r ∧ ∃ g : ℂ × ℂ → ℂ,
      AnalyticAt ℂ g (a₀, 0) ∧
        ∀ p ∈ Metric.ball (a₀, (0 : ℂ)) r, f p = p.2 * g p

/-- Divisibility by the transverse coordinate at a coalesced pole. -/
theorem coalesced_pole_division : CoalescedPoleDivisionSpec := by
  intro a₀ _ f _ hf hvan
  rcases hf with ⟨p, r, hp⟩
  rcases hvan with ⟨δ, hδ, hzvan⟩
  rcases ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos with ⟨R, hR0, hRr⟩
  have hR : 0 < R := by exact_mod_cast hR0
  let ρ : ℝ≥0 := R / 2
  have hρ : 0 < ρ := by positivity
  have hρR : ρ < R := by
    change R / 2 < R
    exact (div_lt_iff₀ (by norm_num)).2 (by simpa [mul_two] using lt_add_of_pos_right R hR)
  have hρr : (ρ : ℝ≥0∞) < r := (ENNReal.coe_lt_coe.2 hρR).trans hRr
  let q := divisionSeries p
  have hρq : (ρ : ℝ≥0∞) ≤ q.radius :=
    divisionSeries_radius p hR (hRr.trans_le hp.r_le)
  have hq : 0 < q.radius := (by exact_mod_cast hρ : (0 : ℝ≥0∞) < ρ).trans_le hρq
  have hQ := q.hasFPowerSeriesOnBall hq
  let c : ℂ × ℂ := (a₀, 0)
  let g : ℂ × ℂ → ℂ := fun z => q.sum (z - c)
  have hg : AnalyticAt ℂ g c := by
    simpa [g] using hQ.analyticAt.comp_sub c
  refine ⟨min (ρ : ℝ) δ, lt_min (by exact_mod_cast hρ) hδ, g, hg, ?_⟩
  intro z hz
  let x := z - c
  have hxc : ‖x‖ = dist z c := dist_eq_norm z c |>.symm
  have hsmall : ‖x‖ < (ρ : ℝ) := by
    rw [hxc]
    exact (Metric.mem_ball.mp hz).trans_le (min_le_left _ _)
  have hsmall₀ : ‖zeroSecond x‖ < (ρ : ℝ) := by
    apply lt_of_le_of_lt _ hsmall
    rw [zeroSecond_apply]
    simp [Prod.norm_def]
  have hball {y : ℂ × ℂ} (h : ‖y‖ < (ρ : ℝ)) :
      y ∈ Metric.eball 0 (ρ : ℝ≥0∞) := by
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right]
    exact h
  have hxq : x ∈ Metric.eball 0 q.radius :=
    Metric.eball_subset_eball hρq (hball hsmall)
  have hxr : x ∈ Metric.eball 0 r :=
    Metric.eball_subset_eball hρr.le (hball hsmall)
  have hxr₀ : zeroSecond x ∈ Metric.eball 0 r :=
    Metric.eball_subset_eball hρr.le (hball hsmall₀)
  have hc : c + x = z := by
    dsimp [x]
    abel
  have hc₀ : c + zeroSecond x = (z.1, 0) := by
    apply Prod.ext <;> simp [zeroSecond_apply, x, c]
  have hfirst : z.1 ∈ Metric.ball a₀ δ := by
    apply Metric.mem_ball.mpr
    exact (le_max_left _ _).trans_lt ((Metric.mem_ball.mp hz).trans_le (min_le_right _ _))
  have hdiff := (hp.hasSum hxr).sub (hp.hasSum hxr₀)
  rw [hc, hc₀, hzvan z.1 hfirst, sub_zero] at hdiff
  have hz0 : p 0 (fun _ => x) - p 0 (fun _ => zeroSecond x) = 0 := by
    rw [show (fun _ : Fin 0 => x) = (fun _ => zeroSecond x) from funext Fin.elim0, sub_self]
  have htail := (hasSum_nat_add_iff' 1).mpr hdiff
  simp only [Finset.sum_range_one, hz0, sub_zero] at htail
  have hquo : HasSum (fun n => q n (fun _ => x)) (q.sum x) :=
    (q.hasSum hxq)
  have hmul := hquo.mul_left x.2
  simp_rw [q, divisionSeries_apply] at hmul
  simpa [x, c, g] using htail.unique hmul

theorem hyperbolic_balance (eta k : ℝ) :
    eta * k = (1 / 2 : ℝ) - k * (1 / 2 - eta) ↔ k = 1 := by
  constructor <;> intro h <;> linarith [show k * (1 / 2 - eta) =
    k / 2 - eta * k by ring]

theorem rectangular_balance (eta k : ℝ) :
    eta * k = (1 / 2 : ℝ) - k * (1 - 2 * eta) ↔ 2 * (1 - eta) * k = 1 := by
  constructor <;> intro h <;> nlinarith

theorem merged_balance (d k : ℝ) :
    d * k = 1 - k * (1 / 2 - d) ↔ k = 2 := by
  constructor <;> intro h <;> linarith [show k * (1 / 2 - d) =
    k / 2 - d * k by ring]

theorem rectangular_balance_iff_cutoff (eta k : ℝ) (heta : eta < 1) :
    eta * k = (1 / 2 : ℝ) - k * (1 - 2 * eta) ↔ k = 1 / (2 * (1 - eta)) := by
  have hden : 0 < 2 * (1 - eta) := by linarith
  rw [rectangular_balance, eq_div_iff hden.ne', mul_comm k]

theorem rectangular_cutoff_lt_hyperbolic (eta : ℝ) (heta : eta < 1 / 16) :
    1 / (2 * (1 - eta)) < 1 := by
  have hden : 0 < 2 * (1 - eta) := by linarith
  apply (div_lt_iff₀ hden).2
  linarith

theorem rectangular_saving_lt_hyperbolic (eta : ℝ) (heta₀ : 0 < eta)
    (heta₁ : eta < 1 / 16) : eta * (1 / (2 * (1 - eta))) < eta := by
  simpa only [mul_one] using
    mul_lt_mul_of_pos_left (rectangular_cutoff_lt_hyperbolic eta heta₁) heta₀

theorem interpolation_gap (eta theta : ℝ) (h : theta < eta) :
    eta + theta > 2 * theta := by
  linarith

theorem interpolation_exponent (eta theta : ℝ) (he : eta ≠ 0) :
    ((theta + eta) / (2 * eta)) * (-2 * eta) = -(eta + theta) := by
  field_simp
  ring

theorem scalar_threshold (eta omega : ℝ) (heta : eta < 1 / 2)
    (hω : 2 * eta < omega) :
    let saving := min (omega - 2 * eta) (1 / 2 - eta)
    0 < saving ∧ 1 + 2 * eta - omega ≤ 1 - saving ∧
      1 / 2 + eta ≤ 1 - saving := by
  dsimp
  have h₁ := min_le_left (omega - 2 * eta) (1 / 2 - eta)
  have h₂ := min_le_right (omega - 2 * eta) (1 / 2 - eta)
  refine ⟨lt_min (sub_pos.mpr hω) (sub_pos.mpr heta), ?_, ?_⟩
  · linarith
  · linarith

/-- A conductor-power bound with an arbitrary positive exponent loss. -/
def OddPrimePowerBound (f : ℕ → ℂ) (power : ℝ) : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ K : ℝ, 0 < K ∧
    ∀ q : ℕ, q.Prime → Odd q → ‖f q‖ ≤ K * (q : ℝ) ^ (power + eps)

noncomputable def scalarTransferCoefficient (eta : ℝ) (q : ℕ) : ℂ :=
  (((q : ℂ) - 2) / ((q : ℂ) - 1)) *
    (((2 * (q : ℝ)) ^ (1 + 2 * eta) : ℝ) : ℂ)

/-- The repository's Dirichlet GRH proposition, restated for the module system.
The audit checks definitional equality with the legacy declaration. -/
abbrev DirichletGRHInput : Prop :=
  ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

/-- The analytic transfer estimate is the input to the scalar power comparison. -/
def ScalarTransferSpec (discrepancy error : ℕ → ℂ) (eta : ℝ) : Prop :=
  DirichletGRHInput → 0 < eta → eta < 1 / 16 →
    OddPrimePowerBound (fun q => discrepancy q - scalarTransferCoefficient eta q * error q)
      (1 / 2 + eta)

theorem scalar_transfer_spec_of_identity (discrepancy error remainder : ℕ → ℂ) (eta : ℝ)
    (hRem : OddPrimePowerBound remainder (1 / 2 + eta))
    (hIdentity : ∀ q : ℕ, q.Prime → Odd q →
      discrepancy q = scalarTransferCoefficient eta q * error q + remainder q) :
    ScalarTransferSpec discrepancy error eta := by
  intro _ _ _ eps heps
  obtain ⟨K, hK, hb⟩ := hRem eps heps
  refine ⟨K, hK, fun q hq hodd => ?_⟩
  simp only [hIdentity q hq hodd, add_sub_cancel_left]
  exact hb q hq hodd

private theorem scalar_character_coefficient_norm_le_one (q : ℕ) (h : 2 ≤ q) :
    ‖((q : ℂ) - 2) / ((q : ℂ) - 1)‖ ≤ 1 := by
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast h
  have h₁ : 0 < (q : ℝ) - 1 := by linarith
  have h₂ : 0 ≤ (q : ℝ) - 2 := by linarith
  have heq : ((q : ℂ) - 2) / ((q : ℂ) - 1) =
      (((q : ℝ) - 2) / ((q : ℝ) - 1) : ℝ) := by
    push_cast
    rfl
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg h₂ h₁.le)]
  exact (div_le_one h₁).2 (by linarith)

private theorem scalar_transfer_coefficient_bound (eta : ℝ) (q : ℕ) (hq : q.Prime) :
    ‖scalarTransferCoefficient eta q‖ ≤ (2 : ℝ) ^ (1 + 2 * eta) * (q : ℝ) ^ (1 + 2 * eta) := by
  have hq' : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hpow : 0 ≤ (2 * (q : ℝ)) ^ (1 + 2 * eta) :=
    Real.rpow_nonneg (by positivity) _
  unfold scalarTransferCoefficient
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpow,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hq']
  exact mul_le_of_le_one_left (by positivity) (scalar_character_coefficient_norm_le_one q hq.two_le)

theorem scalar_transfer_power_saving (discrepancy error : ℕ → ℂ) (eta omega : ℝ)
    (hGRH : DirichletGRHInput) (heta₀ : 0 < eta) (heta₁ : eta < 1 / 16)
    (hω : 2 * eta < omega) (hTransfer : ScalarTransferSpec discrepancy error eta)
    (hError : OddPrimePowerBound error (-omega)) :
    0 < min (omega - 2 * eta) (1 / 2 - eta) ∧
      OddPrimePowerBound discrepancy (1 - min (omega - 2 * eta) (1 / 2 - eta)) := by
  let saving := min (omega - 2 * eta) (1 / 2 - eta)
  obtain ⟨hs, hFirst, hSecond⟩ := scalar_threshold eta omega (by linarith) hω
  refine ⟨hs, ?_⟩
  intro eps heps
  obtain ⟨K, hK, hKbound⟩ := hTransfer hGRH heta₀ heta₁ eps heps
  obtain ⟨C, hC, hCbound⟩ := hError eps heps
  let A := (2 : ℝ) ^ (1 + 2 * eta)
  have hA : 0 < A := by
    dsimp [A]
    positivity
  refine ⟨K + A * C, by positivity, ?_⟩
  intro q hq hodd
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_le
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq.pos
  let model := scalarTransferCoefficient eta q * error q
  have hmodel : ‖model‖ ≤ A * C * (q : ℝ) ^ (1 - saving + eps) := calc
    ‖model‖ = ‖scalarTransferCoefficient eta q‖ * ‖error q‖ := norm_mul _ _
    _ ≤ (A * (q : ℝ) ^ (1 + 2 * eta)) * (C * (q : ℝ) ^ (-omega + eps)) :=
      mul_le_mul (scalar_transfer_coefficient_bound eta q hq) (hCbound q hq hodd)
        (norm_nonneg _) (by positivity)
    _ = (A * C) * (q : ℝ) ^ ((1 + 2 * eta) + (-omega + eps)) := by
      rw [Real.rpow_add hq₀ (1 + 2 * eta) (-omega + eps)]
      ac_rfl
    _ ≤ (A * C) * (q : ℝ) ^ (1 - saving + eps) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hq₁ (by linarith)) (by positivity)
  have hgap : ‖discrepancy q - model‖ ≤ K * (q : ℝ) ^ (1 - saving + eps) :=
    (hKbound q hq hodd).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hq₁ (by linarith)) hK.le)
  calc
    ‖discrepancy q‖ = ‖discrepancy q - model + model‖ := by rw [sub_add_cancel]
    _ ≤ ‖discrepancy q - model‖ + ‖model‖ := norm_add_le _ _
    _ ≤ (K + A * C) * (q : ℝ) ^ (1 - saving + eps) := by
      rw [add_mul]
      exact add_le_add hgap hmodel

/-- The local Hardy–Littlewood factors of the weighted Goldbach discrepancy. -/
noncomputable def goldbachSingularSeries (N : ℕ) : ℝ :=
  ∏' p : Nat.Primes,
    if p.val ∣ N then (p.val : ℝ) / ((p.val : ℝ) - 1)
    else (p.val : ℝ) * ((p.val : ℝ) - 2) / (((p.val : ℝ) - 1) ^ 2)

noncomputable def goldbachDiscrepancy (q : ℕ) : ℂ :=
  ((∑ m ∈ Finset.Icc 1 (2 * q - 1),
      ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (2 * q - m)) -
    (2 * (q : ℝ)) * goldbachSingularSeries (2 * q) : ℝ)

theorem goldbach_power_saving (error : ℕ → ℂ) (eta omega : ℝ)
    (hGRH : DirichletGRHInput) (heta₀ : 0 < eta) (heta₁ : eta < 1 / 16)
    (hω : 2 * eta < omega) (hTransfer : ScalarTransferSpec goldbachDiscrepancy error eta)
    (hError : OddPrimePowerBound error (-omega)) :
    0 < min (omega - 2 * eta) (1 / 2 - eta) ∧
      OddPrimePowerBound goldbachDiscrepancy (1 - min (omega - 2 * eta) (1 / 2 - eta)) :=
  scalar_transfer_power_saving goldbachDiscrepancy error eta omega hGRH heta₀ heta₁ hω hTransfer hError

end FareyGoldbach.DirichletRatios
