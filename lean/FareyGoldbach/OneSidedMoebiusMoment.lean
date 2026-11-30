module

public import Mathlib
public import FareyGoldbach.DirichletRatios

/-!
# Finite certificates for the one-sided Möbius moment

The algebra below is unconditional. The inequalities for the Dirichlet moment use
the separate analytic contracts stated below the finite certificates.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators ContDiff Matrix Topology
open Filter MeasureTheory

namespace FareyGoldbach.OneSidedMoebiusMoment

def OddPrime (q : ℕ) : Prop := q.Prime ∧ q % 2 = 1

noncomputable def ell (q : ℕ) : ℝ := Real.log (q : ℝ)

noncomputable abbrev rp := Real.rpow

def MainRange (b k : ℝ) : Prop :=
  1 / 2 < b ∧ b < 1 ∧ 0 ≤ k ∧ k < 2 * (1 - b)

theorem mainErrorExponents (b k : ℝ) (h : MainRange b k) :
    1 - 2*b < 0 ∧ b + k/2 - 1 < 0 := by
  exact ⟨by linarith [h.1], by linarith [h.2.2.2]⟩

theorem benchmarkExponents :
    MainRange (2/3 : ℝ) (1/3 : ℝ) ∧
      1 - 2*(2/3 : ℝ) = -1/3 ∧
      (2/3 : ℝ) + (1/3 : ℝ)/2 - 1 = -1/6 := by
  norm_num [MainRange]

theorem mainErrorTendsToZero (b k : ℝ) (h : MainRange b k) :
    Tendsto (fun L : ℝ => rp L (1-2*b) + rp L (b+k/2-1)*Real.log L)
      atTop (𝓝 0) := by
  let e := 1-b-k/2
  have he : 0 < e := by
    have hn := (mainErrorExponents b k h).2
    dsimp [e]
    linarith
  have hd : Tendsto (fun L : ℝ => rp L (1-2*b)) atTop (𝓝 0) := by
    have hn := (mainErrorExponents b k h).1
    convert tendsto_rpow_neg_atTop (show 0 < 2*b-1 by linarith) using 1
    ext L
    change L ^ (1-2*b) = L ^ (-(2*b-1))
    congr 1
    ring
  have ho : Tendsto (fun L : ℝ => rp L (b+k/2-1)*Real.log L) atTop (𝓝 0) := by
    apply ((isLittleO_log_rpow_atTop he).tendsto_div_nhds_zero).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    dsimp
    rw [show b+k/2-1 = -e by dsimp [e]; ring, Real.rpow_neg hL]
    rw [div_eq_mul_inv, mul_comm]
  simpa only [zero_add] using hd.add ho

private theorem rpow_square (L x : ℝ) (hL : 0 ≤ L) :
    (rp L x)^2 = rp L (2*x) := by
  change (L ^ x)^2 = L ^ (2*x)
  rw [mul_comm, Real.rpow_mul hL, Real.rpow_two]

theorem heightPower (L b : ℝ) (hL : 0 < L) :
    L * (rp L (-b))^2 = rp L (1 - 2*b) := by
  rw [rpow_square L (-b) hL.le]
  calc
    L * rp L (2 * -b) = rp L 1 * rp L (2 * -b) := by simp [rp]
    _ = rp L (1 - 2*b) := by
      change L ^ (1 : ℝ) * L ^ (2 * -b) = L ^ (1 - 2*b)
      rw [← Real.rpow_add hL]
      ring_nf

theorem offDiagonalPower (L b k : ℝ) (hL : 0 < L) :
    rp L (k/2) * (rp L (-b))⁻¹ * L⁻¹ = rp L (b + k/2 - 1) := by
  change L ^ (k/2) * (L ^ (-b))⁻¹ * L⁻¹ = L ^ (b+k/2-1)
  have h : L⁻¹ = L ^ (-1 : ℝ) := by rw [Real.rpow_neg hL.le, Real.rpow_one]
  rw [← Real.rpow_neg hL.le, h, ← Real.rpow_add hL, ← Real.rpow_add hL]
  congr 1
  ring

theorem averagedDiagonalPower (L b : ℝ) (hL : 1 < L) (hb : b < 1) :
    L * (rp L (-b))^2 + rp L (-b) ≤ 2 * rp L (1 - 2*b) := by
  have hh : rp L (-b) ≤ rp L (1-2*b) :=
    Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)
  rw [heightPower L b (by linarith)]
  linarith

theorem zeroHeightExponent (A : ℝ) (hA : 4 < A) : 2 - A/2 < 0 := by
  linarith

theorem zeroHeightPower (q L A : ℝ) (hq : 0 < q) (hL : 0 < L) :
    L^2 * Real.sqrt ((q * rp L (-A))/q) = rp L (2 - A/2) := by
  have hc : q * rp L (-A) / q = rp L (-A) := by field_simp
  rw [hc, Real.sqrt_eq_rpow]
  change L^2 * (L ^ (-A)) ^ (1/2 : ℝ) = L ^ (2 - A/2)
  rw [← Real.rpow_mul hL.le, ← Real.rpow_two L, ← Real.rpow_add hL]
  congr 1
  ring

theorem fixedShiftPowers (η δ : ℝ) (hη : 0 < η ∧ η < 1/2) :
    -(1/2 : ℝ) + (1+δ)*(1/2-η) = -η + δ*(1/2-η) ∧
    -η*(1+δ) = -η - η*δ ∧
    (-η + δ*(1/2-η) < 0 ↔ δ < 2*η/(1-2*η)) ∧
    (-η - η*δ = -η + δ*(1/2-η) ↔ δ = 0) := by
  have hh : 0 < (1 - 2*η) := by linarith [hη.2]
  refine ⟨by ring, by ring, ?_, ?_⟩
  · rw [lt_div_iff₀ hh]
    constructor <;> intro h <;> nlinarith
  · constructor <;> intro h
    · nlinarith
    · simp [h]

theorem positiveShiftSaving (η δ : ℝ) (hη : 0 < η ∧ η < 1/2)
    (hδ : 0 ≤ δ ∧ δ < 2*η/(1-2*η)) :
    ∃ ε : ℝ, 0 < ε ∧
      -η*(1+δ)+ε < 0 ∧ -η+δ*(1/2-η)+ε < 0 ∧ -η+ε < 0 := by
  have h₁ : 0 < η*(1+δ) := mul_pos hη.1 (by linarith [hδ.1])
  have h₂ : 0 < η-δ*(1/2-η) := by
    have h := (fixedShiftPowers η δ hη).2.2.1.mpr hδ.2
    linarith
  let e := min (η*(1+δ)) (min (η-δ*(1/2-η)) η)
  have he : 0 < e := lt_min h₁ (lt_min h₂ hη.1)
  have h1 : e ≤ η*(1+δ) := min_le_left _ _
  have h2 : e ≤ η-δ*(1/2-η) := le_trans (min_le_right _ _) (min_le_left _ _)
  have h3 : e ≤ η := le_trans (min_le_right _ _) (min_le_right _ _)
  exact ⟨e/2, by linarith, by linarith, by linarith, by linarith⟩

theorem shiuPartitionExponents :
    ((9/10 : ℝ)+1+1/100)/2-1 = -9/200 ∧
    (1+(3/5 : ℝ))/2-1 = -1/5 ∧
    (9/10 : ℝ)+1/5 = 11/10 ∧
    1 < (11/10 : ℝ)*(19/20) ∧
    (3/5 : ℝ)-1/5 = 2/5 := by
  norm_num

theorem shortMSupportRatio (q M N m : ℝ) (hq : 1 ≤ q)
    (hM : M < rp q (1/5)) (hMN : rp q (3/5) < M*N)
    (hMp : 0 < M) (hm : 0 < m ∧ m ≤ 2*M) :
    rp q (2/5) < N ∧ rp q (1/5) / 2 < N/m := by
  have hN : 0 < N := by
    have h := lt_trans (Real.rpow_pos_of_pos (by linarith : 0 < q) (3/5)) hMN
    exact pos_of_mul_pos_right h hMp.le
  have hx : rp q (1/5) * rp q (2/5) = rp q (3/5) := by
    change q ^ (1/5 : ℝ) * q ^ (2/5 : ℝ) = q ^ (3/5 : ℝ)
    rw [← Real.rpow_add (by linarith : 0 < q)]
    norm_num
  have hy : rp q (1/5) * rp q (1/5) = rp q (2/5) := by
    change q ^ (1/5 : ℝ) * q ^ (1/5 : ℝ) = q ^ (2/5 : ℝ)
    rw [← Real.rpow_add (by linarith : 0 < q)]
    norm_num
  have ha : 0 < rp q (1/5) := Real.rpow_pos_of_pos (by linarith) _
  have hb : rp q (2/5) < N := by
    apply lt_of_mul_lt_mul_left _ ha.le
    rw [hx]
    exact hMN.trans (mul_lt_mul_of_pos_right hM hN)
  refine ⟨hb, (lt_div_iff₀ hm.1).2 ?_⟩
  have hle := mul_le_mul_of_nonneg_left hm.2 (show 0 ≤ rp q (1/5) / 2 by positivity)
  have hlt := mul_lt_mul_of_pos_left hM ha
  nlinarith

def CutoffPowers (k δ J K A₀ B₀ t : ℝ) : Prop :=
  1/2 < A₀ ∧ 1 < B₀ ∧ 0 < t ∧
  2-K/2 < -J ∧ 2+k/2-K/2 < -J ∧
  2+k/2-K*(A₀-1/2) < -J ∧ 2+k/2-δ*B₀ < -J ∧
  2*K-2*t < -J ∧ 3*K/2-t < -J

theorem existsCutoffPowers (k δ J : ℝ) (hk : 0 ≤ k) (hδ : 0 < δ) (hJ : 0 < J) :
    ∃ K A₀ B₀ t : ℝ, 0 < K ∧ CutoffPowers k δ J K A₀ B₀ t := by
  let K := 2*(3+k+J)
  let B₀ := 1+(3+k+J)/δ
  have hB : 1 < B₀ := by
    change 1 < 1 + (3 + k + J)/δ
    linarith [div_pos (by linarith : 0 < 3+k+J) hδ]
  have hBmul : δ*B₀ = δ + (3+k+J) := by
    dsimp [B₀]
    field_simp
  exact ⟨K, 2, B₀, 2*K+J+1, by dsimp [K]; positivity, by
    dsimp only [CutoffPowers, K] at *
    refine ⟨by norm_num, hB, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩⟩

def SieveMargins (κ C C₀ Cprime ρ β : ℝ) : Prop :=
  0 < ρ ∧ 0 < β ∧ β < 1/2 ∧
  2*ρ < 1/2 ∧ 2*ρ*(C+1) < κ/2 ∧
  β*(C₀+1) < κ/2 ∧ Cprime*β ≤ ρ/2

theorem existsSieveMargins (κ C C₀ Cprime : ℝ)
    (hκ : 0 < κ) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hp : 0 ≤ Cprime) :
    ∃ ρ β : ℝ, SieveMargins κ C C₀ Cprime ρ β := by
  let ρ := min (1/8) (κ/(8*(C+1)))
  let β := min (1/4) (min (κ/(4*(C₀+1))) (ρ/(2*(Cprime+1))))
  have hρ : 0 < ρ := lt_min (by norm_num) (div_pos hκ (by positivity))
  have hβ : 0 < β :=
    lt_min (by norm_num) (lt_min (div_pos hκ (by positivity)) (div_pos hρ (by positivity)))
  have hρ₁ : ρ ≤ 1/8 := min_le_left _ _
  have hρ₂ : ρ * (8*(C+1)) ≤ κ :=
    (le_div_iff₀ (by positivity)).mp (show ρ ≤ κ/(8*(C+1)) from min_le_right _ _)
  have hβ₁ : β ≤ 1/4 := min_le_left _ _
  have hβ₂ : β * (4*(C₀+1)) ≤ κ :=
    (le_div_iff₀ (by positivity)).mp <| le_trans (min_le_right _ _) (min_le_left _ _)
  have hβ₃ : β * (2*(Cprime+1)) ≤ ρ :=
    (le_div_iff₀ (by positivity)).mp <| le_trans (min_le_right _ _) (min_le_right _ _)
  exact ⟨ρ, β, hρ, hβ, by linarith, by linarith, by nlinarith,
    by nlinarith, by nlinarith⟩

theorem sharpSamplingMargin (σ c ν : ℝ) (hσ : 0 < σ) (hc : 1 ≤ c)
    (hν : ν < σ/(2*(1+c+σ))) :
    -σ + ν*(c+σ) < -σ/2 := by
  have h := (lt_div_iff₀ (show 0 < 2*(1+c+σ) by linarith)).mp hν
  by_cases hn : 0 ≤ ν
  · nlinarith
  · have hh : ν*(c+σ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) (by linarith)
    linarith

theorem multiperiodTail (q D z L K t J : ℝ)
    (hD : 0 < D) (hz : 0 ≤ z) (hL : 1 < L) (hK : 0 ≤ K)
    (hqD : q ≤ D * rp L K) (hzK : z ≤ rp L K)
    (h₁ : 2*K-2*t ≤ -J) (h₂ : 3*K/2-t ≤ -J) :
    (q+D)*(z/(rp L t)^2 + Real.sqrt z/(rp L t)) ≤ 4*D*rp L (-J) := by
  have hLp : 0 < L := by linarith
  have ht : 0 < rp L t := Real.rpow_pos_of_pos hLp t
  have hK₁ : 1 ≤ rp L K := by
    change 1 ≤ L ^ K
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hL.le hK
  have hQD : q+D ≤ 2*D*rp L K := by nlinarith
  have hs : Real.sqrt z ≤ rp L (K/2) := by
    have hh := Real.sqrt_le_sqrt hzK
    change Real.sqrt z ≤ Real.sqrt (L ^ K) at hh
    rw [Real.sqrt_eq_rpow (L ^ K), ← Real.rpow_mul hLp.le] at hh
    change Real.sqrt z ≤ L ^ (K/2)
    rw [show K/2 = K*(1/2) by ring]
    exact hh
  have hp₁ : rp L K * (rp L K/(rp L t)^2) = rp L (2*K-2*t) := by
    rw [rpow_square L t hLp.le]
    change L ^ K * (L ^ K / L ^ (2*t)) = L ^ (2*K-2*t)
    rw [div_eq_mul_inv, ← mul_assoc, ← Real.rpow_neg hLp.le,
      ← Real.rpow_add hLp, ← Real.rpow_add hLp]
    congr 1
    ring
  have hp₂ : rp L K * (rp L (K/2)/rp L t) = rp L (3*K/2-t) := by
    change L ^ K * (L ^ (K/2) / L ^ t) = L ^ (3*K/2-t)
    rw [div_eq_mul_inv, ← mul_assoc, ← Real.rpow_neg hLp.le,
      ← Real.rpow_add hLp, ← Real.rpow_add hLp]
    congr 1
    ring
  calc
    _ ≤ (2*D*rp L K)*(rp L K/(rp L t)^2 + rp L (K/2)/rp L t) :=
      mul_le_mul hQD (add_le_add (div_le_div_of_nonneg_right hzK (by positivity))
        (div_le_div_of_nonneg_right hs ht.le)) (by positivity) (by positivity)
    _ = 2*D*(rp L (2*K-2*t) + rp L (3*K/2-t)) := by
      rw [mul_assoc, mul_add, hp₁, hp₂]
    _ ≤ _ := by
      have ha := Real.rpow_le_rpow_of_exponent_le hL.le h₁
      have hb := Real.rpow_le_rpow_of_exponent_le hL.le h₂
      change rp L (2*K-2*t) ≤ rp L (-J) at ha
      change rp L (3*K/2-t) ≤ rp L (-J) at hb
      nlinarith

theorem primitiveParityOrthogonality (q : ℕ) (hq : OddPrime q)
    (j : Fin 2) (u v : (ZMod q)ˣ) :
    (2 : ℂ) / ((q-1 : ℕ) : ℂ) *
      (∑ χ ∈ DirichletRatios.primitiveParity q j,
        χ (u : ZMod q) * star (χ (v : ZMod q))) =
      (if (u : ZMod q) = (v : ZMod q) then 1 else 0) +
      (-1 : ℂ)^j.val * (if (u : ZMod q) = -(v : ZMod q) then 1 else 0) -
      (2 : ℂ)*(if j = 0 then 1 else 0) / ((q-1 : ℕ) : ℂ) := by
  have h0 : ((q-1 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (show q-1 ≠ 0 by have := hq.1.two_le; omega)
  rw [DirichletRatios.parity_orthogonality q hq.1 (Nat.odd_iff.mpr hq.2) j u v]
  field_simp

theorem primitiveParityCard (q : ℕ) (hq : OddPrime q) :
    (DirichletRatios.primitiveParity q 0).card = (q-3)/2 ∧
    (DirichletRatios.primitiveParity q 1).card = (q-1)/2 := by
  have h := DirichletRatios.parity_count q hq.1 (Nat.odd_iff.mpr hq.2)
  exact ⟨h.1, h.2.1⟩

theorem evenPrimitiveEmptyThree : DirichletRatios.primitiveParity 3 0 = ∅ :=
  DirichletRatios.even_primitive_empty_three

theorem rootNumberProduct (q : ℕ) (j : Fin 2) (χ : DirichletCharacter ℂ q)
    (hχ : χ (-1 : ZMod q) = (-1 : ℂ)^j.val) :
    Complex.I ^ (-(2 : ℤ) * (j.val : ℤ)) * χ (-1 : ZMod q) = 1 := by
  rw [hχ]
  fin_cases j <;> norm_num [Complex.I_sq, zpow_neg]

open Polynomial in
theorem diagonalDoublePoleCoeff (A c L B₀ B₁ : ℂ) :
    (((C A + C (2*c)*X)*(1 + C L*X)*(C B₀ + C B₁*X)) :
      Polynomial ℂ).coeff 1 = A*B₁ + (A*L+2*c)*B₀ := by
  simp [Polynomial.mul_coeff_one, Polynomial.coeff_C,
    Polynomial.coeff_X, Polynomial.coeff_one]

open Polynomial in
noncomputable def coalescedPolynomial (A c x₁ B₀ B₁ : ℂ) : Polynomial ℂ :=
  (C A + C c*X)*(C B₀ + C B₁*X) + (C (-A)+C c*X)*(1+C x₁*X)*C B₀

open Polynomial in
theorem coalescedPoleCoeff (A c x₁ B₀ B₁ : ℂ) :
    (coalescedPolynomial A c x₁ B₀ B₁).coeff 0 = 0 ∧
    (coalescedPolynomial A c x₁ B₀ B₁).coeff 1 = A*(B₁-x₁*B₀)+2*c*B₀ := by
  constructor <;> simp [coalescedPolynomial, Polynomial.mul_coeff_one,
    Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_one]
  ring

theorem fixedShiftPolePair (a c f g : ℂ) (h : f = g) :
    let v := (1-a-c)/2
    1-c-v = a+v ∧ 1-a-v = c+v ∧ 1-a-c-v = v ∧ f/v+g/(-v) = 0 := by
  have H := DirichletRatios.reflected_pole_arguments a c
  exact ⟨H.1, H.2.1, H.2.2, DirichletRatios.pole_residue_sum _ _ _ h⟩

theorem reciprocalZetaNormalized (q : ℕ) (hq : q.Prime) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 1 ∧ B 1 = 0 ∧
      (1-(q : ℂ)⁻¹)*deriv B 1 = 1 ∧ ∃ r : ℝ, 0 < r ∧
        ∀ s ∈ Metric.ball (1 : ℂ) r, s ≠ 1 → B s = (DirichletRatios.zetaAway q s)⁻¹ := by
  obtain ⟨B, ha, hz, hd, hr⟩ := DirichletRatios.reciprocal_zeta_at_one q hq
  refine ⟨B, ha, hz, ?_, hr⟩
  rw [hd.deriv, mul_inv_cancel₀]
  have hq1 : (q : ℂ) ≠ 1 := by exact_mod_cast hq.ne_one
  exact sub_ne_zero.mpr fun h => hq1 (inv_eq_one.mp h.symm)

noncomputable def diagonalLinear (L : ℝ) (c : ℝ → ℂ) (t : ℝ) : ℂ :=
  -Complex.I * (t : ℂ) * ((L : ℂ) + c t)

theorem diagonalEvenWeightPair (w c : ℝ → ℂ) (L : ℝ)
    (hw : Function.Even w) (hc : Function.Even c) (t : ℝ) :
    w t * diagonalLinear L c t + w (-t) * diagonalLinear L c (-t) = 0 := by
  rw [hw t]
  simp only [diagonalLinear, hc t, Complex.ofReal_neg]
  ring

theorem diagonalEvenWeightIntegral (w c : ℝ → ℂ) (L : ℝ)
    (hw : Function.Even w) (hc : Function.Even c) :
    (∫ t : ℝ, w t * diagonalLinear L c t) = 0 := by
  let f : ℝ → ℂ := fun t => w t * diagonalLinear L c t
  have hf : (fun t => f (-t)) = fun t => -f t := by
    funext t
    have hpair := diagonalEvenWeightPair w c L hw hc t
    change f t + f (-t) = 0 at hpair
    exact eq_neg_of_add_eq_zero_right hpair
  have h := integral_neg_eq_self f volume
  rw [hf, integral_neg] at h
  change (∫ t, f t) = 0
  linear_combination -h/2

section RectangularArithmetic

open Matrix

structure RealInterval where
  lo : ℝ
  hi : ℝ
  leftClosed : Bool
  rightClosed : Bool
  ordered : lo ≤ hi

def RealInterval.Mem (I : RealInterval) (x : ℝ) : Prop :=
  (if I.leftClosed then I.lo ≤ x else I.lo < x) ∧
  (if I.rightClosed then x ≤ I.hi else x < I.hi)

def RealInterval.length (I : RealInterval) : ℝ := I.hi - I.lo

noncomputable def hardSupport (X : ℝ) : Finset ℕ :=
  Finset.Icc 1 ⌊X⌋₊

noncomputable def RealInterval.points (I : RealInterval) : Finset ℕ := by
  classical
  exact (hardSupport I.hi).filter fun d => I.Mem (d : ℝ)

noncomputable def dyadicSupport (D X : ℝ) : Finset ℕ :=
  (hardSupport X).filter fun d => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D

theorem hardSupport_mem (X : ℝ) (d : ℕ) :
    d ∈ hardSupport X ↔ 1 ≤ d ∧ (d : ℝ) ≤ X := by
  rw [hardSupport, Finset.mem_Icc]
  constructor
  · rintro ⟨hd, hx⟩
    exact ⟨hd, (Nat.le_floor_iff' (by omega : d ≠ 0)).1 hx⟩
  · rintro ⟨hd, hx⟩
    exact ⟨hd, Nat.le_floor hx⟩

theorem RealInterval.mem_bounds (I : RealInterval) {x : ℝ} (hx : I.Mem x) :
    I.lo ≤ x ∧ x ≤ I.hi := by
  obtain ⟨hl, hr⟩ := hx
  constructor
  · split at hl <;> linarith
  · split at hr <;> linarith

theorem RealInterval.mem_between (I : RealInterval) {x y z : ℝ}
    (hx : I.Mem x) (hz : I.Mem z) (hxy : x ≤ y) (hyz : y ≤ z) : I.Mem y := by
  unfold RealInterval.Mem at *
  constructor
  · split at * <;> grind
  · split at * <;> grind

theorem interval_points_mem (I : RealInterval) (d : ℕ) :
    d ∈ I.points ↔ 1 ≤ d ∧ I.Mem (d : ℝ) := by
  classical
  rw [RealInterval.points, Finset.mem_filter, hardSupport_mem]
  exact ⟨fun ⟨⟨hd, _⟩, h⟩ => ⟨hd, h⟩,
    fun ⟨hd, h⟩ => ⟨⟨hd, (I.mem_bounds h).2⟩, h⟩⟩

theorem dyadicSupport_mem (D X : ℝ) (d : ℕ) :
    d ∈ dyadicSupport D X ↔ 1 ≤ d ∧ D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ (d : ℝ) ≤ X := by
  rw [dyadicSupport, Finset.mem_filter, hardSupport_mem]
  tauto

def run (a S : ℕ) : Finset ℕ := (Finset.range S).image fun j => a + j

theorem mem_run {a S d : ℕ} : d ∈ run a S ↔ a ≤ d ∧ d < a + S := by
  simp only [run, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · rintro ⟨ha, hs⟩
    exact ⟨d - a, by omega, by omega⟩

theorem card_run (a S : ℕ) : (run a S).card = S := by
  have h : run a S = Finset.Ico a (a + S) := by
    ext d
    rw [mem_run, Finset.mem_Ico]
  simp [h]

private theorem run_of_convex_subset (I : RealInterval) (s : Finset ℕ)
    (hs : s ⊆ I.points)
    (hconv : ∀ x y z : ℕ, x ∈ s → z ∈ s → x ≤ y → y ≤ z → y ∈ s) :
    ∃ a S : ℕ, 1 ≤ a ∧ (S : ℝ) ≤ I.length + 1 ∧ s = run a S := by
  classical
  by_cases hn : s.Nonempty
  · let a := s.min' hn
    let c := s.max' hn
    have ha : a ∈ s := Finset.min'_mem s hn
    have hc : c ∈ s := Finset.max'_mem s hn
    have hac : a ≤ c := Finset.min'_le s c hc
    obtain ⟨ha1, hIa⟩ := (interval_points_mem I a).1 (hs ha)
    obtain ⟨_, hIc⟩ := (interval_points_mem I c).1 (hs hc)
    refine ⟨a, c + 1 - a, ha1, ?_, ?_⟩
    · have hcast : ((c + 1 - a : ℕ) : ℝ) = (c : ℝ) + 1 - (a : ℝ) := by
        rw [Nat.cast_sub (by omega : a ≤ c + 1), Nat.cast_add, Nat.cast_one]
      rw [hcast, RealInterval.length]
      linarith [(I.mem_bounds hIa).1, (I.mem_bounds hIc).2]
    · ext d
      rw [mem_run]
      constructor
      · intro hd
        have hdc := Finset.le_max' s d hd
        exact ⟨Finset.min'_le s d hd, by omega⟩
      · rintro ⟨had, hdc⟩
        exact hconv a d c ha hc had (by omega)
  · refine ⟨1, 0, by norm_num, ?_, ?_⟩
    · simp only [Nat.cast_zero, RealInterval.length]
      linarith [I.ordered]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn, run]

theorem interval_points_run (I : RealInterval) :
    ∃ a S : ℕ, 1 ≤ a ∧ (S : ℝ) ≤ I.length + 1 ∧ I.points = run a S := by
  apply run_of_convex_subset I I.points (Finset.Subset.refl _)
  intro x y z hx hz hxy hyz
  obtain ⟨hx1, hxI⟩ := (interval_points_mem I x).1 hx
  have hzI := ((interval_points_mem I z).1 hz).2
  exact (interval_points_mem I y).2 ⟨by omega,
    I.mem_between hxI hzI (by exact_mod_cast hxy) (by exact_mod_cast hyz)⟩

theorem RealInterval.points_card_le (I : RealInterval) : (I.points.card : ℝ) ≤ I.length + 1 := by
  obtain ⟨a, S, _, hS, h⟩ := interval_points_run I
  simpa [h, card_run] using hS

theorem RealInterval.length_sub_one_le_points_card (I : RealInterval) (hlo : 0 ≤ I.lo) :
    I.length - 1 ≤ (I.points.card : ℝ) := by
  let a := ⌊I.lo⌋₊ + 1
  let b := ⌈I.hi⌉₊
  have hsubset : Finset.Ico a b ⊆ I.points := by
    intro d hd
    obtain ⟨hda, hdb⟩ := Finset.mem_Ico.1 hd
    have hd1 : 1 ≤ d := by dsimp [a] at hda; omega
    have hleft : I.lo < (d : ℝ) :=
      (Nat.floor_lt' (by omega : d ≠ 0)).1 (by dsimp [a] at hda; omega)
    have hright : (d : ℝ) < I.hi := Nat.lt_ceil.1 hdb
    apply (interval_points_mem I d).2
    refine ⟨hd1, ?_⟩
    unfold RealInterval.Mem
    constructor
    · split
      · exact hleft.le
      · exact hleft
    · split
      · exact hright.le
      · exact hright
  have hcard := Finset.card_le_card hsubset
  rw [Nat.card_Ico] at hcard
  have hcast : ((b : ℝ) - (a : ℝ)) ≤ (I.points.card : ℝ) := by
    by_cases hab : a ≤ b
    · rw [← Nat.cast_sub hab]
      exact_mod_cast hcard
    · have hba : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast (le_of_not_ge hab)
      linarith [Nat.cast_nonneg (α := ℝ) I.points.card]
  have ha : (a : ℝ) ≤ I.lo + 1 := by
    dsimp [a]
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hlo]
  have hb : I.hi ≤ (b : ℝ) := Nat.le_ceil I.hi
  unfold RealInterval.length
  linarith

theorem RealInterval.points_card_discrepancy (I : RealInterval) (hlo : 0 ≤ I.lo) :
    |(I.points.card : ℝ) - I.length| ≤ 1 := by
  apply abs_le.2
  constructor
  · linarith [I.length_sub_one_le_points_card hlo]
  · linarith [I.points_card_le]

theorem window_run (I : RealInterval) (D X : ℝ) :
    ∃ a S : ℕ, 1 ≤ a ∧ (S : ℝ) ≤ I.length + 1 ∧
      I.points ∩ dyadicSupport D X = run a S := by
  have hs : I.points ∩ dyadicSupport D X ⊆ I.points :=
    fun _ hd => (Finset.mem_inter.1 hd).1
  apply run_of_convex_subset I _ hs
  intro x y z hx hz hxy hyz
  obtain ⟨hxI, hxD⟩ := Finset.mem_inter.1 hx
  obtain ⟨hzI, hzD⟩ := Finset.mem_inter.1 hz
  obtain ⟨hx1, hxI⟩ := (interval_points_mem I x).1 hxI
  have hzI := ((interval_points_mem I z).1 hzI).2
  obtain ⟨_, hDx, _, _⟩ := (dyadicSupport_mem D X x).1 hxD
  obtain ⟨_, _, hzD, hzX⟩ := (dyadicSupport_mem D X z).1 hzD
  have hxyR : (x : ℝ) ≤ y := by exact_mod_cast hxy
  have hyzR : (y : ℝ) ≤ z := by exact_mod_cast hyz
  exact Finset.mem_inter.2
    ⟨(interval_points_mem I y).2 ⟨by omega, I.mem_between hxI hzI hxyR hyzR⟩,
      (dyadicSupport_mem D X y).2 ⟨by omega, hDx.trans hxyR, hyzR.trans_lt hzD, hyzR.trans hzX⟩⟩

def segmentCount (S q : ℕ) : ℕ := (S + q - 1) / q

def segment (a S q j : ℕ) : Finset ℕ :=
  run (a + j * q) (min q (S - j * q))

private theorem mem_segmentIndex {S q j : ℕ} (hq : 0 < q) :
    j < segmentCount S q ↔ j * q < S := by
  change j < (S + q - 1) / q ↔ _
  rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hq, Nat.succ_mul]
  omega

private theorem mem_segment {a S q j d : ℕ} :
    d ∈ segment a S q j ↔
      a + j * q ≤ d ∧ d < a + j * q + q ∧ d < a + S := by
  rw [segment, mem_run]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hm₁ := min_le_left q (S - j * q)
    have hm₂ := min_le_right q (S - j * q)
    omega
  · rintro ⟨hlo, hq, hS⟩
    refine ⟨hlo, ?_⟩
    rcases le_total q (S - j * q) with h | h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]
      omega

private theorem run_residue_unique {a S q x y : ℕ} (hle : S ≤ q)
    (hx : x ∈ run a S) (hy : y ∈ run a S) (heq : (x : ZMod q) = (y : ZMod q)) : x = y := by
  obtain ⟨hax, hxS⟩ := mem_run.1 hx
  obtain ⟨hay, hyS⟩ := mem_run.1 hy
  have hdiff : ((x - a : ℕ) : ZMod q) = ((y - a : ℕ) : ZMod q) := by
    rw [Nat.cast_sub hax, Nat.cast_sub hay, heq]
  have h := (ZMod.natCast_eq_natCast_iff' (x - a) (y - a) q).1 hdiff
  rw [Nat.mod_eq_of_lt (by omega : x - a < q), Nat.mod_eq_of_lt (by omega : y - a < q)] at h
  omega

theorem splitRun (a S q : ℕ) (hq : 0 < q) :
    let B := segmentCount S q
    run a S = (Finset.range B).biUnion (segment a S q) ∧
    (∀ i j : ℕ, i < B → j < B → i ≠ j → Disjoint (segment a S q i) (segment a S q j)) ∧
    (∀ j : ℕ, j < B → 1 ≤ (segment a S q j).card ∧ (segment a S q j).card ≤ q ∧
      ∀ r : ZMod q, ((segment a S q j).filter (fun d : ℕ => (d : ZMod q) = r)).card ≤ 1) ∧
    (B : ℝ) ≤ 1 + (S : ℝ) / q := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext d
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_run, mem_segment]
    constructor
    · rintro ⟨had, hdS⟩
      have hdiv := Nat.div_mul_le_self (d - a) q
      have hnext := Nat.lt_div_mul_add (a := d - a) hq
      refine ⟨(d - a) / q, mem_segmentIndex hq |>.2 (by omega), by omega, by omega, hdS⟩
    · rintro ⟨j, -, hlo, -, hhi⟩
      omega
  · intro i j _ _ hne
    rw [Finset.disjoint_left]
    intro d hdi hdj
    obtain ⟨hilo, hihi, _⟩ := mem_segment.1 hdi
    obtain ⟨hjlo, hjhi, _⟩ := mem_segment.1 hdj
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hh := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hij)
      rw [Nat.succ_mul] at hh
      omega
    · have hh := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hji)
      rw [Nat.succ_mul] at hh
      omega
  · intro j hj
    have hjs := (mem_segmentIndex hq).1 hj
    refine ⟨?_, ?_, ?_⟩
    · simpa [segment, card_run] using (show 1 ≤ min q (S - j * q) by omega)
    · simp [segment, card_run]
    · intro r
      apply Finset.card_le_one_iff.2
      intro x y hx hy
      obtain ⟨hx, hxr⟩ := Finset.mem_filter.1 hx
      obtain ⟨hy, hyr⟩ := Finset.mem_filter.1 hy
      exact run_residue_unique (min_le_left _ _) hx hy (hxr.trans hyr.symm)
  · have hB := Nat.div_mul_le_self (S + q - 1) q
    change segmentCount S q * q ≤ S + q - 1 at hB
    have hn : segmentCount S q * q ≤ S + q := by omega
    have hR : (segmentCount S q : ℝ) * q ≤ (S : ℝ) + q := by exact_mod_cast hn
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    rw [show (1 : ℝ) + (S : ℝ) / q = ((S : ℝ) + q) / q by
      field_simp [hqR.ne']; ring]
    exact (le_div_iff₀ hqR).2 hR

theorem runResidueBound (a S q : ℕ) (hq : 0 < q) (r : ZMod q) :
    ((run a S).filter (fun d : ℕ => (d : ZMod q) = r)).card ≤ segmentCount S q := by
  classical
  obtain ⟨hsplit, -, hcards, -⟩ := splitRun a S q hq
  rw [hsplit, Finset.filter_biUnion]
  calc
    _ ≤ ∑ j ∈ Finset.range (segmentCount S q),
          ((segment a S q j).filter (fun d : ℕ => (d : ZMod q) = r)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range (segmentCount S q), 1 := by
      exact Finset.sum_le_sum fun j hj => (hcards j (Finset.mem_range.1 hj)).2.2 r
    _ = segmentCount S q := by simp

theorem divisibleSubrun (a S h : ℕ) (hh : 0 < h) :
    let k0 := (a + h - 1) / h
    let L := if S = 0 then 0 else (a + S - 1) / h + 1 - k0
    ((run a S).filter fun d => h ∣ d) =
      (Finset.range L).image (fun j => h * (k0 + j)) ∧ h * L ≤ S + h := by
  classical
  by_cases hS : S = 0
  · simp [hS, run]
  let k0 := segmentCount a h
  let k1 := (a + S - 1) / h
  let L := k1 + 1 - k0
  simp only [ite_eq_right hS]
  change ((run a S).filter fun d => h ∣ d) =
    (Finset.range L).image (fun j => h * (k0 + j)) ∧ h * L ≤ S + h
  have hlo (k : ℕ) : k0 ≤ k ↔ a ≤ k * h := by
    calc
      k0 ≤ k ↔ ¬k < k0 := not_lt.symm
      _ ↔ ¬k * h < a := not_congr (mem_segmentIndex hh)
      _ ↔ a ≤ k * h := not_lt
  have hhi (k : ℕ) : k ≤ k1 ↔ k * h < a + S := by
    change k ≤ (a + S - 1) / h ↔ _
    rw [Nat.le_div_iff_mul_le hh]
    omega
  refine ⟨?_, ?_⟩
  · ext d
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, mem_run]
    constructor
    · rintro ⟨⟨hdlo, hdhi⟩, k, rfl⟩
      rw [mul_comm h k] at hdlo hdhi
      have hklo := (hlo k).2 hdlo
      have hkhi := (hhi k).2 hdhi
      refine ⟨k - k0, ?_, ?_⟩
      · dsimp [L]
        omega
      · rw [show k0 + (k - k0) = k by omega]
    · rintro ⟨j, hj, rfl⟩
      have hklo : k0 ≤ k0 + j := by omega
      have hkhi : k0 + j ≤ k1 := by
        dsimp [L] at hj
        omega
      refine ⟨⟨?_, ?_⟩, dvd_mul_right h (k0 + j)⟩
      · simpa [mul_comm] using (hlo (k0 + j)).1 hklo
      · simpa [mul_comm] using (hhi (k0 + j)).1 hkhi
  · by_cases hk : k0 ≤ k1
    · have hs : k0 + L = k1 + 1 := by
        dsimp [L]
        omega
      have hm := congrArg (fun k : ℕ => h * k) hs
      simp only [Nat.mul_add, Nat.mul_one] at hm
      have hza := (hlo k0).1 (le_refl k0)
      have hzb := (hhi k1).1 (le_refl k1)
      rw [mul_comm k0 h] at hza
      rw [mul_comm k1 h] at hzb
      omega
    · have : L = 0 := by
        dsimp [L]
        omega
      simp [this]

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

noncomputable def balance (M N : ℝ) : Mat2 :=
  !![Real.sqrt (N / M), 0; 0, Real.sqrt (M / N)]

noncomputable def a (v : ℝ) : Mat2 :=
  !![Real.sqrt v, 0; 0, (Real.sqrt v)⁻¹]

def u (x : ℝ) : Mat2 := !![1, x; 0, 1]

noncomputable def g (d q : ℝ) : Mat2 :=
  !![(Real.sqrt q)⁻¹, 0; d * (Real.sqrt q)⁻¹, Real.sqrt q]

def J0 : Mat2 := !![0, 1; 1, 0]

theorem balanceRectDet (M N : ℝ) (hM : 0 < M) (hN : 0 < N) :
    (balance M N).det = 1 := by
  simp only [balance, Matrix.det_fin_two_of, mul_zero, sub_zero,
    Real.sqrt_div hN.le, Real.sqrt_div hM.le]
  field_simp [(Real.sqrt_pos.2 hM).ne', (Real.sqrt_pos.2 hN).ne']

theorem balanceRectScale (q M N m n : ℝ) (hq : 0 < q) (hM : 0 < M) (hN : 0 < N) :
    balance M N *ᵥ ((Real.sqrt q)⁻¹ • ![m, n]) =
      Real.sqrt (M * N / q) • ![m / M, n / N] := by
  have hqS := (Real.sqrt_pos.2 hq).ne'
  have hMS := (Real.sqrt_pos.2 hM).ne'
  have hNS := (Real.sqrt_pos.2 hN).ne'
  have hM2 := Real.sq_sqrt hM.le
  have hN2 := Real.sq_sqrt hN.le
  rw [Real.sqrt_div (mul_nonneg hM.le hN.le), Real.sqrt_mul hM.le]
  funext i
  simp only [Matrix.mulVec, Matrix.vec2_dotProduct, balance, Real.sqrt_div hM.le,
    Real.sqrt_div hN.le]
  fin_cases i <;> simp <;>
    field_simp [hqS, hMS, hNS, hM.ne', hN.ne'] <;> grind

theorem orbitPeriodMultiple (q d c : ℝ) (hq : 0 < q) :
    g (d + q * c) q = g d q * !![1, 0; c, 1] := by
  have hqS := (Real.sqrt_pos.2 hq).ne'
  have hq2 := Real.sq_sqrt hq.le
  have h : (d + q * c) * (Real.sqrt q)⁻¹ =
      d * (Real.sqrt q)⁻¹ + Real.sqrt q * c := by
    field_simp [hqS]
    rw [hq2, mul_comm q c]
  simp [g, h]

theorem orbitPeriodMatrix (q d : ℝ) (hq : 0 < q) :
    g (d + q) q = g d q * !![1, 0; 1, 1] := by
  simpa only [mul_one] using orbitPeriodMultiple q d 1 hq

theorem orbitReduceResidue (q d : ℕ) (hq : 0 < q) :
    g (d : ℝ) (q : ℝ) =
      g (((d % q : ℕ) : ℝ)) (q : ℝ) * !![1, 0; ((d / q : ℕ) : ℝ), 1] := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hd : ((d % q : ℕ) : ℝ) + (q : ℝ) * ((d / q : ℕ) : ℝ) = (d : ℝ) := by
    exact_mod_cast Nat.mod_add_div d q
  calc
    g (d : ℝ) (q : ℝ) =
        g (((d % q : ℕ) : ℝ) + (q : ℝ) * ((d / q : ℕ) : ℝ)) (q : ℝ) :=
      congrArg (fun x : ℝ => g x (q : ℝ)) hd.symm
    _ = _ := orbitPeriodMultiple q ((d % q : ℕ) : ℝ) ((d / q : ℕ) : ℝ) hqR

theorem orbitConjugation (q d p : ℝ) (hq : 0 < q) (hp : 0 < p) :
    J0 * g d q * J0 = a q * u (d / q) ∧
      a (1 / p) * g d q * a p = g (p * d) q := by
  have hqS := (Real.sqrt_pos.2 hq).ne'
  have hpS := (Real.sqrt_pos.2 hp).ne'
  have hq2 := Real.sq_sqrt hq.le
  have hp2 := Real.sq_sqrt hp.le
  constructor
  · have h : d * (Real.sqrt q)⁻¹ = Real.sqrt q * (d / q) := by
      field_simp [hqS, hq.ne']
      rw [hq2]
    simp [J0, g, a, u, h]
  · have h : Real.sqrt (1 / p) = (Real.sqrt p)⁻¹ := by
      simp
    simp only [g, a, h, Matrix.mul_fin_two, inv_inv, mul_zero, zero_mul, add_zero, zero_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    all_goals field_simp [hpS, hqS]
    rw [hp2, mul_comm p d]

theorem reflectCongruence (q : ℕ) (d : (ZMod q)ˣ) (m n : ZMod q) :
    (-n = (d : ZMod q) * m) ↔ ((d : ZMod q) * m = -n) := eq_comm

private theorem a_mul_a (x y : ℝ) (hx : 0 < x) : a x * a y = a (x * y) := by
  simp [a, Real.sqrt_mul hx.le, mul_comm]

private theorem u_mul_a (x y : ℝ) (hy : 0 < y) : u x * a y = a y * u (x / y) := by
  have hyS := (Real.sqrt_pos.2 hy).ne'
  have hy2 := Real.sq_sqrt hy.le
  have h : x * (Real.sqrt y)⁻¹ = Real.sqrt y * (x / y) := by
      field_simp [hyS, hy.ne']
      rw [hy2]
  simp [a, u, h]

private theorem u_mul_u (x y : ℝ) : u x * u y = u (x + y) := by
  simp [u, add_comm]

theorem progressionMatrix (q h L k0 j : ℕ)
    (hq : 0 < q) (hh : 0 < h) (hL : 0 < L) (_hj : j < L) :
    a (h : ℝ) * a (L : ℝ) * u ((j : ℝ) / L) *
      a ((q : ℝ) / ((h * L : ℕ) : ℝ)) * u (((h * k0 : ℕ) : ℝ) / q) =
    a (q : ℝ) * u (((h * (k0 + j) : ℕ) : ℝ) / q) := by
  push_cast
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hp : 0 < (h : ℝ) * (L : ℝ) := mul_pos hhR hLR
  have hy : 0 < (q : ℝ) / ((h : ℝ) * (L : ℝ)) := div_pos hqR hp
  rw [a_mul_a _ _ hhR, mul_assoc (a _), u_mul_a _ _ hy,
    ← mul_assoc (a _) (a _), a_mul_a _ _ hp]
  rw [show (h : ℝ) * L * ((q : ℝ) / ((h : ℝ) * L)) = q by
    field_simp [(hp.ne')]]
  rw [mul_assoc, u_mul_u]
  have harg :
      (j : ℝ) / L / ((q : ℝ) / ((h : ℝ) * L)) + (h : ℝ) * k0 / q =
        (h : ℝ) * ((k0 : ℝ) + j) / q := by
    field_simp [hLR.ne', hqR.ne']
    ring
  rw [harg]

noncomputable def shortResidues (q : ℕ) [NeZero q] (B1 B2 : ℝ) :
    Finset ((ZMod q)ˣ) := by
  classical
  exact Finset.univ.filter fun d =>
    ∃ m n : ℤ, (m, n) ≠ (0, 0) ∧ |(m : ℝ)| ≤ B1 ∧ |(n : ℝ)| ≤ B2 ∧
      (n : ZMod q) = (d : ZMod q) * (m : ZMod q)

private def nonzeroBox (B : ℕ) : Finset ℤ :=
  (Finset.Icc (-(B : ℤ)) (B : ℤ)).erase 0

private theorem card_nonzeroBox (B : ℕ) : (nonzeroBox B).card = 2 * B := by
  unfold nonzeroBox
  rw [Finset.card_erase_of_mem, Int.card_Icc]
  · omega
  · simp

private theorem mem_nonzeroBox (m : ℤ) (B : ℝ) (hm : m ≠ 0) (hB : |(m : ℝ)| ≤ B) :
    m ∈ nonzeroBox ⌊B⌋₊ := by
  have ha : (m.natAbs : ℝ) ≤ B := by rwa [Nat.cast_natAbs, Int.cast_abs]
  have hf := Nat.le_floor ha
  have hi : |m| ≤ (⌊B⌋₊ : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hf
  exact Finset.mem_erase.2 ⟨hm, Finset.mem_Icc.2 (abs_le.1 hi)⟩

private theorem intCast_ne_zero_of_short {q : ℕ} [NeZero q] {m : ℤ}
    (hm : m ≠ 0) (hmq : |(m : ℝ)| < (q : ℝ)) : (m : ZMod q) ≠ 0 := by
  intro he
  have hd : (q : ℤ) ∣ m := (CharP.intCast_eq_zero_iff (ZMod q) q m).1 he
  have hd' : q ∣ m.natAbs := by simpa using (Int.natAbs_dvd_natAbs.2 hd)
  have hpos : 0 < m.natAbs := by omega
  have hlt : m.natAbs < q := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at hmq
    exact_mod_cast hmq
  exact hlt.not_ge (Nat.le_of_dvd hpos hd')

private theorem shortResidues_card (q : ℕ) (hq : q.Prime) [NeZero q] (B1 B2 : ℝ)
    (h1 : B1 < (q : ℝ)) (h2 : B2 < (q : ℝ)) :
    (shortResidues q B1 B2).card ≤ 4 * ⌊B1⌋₊ * ⌊B2⌋₊ := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  let s := shortResidues q B1 B2
  let t := (nonzeroBox ⌊B1⌋₊).product (nonzeroBox ⌊B2⌋₊)
  have hs (d : (ZMod q)ˣ) (hd : d ∈ s) :
      ∃ v : ℤ × ℤ, v ∈ t ∧ (v.1 : ZMod q) ≠ 0 ∧
        (v.2 : ZMod q) = (d : ZMod q) * (v.1 : ZMod q) := by
    change d ∈ shortResidues q B1 B2 at hd
    rw [shortResidues, Finset.mem_filter] at hd
    obtain ⟨_, m, n, hne, hm, hn, hcong⟩ := hd
    have hm0 : m ≠ 0 := by
      intro hm0
      subst m
      have hn0 : n ≠ 0 := by
        intro e
        apply hne
        simp [e]
      have hnz := intCast_ne_zero_of_short hn0 (hn.trans_lt h2)
      apply hnz
      simpa using hcong
    have hmz := intCast_ne_zero_of_short hm0 (hm.trans_lt h1)
    have hn0 : n ≠ 0 := by
      intro hn0
      subst n
      have hzero : (d : ZMod q) * (m : ZMod q) = 0 := by simpa using hcong.symm
      exact mul_ne_zero (Units.ne_zero d) hmz hzero
    exact ⟨(m, n), Finset.mem_product.2 ⟨mem_nonzeroBox m B1 hm0 hm,
      mem_nonzeroBox n B2 hn0 hn⟩, hmz, hcong⟩
  let f (d : (ZMod q)ˣ) := if hd : d ∈ s then (hs d hd).choose else (0, 0)
  have hf (d : (ZMod q)ˣ) (hd : d ∈ s) :
      f d ∈ t ∧ ((f d).1 : ZMod q) ≠ 0 ∧
        ((f d).2 : ZMod q) = (d : ZMod q) * ((f d).1 : ZMod q) := by
    simpa only [f, dite_eq_left hd] using (hs d hd).choose_spec
  have hc : s.card ≤ t.card := by
    apply Finset.card_le_card_of_injOn f
    · exact fun d hd => (hf d hd).1
    · intro d hd e he hde
      obtain ⟨_, hn, hdcong⟩ := hf d hd
      obtain ⟨_, _, hecong⟩ := hf e he
      rw [← hde] at hecong
      exact Units.ext (mul_right_cancel₀ hn (hdcong.symm.trans hecong))
  change s.card ≤ 4 * ⌊B1⌋₊ * ⌊B2⌋₊
  have hcard : t.card = 4 * ⌊B1⌋₊ * ⌊B2⌋₊ := by
    calc
      t.card = (nonzeroBox ⌊B1⌋₊).card * (nonzeroBox ⌊B2⌋₊).card :=
        Finset.card_product _ _
      _ = _ := by rw [card_nonzeroBox, card_nonzeroBox]; ring
  exact hc.trans_eq hcard

theorem shortResidueBound (q : ℕ) (hq : q.Prime) (M N u : ℝ)
    (hM : 0 < M) (hN : 0 < N) (hu : 0 < u) (_hu1 : u ≤ 1)
    (h1 : u * Real.sqrt ((q : ℝ) * M / N) < (q : ℝ))
    (h2 : u * Real.sqrt ((q : ℝ) * N / M) < (q : ℝ)) :
    letI : NeZero q := ⟨hq.ne_zero⟩
    let B1 := u * Real.sqrt ((q : ℝ) * M / N)
    let B2 := u * Real.sqrt ((q : ℝ) * N / M)
    let count := (shortResidues q B1 B2).card
    count ≤ 4 * ⌊B1⌋₊ * ⌊B2⌋₊ ∧ (count : ℝ) ≤ 4 * (q : ℝ) * u ^ 2 := by
  let : NeZero q := ⟨hq.ne_zero⟩
  let B1 := u * Real.sqrt ((q : ℝ) * M / N)
  let B2 := u * Real.sqrt ((q : ℝ) * N / M)
  have hc := shortResidues_card q hq B1 B2 h1 h2
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have h1' : 0 ≤ B1 := mul_nonneg hu.le (Real.sqrt_nonneg _)
  have h2' : 0 ≤ B2 := mul_nonneg hu.le (Real.sqrt_nonneg _)
  have hprod : B1 * B2 = (q : ℝ) * u ^ 2 := by
    have hs : Real.sqrt ((q : ℝ) * M / N) * Real.sqrt ((q : ℝ) * N / M) = q := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (q : ℝ) * M / N)]
      rw [show (q : ℝ) * M / N * ((q : ℝ) * N / M) = (q : ℝ) ^ 2 by
        field_simp [hM.ne', hN.ne']]
      exact Real.sqrt_sq hqR.le
    dsimp [B1, B2]
    calc
      _ = (Real.sqrt ((q : ℝ) * M / N) * Real.sqrt ((q : ℝ) * N / M)) * u ^ 2 := by ring
      _ = _ := by rw [hs]
  refine ⟨hc, ?_⟩
  calc
    ((shortResidues q B1 B2).card : ℝ) ≤ 4 * (⌊B1⌋₊ : ℝ) * (⌊B2⌋₊ : ℝ) := by
      exact_mod_cast hc
    _ ≤ 4 * (B1 * B2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (Nat.floor_le h1') (Nat.floor_le h2') (by positivity) h1')
        (by norm_num)
    _ = 4 * (q : ℝ) * u ^ 2 := by rw [hprod, mul_assoc]

end RectangularArithmetic

open MeasureTheory Filter
open scoped BigOperators ContDiff Topology

/-- Common support and bounds on the Fréchet derivatives of a smooth profile. -/
def ProfileBounds (S : Set (ℝ × ℝ)) (B : ℕ → ℝ) (φ : ℝ × ℝ → ℂ) : Prop :=
  IsCompact S ∧ ContDiff ℝ ∞ φ ∧ Function.support φ ⊆ S ∧
  ∀ n, 0 ≤ B n ∧ ∀ x, ‖iteratedFDeriv ℝ n φ x‖ ≤ B n

def NormalizedEvenTest (w : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ Function.Even w ∧ (∫ t, w t) = 1

noncomputable def heightWeight (w : ℝ → ℂ) (τ t : ℝ) : ℂ :=
  ((τ⁻¹ : ℝ) : ℂ) * w (t / τ)

theorem heightWeight_even (w : ℝ → ℂ) (τ : ℝ) (hw : Function.Even w) :
    Function.Even (heightWeight w τ) := by
  intro t
  unfold heightWeight
  rw [neg_div, hw]

theorem heightWeight_mass (w : ℝ → ℂ) (τ : ℝ) (hτ : 0 < τ)
    (hw : (∫ t, w t) = 1) : (∫ t, heightWeight w τ t) = 1 := by
  unfold heightWeight
  rw [integral_const_mul, Measure.integral_comp_div, abs_of_pos hτ, hw]
  simp [Complex.real_smul, hτ.ne']

noncomputable def linearResidue (L : ℝ) (c : ℝ → ℂ) (t : ℝ) : ℂ :=
  -Complex.I * (t : ℂ) * ((L : ℂ) + c t)

theorem linearResidue_integral_zero (w c : ℝ → ℂ) (τ L : ℝ)
    (hw : Function.Even w) (hc : Function.Even c) :
    (∫ t, heightWeight w τ t * linearResidue L c t) = 0 := by
  let f : ℝ → ℂ := fun t => heightWeight w τ t * linearResidue L c t
  have hf (t : ℝ) : f (-t) = -f t := by
    unfold f linearResidue
    rw [heightWeight_even w τ hw t, hc]
    push_cast
    ring
  have hs : (∫ t, f (-t)) = ∫ t, f t := by
    simpa using Measure.integral_comp_mul_left f (-1)
  have hn : (∫ t, f (-t)) = -(∫ t, f t) := by
    simp only [hf, integral_neg]
  change (∫ t, f t) = 0
  exact neg_eq_self.mp (hn.symm.trans hs)

/-- Once the shifted contour and Taylor remainders are independently bounded,
    integration of the finite residue retains precisely the constant term. -/
theorem finiteDiagonal_even_height (w c R : ℝ → ℂ) (τ L E : ℝ)
    (hτ : 0 < τ) (hw : NormalizedEvenTest w) (hc : Function.Even c)
    (hiw : Integrable (heightWeight w τ))
    (hil : Integrable (fun t => heightWeight w τ t * linearResidue L c t))
    (hiR : Integrable (fun t => heightWeight w τ t * R t))
    (hR : ‖∫ t, heightWeight w τ t * R t‖ ≤ E) :
    ‖(∫ t, heightWeight w τ t * (1 + linearResidue L c t + R t)) - 1‖ ≤ E := by
  have hs : Integrable (fun t => heightWeight w τ t + heightWeight w τ t * linearResidue L c t) :=
    hiw.add hil
  simp_rw [mul_add, mul_one]
  rw [integral_add hs hiR, integral_add hiw hil,
    heightWeight_mass w τ hτ hw.2.2.2, linearResidue_integral_zero w c τ L hw.2.2.1 hc]
  simpa only [add_zero, add_sub_cancel_left] using hR

def InnerBox (q : ℕ) (b k δ K D M N : ℝ) (I : RealInterval) : Prop :=
  OddPrime q ∧ MainRange b k ∧ 0 < δ ∧ δ < 1 - b ∧ 0 < K ∧
  0 < D ∧ 0 < M ∧ 0 < N ∧
  (q : ℝ) * rp (ell q) (-K) ≤ D ∧ D ≤ (q : ℝ) * rp (ell q) k ∧
  rp (ell q) (-K) ≤ M * N / q ∧ M * N / q ≤ rp (ell q) K ∧
  |Real.log (N / M)| ≤ rp (ell q) (b + δ) ∧ D ≤ I.lo ∧ I.hi ≤ 2 * D

noncomputable def samplingPoints (S : RealInterval) (h : ℕ) : Finset ℕ := by
  classical
  exact S.points.filter fun d => h ∣ d

noncomputable def sampleSum (S : RealInterval) (h : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ d ∈ samplingPoints S h, f d

theorem sampling_card_discrepancy (S : RealInterval) (h : ℕ)
    (hpos : 1 ≤ S.lo) (hh : 0 < h) :
    |((samplingPoints S h).card : ℝ) - S.length / h| ≤ 1 := by
  classical
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  let T : RealInterval := ⟨S.lo/h, S.hi/h, S.leftClosed, S.rightClosed,
    div_le_div_of_nonneg_right S.ordered hhR.le⟩
  have hmem (d : ℕ) : S.Mem ((h*d : ℕ) : ℝ) ↔ T.Mem (d : ℝ) := by
    cases h₁ : S.leftClosed <;> cases h₂ : S.rightClosed <;>
      simp [RealInterval.Mem, T, h₁, h₂, Nat.cast_mul, div_le_iff₀ hhR, div_lt_iff₀ hhR,
        le_div_iff₀ hhR, lt_div_iff₀ hhR, mul_comm]
  have heq : samplingPoints S h = T.points.image (fun d => h*d) := by
    ext d
    simp only [samplingPoints, Finset.mem_filter, interval_points_mem, Finset.mem_image]
    constructor
    · rintro ⟨⟨hd, hS⟩, k, rfl⟩
      have hk : 1 ≤ k := by
        by_contra hk
        have hk0 : k = 0 := by omega
        simp [hk0] at hd
      exact ⟨k, ⟨hk, (hmem k).1 hS⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hT⟩, rfl⟩
      have hmul : 0 < h*k := Nat.mul_pos hh (by omega)
      exact ⟨⟨by omega, (hmem k).2 hT⟩, dvd_mul_right _ _⟩
  have hinj : Function.Injective (fun d : ℕ => h*d) :=
    fun _ _ hmul => Nat.eq_of_mul_eq_mul_left hh hmul
  rw [heq, Finset.card_image_of_injective _ hinj]
  have hTlo : 0 ≤ T.lo := div_nonneg (by linarith) hhR.le
  have hlen : T.length = S.length / h := by simp only [RealInterval.length, T, sub_div]
  rw [← hlen]
  exact T.points_card_discrepancy hTlo

/-- The base-quotient sharp sampling input uses the actual number of samples. -/
def SharpBaseSamplingSpec (q : ℕ) (S : RealInterval) (h : ℕ)
    (f : ℕ → ℂ) (mean : ℂ) (E : ℝ) : Prop :=
  1 ≤ S.lo → S.points.card ≤ q → 0 < h → (h : ℝ) ≤ Real.sqrt q → S.length ≤ q →
  ‖sampleSum S h f - (samplingPoints S h).card * mean‖ ≤ E

/-- The level-cover estimate retains the factor from the index of the cover. -/
def SharpCoverSamplingSpec (q L₀ : ℕ) (S : RealInterval)
    (f : ℕ → ℂ) (mean : ℂ) (E : ℝ) : Prop :=
  1 ≤ S.lo → S.points.card ≤ q → 0 < L₀ → S.length ≤ q →
  ‖sampleSum S 1 f - (samplingPoints S 1).card * mean‖ ≤ E * rp L₀ (3/2)

theorem sharpSampling_length_transfer (S : RealInterval) (h : ℕ)
    (f : ℕ → ℂ) (mean : ℂ) (E A : ℝ) (hpos : 1 ≤ S.lo) (hh : 0 < h)
    (hcount : 1 ≤ S.lo → 0 < h →
      |((samplingPoints S h).card : ℝ) - S.length / h| ≤ A)
    (hraw : ‖sampleSum S h f - (samplingPoints S h).card * mean‖ ≤ E) :
    ‖sampleSum S h f - ((S.length / h : ℝ) : ℂ) * mean‖ ≤ E + A * ‖mean‖ := by
  let L : ℝ := (samplingPoints S h).card
  let l : ℝ := S.length / h
  have hc : |L-l| ≤ A := hcount hpos hh
  have hsplit : sampleSum S h f - (l : ℂ) * mean =
      (sampleSum S h f - (L : ℂ) * mean) + ((L - l : ℝ) : ℂ) * mean := by
    push_cast
    ring
  rw [hsplit]
  calc
    _ ≤ ‖sampleSum S h f - (L : ℂ) * mean‖ + ‖((L - l : ℝ) : ℂ) * mean‖ :=
      norm_add_le _ _
    _ = ‖sampleSum S h f - (L : ℂ) * mean‖ + |L-l| * ‖mean‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ E + A * ‖mean‖ := by
      apply add_le_add _ (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
      simpa only [L, Complex.ofReal_natCast] using hraw

theorem sharpBaseSampling_length (q : ℕ) (S : RealInterval) (h : ℕ)
    (f : ℕ → ℂ) (mean : ℂ) (E : ℝ)
    (hpos : 1 ≤ S.lo) (hcard : S.points.card ≤ q) (hh : 0 < h) (hsqrt : (h : ℝ) ≤ Real.sqrt q)
    (hlen : S.length ≤ q) (hraw : SharpBaseSamplingSpec q S h f mean E) :
    ‖sampleSum S h f - ((S.length / h : ℝ) : ℂ) * mean‖ ≤ E + ‖mean‖ := by
  simpa only [one_mul] using
    sharpSampling_length_transfer S h f mean E 1 hpos hh (sampling_card_discrepancy S h)
      (hraw hpos hcard hh hsqrt hlen)

theorem sharpCoverSampling_length (q L₀ : ℕ) (S : RealInterval)
    (f : ℕ → ℂ) (mean : ℂ) (E : ℝ)
    (hpos : 1 ≤ S.lo) (hcard : S.points.card ≤ q) (hLevel : 0 < L₀) (hlen : S.length ≤ q)
    (hraw : SharpCoverSamplingSpec q L₀ S f mean E) :
    ‖sampleSum S 1 f - (S.length : ℂ) * mean‖ ≤ E * rp L₀ (3/2) + ‖mean‖ := by
  simpa only [Nat.cast_one, div_one, one_mul] using
    sharpSampling_length_transfer S 1 f mean (E * rp L₀ (3/2)) 1 hpos (by decide)
      (sampling_card_discrepancy S 1) (hraw hpos hcard hLevel hlen)

noncomputable def centeredSum (q : ℕ) (I : RealInterval) (F : ℕ → ℂ) (m : ℂ) : ℂ := by
  classical
  exact ∑ d ∈ I.points.filter (fun d => ¬q ∣ d),
    (ArithmeticFunction.moebius d : ℂ) * (F d - m)

/-- Add a sifted contribution and the two discarded errors. -/
theorem centeredRect (q : ℕ) (I : RealInterval) (F : ℕ → ℂ) (m : ℂ)
    (sifted primeError truncationError : ℂ) (D z J Cs Cp Ct : ℝ)
    (hdecomp : centeredSum q I F m = sifted + primeError + truncationError)
    (hsifted : ‖sifted‖ ≤ D * (Cs * z * Real.log (ell q) / ell q))
    (hprime : ‖primeError‖ ≤ D * (Cp * rp (ell q) (-J)))
    (htruncation : ‖truncationError‖ ≤ D * (Ct * rp (ell q) (-J))) :
    ‖centeredSum q I F m‖ ≤
      D * (Cs * z * Real.log (ell q) / ell q + (Cp + Ct) * rp (ell q) (-J)) := by
  rw [hdecomp]
  calc
    _ ≤ ‖sifted‖ + ‖primeError‖ + ‖truncationError‖ := by
      exact (norm_add_le _ _).trans
        (add_le_add (norm_add_le sifted primeError) le_rfl)
    _ ≤ _ := by nlinarith only [hsifted, hprime, htruncation]

/-- The finite telescoping identity underlying Abel summation. -/
theorem abel_summation (a : ℕ → ℂ) (w : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (w j : ℂ) * a j) =
      (w n : ℂ) * (∑ j ∈ Finset.range (n + 1), a j) +
        ∑ k ∈ Finset.range n, ((w k - w (k+1) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range (k+1), a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (f := fun j => (w j : ℂ) * a j) (n := n+1), ih,
      Finset.sum_range_succ (f := a) (n := n+1),
      Finset.sum_range_succ (f := fun k => ((w k - w (k+1) : ℝ) : ℂ) *
        ∑ j ∈ Finset.range (k+1), a j) (n := n)]
    push_cast
    ring

theorem abelRect (a : ℕ → ℂ) (w : ℕ → ℝ) (n : ℕ) (B : ℝ)
    (hw : ∀ k, 0 ≤ w k) (hmono : Antitone w)
    (hprefix : ∀ k ≤ n, ‖∑ j ∈ Finset.range (k+1), a j‖ ≤ B) :
    ‖∑ j ∈ Finset.range (n+1), (w j : ℂ) * a j‖ ≤ w 0 * B := by
  rw [abel_summation]
  have hdiff (k : ℕ) : 0 ≤ w k - w (k+1) := sub_nonneg.mpr (hmono (Nat.le_succ _))
  calc
    _ ≤ ‖(w n : ℂ) * (∑ j ∈ Finset.range (n+1), a j)‖ +
        ∑ k ∈ Finset.range n, ‖((w k - w (k+1) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range (k+1), a j‖ := by
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ w n * B + ∑ k ∈ Finset.range n, (w k - w (k+1)) * B := by
      apply add_le_add
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _)]
        exact mul_le_mul_of_nonneg_left (hprefix n le_rfl) (hw _)
      · apply Finset.sum_le_sum
        intro k hk
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hdiff k)]
        exact mul_le_mul_of_nonneg_left (hprefix k (Nat.le_of_lt (Finset.mem_range.mp hk)))
          (hdiff k)
    _ = w 0 * B := by
      have ht : (∑ k ∈ Finset.range n, (w k - w (k+1))) = w 0 - w n := by
        simpa only [neg_sub_neg] using Finset.sum_range_sub (fun k => -w k) n
      rw [← Finset.sum_mul, ht]
      ring

theorem abelRect_sqrt (a : ℕ → ℂ) (n : ℕ) (D B : ℝ) (hD : 0 < D)
    (hprefix : ∀ k ≤ n, ‖∑ j ∈ Finset.range (k+1), a j‖ ≤ D * B) :
    ‖∑ j ∈ Finset.range (n+1), ((Real.sqrt (D+j))⁻¹ : ℝ) * a j‖ ≤
      Real.sqrt D * B := by
  let w : ℕ → ℝ := fun j => (Real.sqrt (D+j))⁻¹
  have hw (j : ℕ) : 0 ≤ w j := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hmono : Antitone w := by
    intro i j hij
    apply inv_anti₀
    · apply Real.sqrt_pos.2
      positivity
    · apply Real.sqrt_le_sqrt
      gcongr
  have hab := abelRect a w n (D * B) hw hmono hprefix
  have hs : Real.sqrt D ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  have hcoef : w 0 * (D * B) = Real.sqrt D * B := by
    simp only [w, Nat.cast_zero, add_zero]
    field_simp
    rw [Real.sq_sqrt hD.le]
  rw [hcoef] at hab
  exact hab

/-- Abel summation on the exact positive integer points of a sharp interval. -/
theorem abelRect_interval (I : RealInterval) (f : ℕ → ℂ) (D B : ℝ)
    (hD : 0 < D) (hB : 0 ≤ B) (hI : D ≤ I.lo)
    (hprefix : ∀ x : ℕ, ‖∑ d ∈ I.points.filter (· ≤ x), f d‖ ≤ D*B) :
    ‖∑ d ∈ I.points, ((Real.sqrt (d : ℝ))⁻¹ : ℝ) * f d‖ ≤ Real.sqrt D * B := by
  classical
  obtain ⟨a, S, _, _, hrun⟩ := interval_points_run I
  cases S with
  | zero => simpa [hrun, run] using mul_nonneg (Real.sqrt_nonneg D) hB
  | succ n =>
    have ha : a ∈ I.points := by rw [hrun, mem_run]; omega
    have hDa : D ≤ (a : ℝ) := hI.trans (I.mem_bounds ((interval_points_mem I a).1 ha).2).1
    let A : ℕ → ℂ := fun j => f (a+j)
    let w : ℕ → ℝ := fun j => (Real.sqrt ((a : ℝ)+j))⁻¹
    have hw (j : ℕ) : 0 ≤ w j := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hmono : Antitone w := by
      intro i j hij
      apply inv_anti₀
      · apply Real.sqrt_pos.2
        have hi : (0 : ℝ) ≤ i := by positivity
        exact hD.trans_le (hDa.trans (by linarith))
      · apply Real.sqrt_le_sqrt
        gcongr
    have hp (k : ℕ) (hk : k ≤ n) : ‖∑ j ∈ Finset.range (k+1), A j‖ ≤ D*B := by
      have hf : (run a (n+1)).filter (· ≤ a+k) = run a (k+1) := by
        ext d
        simp only [Finset.mem_filter, mem_run]
        omega
      have h := hprefix (a+k)
      rw [hrun, hf, run, Finset.sum_image] at h
      · exact h
      · intro i _ j _ e
        change a+i = a+j at e
        omega
    have h := abelRect A w n (D*B) hw hmono hp
    rw [hrun, run, Finset.sum_image]
    · simp only [Nat.cast_add]
      calc
        _ ≤ w 0 * (D*B) := h
        _ ≤ (Real.sqrt D)⁻¹ * (D*B) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hD.le hB)
          simp only [w, Nat.cast_zero, add_zero]
          exact inv_anti₀ (Real.sqrt_pos.2 hD) (Real.sqrt_le_sqrt hDa)
        _ = Real.sqrt D * B := by
          field_simp [(Real.sqrt_pos.2 hD).ne']
          rw [Real.sq_sqrt hD.le]
    · intro i _ j _ e
      change a+i = a+j at e
      omega

theorem rectBlock (plus minus e : ℂ) (ε : Fin 2) (W Q z D C E A : ℝ)
    (hW : 0 ≤ W) (hQ : 0 < Q) (hz : 0 < z) (hD : 0 ≤ D)
    (hp : ‖plus‖ ≤ Real.sqrt D * (z * C + E))
    (hm : ‖minus‖ ≤ Real.sqrt D * (z * C + E))
    (he : ‖e‖ ≤ Real.sqrt D * (z * A)) :
    ‖((W / Real.sqrt (Q*z) : ℝ) : ℂ) * (plus + (-1 : ℂ)^ε.val * minus + e)‖ ≤
      W * Real.sqrt (D/Q) *
        (Real.sqrt z * (2*C + A) + 2*E / Real.sqrt z) := by
  have hroot : 0 < Real.sqrt z := Real.sqrt_pos.2 hz
  have hnorm : ‖(-1 : ℂ)^ε.val‖ = 1 := by simp
  have hsum : ‖plus + (-1 : ℂ)^ε.val * minus + e‖ ≤
      Real.sqrt D * (z * (2*C+A) + 2*E) := by
    calc
      _ ≤ ‖plus‖ + ‖(-1 : ℂ)^ε.val * minus‖ + ‖e‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖plus‖ + ‖minus‖ + ‖e‖ := by simp [hnorm]
      _ ≤ _ := by nlinarith only [hp, hm, he]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  rw [Real.sqrt_mul hQ.le, Real.sqrt_div hD]
  have hq : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.2 hQ).ne'
  have hs : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz.le
  field_simp [hq, hroot.ne']
  rw [hs]

/-! The remaining assumptions are analytic bounds on separate pieces of the
    actual Dirichlet moments.  Normalizations and the error assembly are finite. -/

noncomputable def hardTwist (q : ℕ) (X : ℝ) (s : ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ d ∈ hardSupport X, (ArithmeticFunction.moebius d : ℂ) * χ (d : ZMod q) *
    Complex.exp (-s * (Real.log d : ℂ))

noncomputable def perCharacterMoment (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ := by
  by_cases hq : q = 0
  · exact 0
  · letI : NeZero q := ⟨hq⟩
    exact ‖χ.LFunction (1/2 + (t : ℂ) * Complex.I)‖^2

noncomputable def MomentAverage (q : ℕ) (X : ℝ) (w : ℝ → ℂ) (τ : ℝ) : ℂ := by
  classical
  exact ((q : ℂ)-1)⁻¹ * ∑ χ ∈ Finset.univ.filter DirichletCharacter.IsPrimitive,
    hardTwist q X (1/2) χ * ∫ t, heightWeight w τ t * (perCharacterMoment q χ t : ℂ)

noncomputable def MomentZero (q : ℕ) (X : ℝ) : ℂ := by
  classical
  exact ((q : ℂ)-1)⁻¹ * ∑ χ ∈ Finset.univ.filter DirichletCharacter.IsPrimitive,
    hardTwist q X (1/2) χ * (perCharacterMoment q χ 0 : ℂ)

noncomputable def ShiftMoment (q : ℕ) (X : ℝ) (j : Fin 2) (a c s : ℂ) : ℂ := by
  by_cases hq : q = 0
  · exact 0
  · letI : NeZero q := ⟨hq⟩
    exact ((q : ℂ)-1)⁻¹ * ∑ χ ∈ FareyGoldbach.DirichletRatios.primitiveParity q j,
      hardTwist q X s χ * χ.LFunction a * (star χ).LFunction c

noncomputable def qZeta (q : ℕ) (s : ℂ) : ℂ :=
  FareyGoldbach.DirichletRatios.zetaAway q s

/-- Complex continuation of the reciprocal Euler factor at the simple pole. -/
noncomputable def qReciprocal (q : ℕ) (s : ℂ) : ℂ := by
  classical
  exact if s = 1 then 0 else (qZeta q s)⁻¹

theorem qReciprocal_one (q : ℕ) : qReciprocal q 1 = 0 := by
  simp [qReciprocal]

theorem qReciprocal_hasDerivAt_one (q : ℕ) (hq : q.Prime) :
    HasDerivAt (qReciprocal q) ((1-(q : ℂ)⁻¹)⁻¹) 1 := by
  obtain ⟨f, _, hf, hd, r, hr, heq⟩ :=
    FareyGoldbach.DirichletRatios.reciprocal_zeta_at_one q hq
  apply hd.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds (1 : ℂ) hr] with s hs
  by_cases h : s = 1
  · subst s
    rw [qReciprocal_one, hf]
  · simp [qReciprocal, h, heq s hs h, qZeta]

theorem qReciprocal_deriv_one (q : ℕ) (hq : q.Prime) :
    (1 - (q : ℂ)⁻¹) * deriv (qReciprocal q) 1 = 1 := by
  rw [(qReciprocal_hasDerivAt_one q hq).deriv]
  apply mul_inv_cancel₀
  rw [sub_ne_zero]
  intro heq
  exact hq.ne_one (by exact_mod_cast inv_eq_one.mp heq.symm)

/-- Uniform quadratic control at the removable zero and linear control of its derivative. -/
def TaylorAtOneSpec : Prop :=
  ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ (q : ℕ), OddPrime q →
    ∀ t : ℝ, |t| ≤ r →
      let A : ℂ := 1 - (q : ℂ)⁻¹
      let u : ℂ := 1 - (t : ℂ) * Complex.I
      ‖qReciprocal q u + (t : ℂ) * Complex.I / A‖ ≤ C*t^2 ∧
      ‖deriv (qReciprocal q) u - deriv (qReciprocal q) 1‖ ≤ C*|t|

noncomputable def finiteDiagonalPolynomial (q : ℕ) (X : ℝ) (s : ℂ) : ℂ := by
  classical
  exact ∑ d ∈ (hardSupport X).filter (fun d => ¬q ∣ d),
    (ArithmeticFunction.moebius d : ℂ) * Complex.exp (-s * (Real.log d : ℂ))

noncomputable def coprimeMertens (q : ℕ) (X : ℝ) : ℝ := by
  classical
  exact ∑ d ∈ (hardSupport X).filter (fun d => ¬q ∣ d), (ArithmeticFunction.moebius d : ℝ)

/-- Mertens, the fixed finite left line, and the separate residue-line replacement. -/
def FiniteDiagonalMellinSpec : Prop :=
  (∀ J : ℝ, 0 < J → ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (x : ℝ), OddPrime q → 1 ≤ x →
    |coprimeMertens q x| ≤ C * x * rp (Real.log (2*x)) (-J)) ∧
  (∀ J H : ℝ, 0 < J → 0 < H → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (X t v : ℝ), OddPrime q → 1 ≤ X → |t| ≤ H →
      ‖finiteDiagonalPolynomial q X (7/8 + (v-t : ℝ) * Complex.I)‖ ≤
        C * (1+|v|) * rp X (1/8) * rp (Real.log (2*X)) (-J)) ∧
  (∀ J H : ℝ, 0 < J → 0 < H → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (X t : ℝ), OddPrime q → 1 ≤ X → |t| ≤ H →
      let u : ℂ := 1 - (t : ℂ) * Complex.I
      ‖finiteDiagonalPolynomial q X u - qReciprocal q u‖ +
        ‖deriv (finiteDiagonalPolynomial q X) u - deriv (qReciprocal q) u‖ ≤
        C * rp (Real.log (2*X)) (-J))

noncomputable def reflectedGamma (q : ℕ) (j : Fin 2) (u : ℂ) : ℂ :=
  Complex.exp ((1/2-u) * (Real.log ((q : ℝ)/Real.pi) : ℂ)) *
    Complex.Gamma ((1-u+(j.val : ℂ))/2) / Complex.Gamma ((u+(j.val : ℂ))/2)

noncomputable def shiftBracket (q : ℕ) (j : Fin 2) (a c s : ℂ) : ℂ := by
  classical
  exact if a+c = 1 then
    let A : ℂ := 1 - (q : ℂ)⁻¹
    let C : ℂ := A * (Real.eulerMascheroniConstant : ℂ) + (ell q : ℂ)/q
    let B := qReciprocal q
    let X := reflectedGamma q j
    A * (deriv B (s+c) - deriv X c / X c * B (s+c)) + 2*C*B (s+c)
  else qZeta q (a+c) * qReciprocal q (s+c) +
    reflectedGamma q j a * reflectedGamma q j c *
      qZeta q (2-a-c) * qReciprocal q (s+1-a)

noncomputable def ShiftModel (q : ℕ) (j : Fin 2) (a c s : ℂ) : ℂ :=
  ((FareyGoldbach.DirichletRatios.primitiveParity q j).card : ℂ) /
    ((q : ℂ)-1) * shiftBracket q j a c s

noncomputable def mainLength (q : ℕ) (k : ℝ) : ℝ := q * rp (ell q) k
noncomputable def zeroLength (q : ℕ) (A : ℝ) : ℝ := q * rp (ell q) (-A)
noncomputable def heightScale (q : ℕ) (b : ℝ) : ℝ := rp (ell q) (-b)
noncomputable def mainDiagonalError (q : ℕ) (b : ℝ) : ℝ := rp (ell q) (1-2*b)
noncomputable def mainOffDiagonalError (q : ℕ) (b k : ℝ) : ℝ :=
  rp (ell q) (b+k/2-1) * Real.log (ell q)
noncomputable def zeroMomentError (q : ℕ) (A : ℝ) : ℝ :=
  Real.sqrt (zeroLength q A/q) * (ell q)^2

theorem one_lt_ell_of_oddPrime (q : ℕ) (hq : OddPrime q) : 1 < ell q := by
  have h3 : 3 ≤ q := by
    have h2 := hq.1.two_le
    have hodd := hq.2
    omega
  have h3R : (3 : ℝ) ≤ q := by exact_mod_cast h3
  unfold ell
  exact (Real.lt_log_iff_exp_lt (by positivity)).2 (Real.exp_one_lt_three.trans_le h3R)

theorem zeroLength_eventually (A : ℝ) (_hA : 0 < A) :
    ∃ q₀ : ℕ, ∀ q ≥ q₀, OddPrime q → 1 ≤ zeroLength q A := by
  have hEv : ∀ᶠ x : ℝ in atTop, ‖Real.log x ^ A‖ ≤ 1 * ‖x ^ (1 : ℝ)‖ :=
    (isLittleO_log_rpow_rpow_atTop A zero_lt_one).bound zero_lt_one
  have hNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hEv
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 hNat
  refine ⟨q₀, ?_⟩
  intro q hq hprime
  have hall : 0 ≤ (q : ℝ) := by positivity
  have hlog : 0 < ell q := zero_lt_one.trans (one_lt_ell_of_oddPrime q hprime)
  have hp : (ell q) ^ A ≤ (q : ℝ) := (le_abs_self _).trans (by
    simpa only [Real.rpow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg hall, ell]
      using hq₀ q hq)
  change 1 ≤ (q : ℝ) * (ell q) ^ (-A)
  rw [Real.rpow_neg hlog.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hlog _)).2 (by simpa only [one_mul] using hp)

def ShiftWindow (q : ℕ) (η Cht : ℝ) (a c s : ℂ) : Prop :=
  a.re = 1/2 ∧ c.re = 1/2 ∧ s.re = 1/2+η ∧
  |a.im| ≤ Cht*ell q ∧ |c.im| ≤ Cht*ell q ∧ |s.im| ≤ Cht*ell q

noncomputable def shiftMomentError (q : ℕ) (X η eps : ℝ) : ℝ :=
  rp q eps * (rp X (-η) + rp q (-1/2) * rp X (1/2-η) + rp q (-η))

/-- Uniform estimates on a prime-indexed sequence, above a single threshold. -/
def PrimeErrorBound (f : ℕ → ℂ) (error : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ,
    ∀ q ≥ q₀, OddPrime q → ‖f q‖ ≤ C * error q

def MainMomentConclusion (w : ℝ → ℂ) (b k : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ, ∀ q ≥ q₀, OddPrime q →
    1 ≤ mainLength q k ∧
    ‖MomentAverage q (mainLength q k) w (heightScale q b) - 1‖ ≤
      C * (mainDiagonalError q b + mainOffDiagonalError q b k)

def ZeroMomentConclusion (A : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ, ∀ q ≥ q₀, OddPrime q →
    1 ≤ zeroLength q A ∧ ‖MomentZero q (zeroLength q A)-1‖ ≤ C * zeroMomentError q A

def ShiftMomentConclusion (η Cht K eps : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ, ∀ q ≥ q₀, OddPrime q →
    ∀ (X : ℝ) (j : Fin 2) (a c s : ℂ),
      1 ≤ X → X ≤ rp q K → ShiftWindow q η Cht a c s →
      ‖ShiftMoment q X j a c s - ShiftModel q j a c s‖ ≤ C * shiftMomentError q X η eps

/-- The height AFE separates a finite diagonal from the off-diagonal. -/
def HeightAFESpec (w : ℝ → ℂ) (b k : ℝ) (diagonal offDiagonal : ℕ → ℂ) : Prop :=
  ∀ q, OddPrime q → MomentAverage q (mainLength q k) w (heightScale q b) =
    diagonal q + offDiagonal q

def MainOffDiagonalSpec (b k : ℝ) (offDiagonal : ℕ → ℂ) : Prop :=
  PrimeErrorBound offDiagonal (fun q => mainOffDiagonalError q b k)

def FiniteDiagonalSpec (b : ℝ) (diagonal : ℕ → ℂ) : Prop :=
  PrimeErrorBound (fun q => diagonal q - 1) (fun q => mainDiagonalError q b)

/-- Analytic input for the diagonal after extracting the finite double pole.
    The remainder includes the left contour and the Mertens and Taylor errors. -/
def FiniteDiagonalExpansionSpec (w : ℝ → ℂ) (b : ℝ) (diagonal : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ, ∀ q ≥ q₀, OddPrime q →
    let τ := heightScale q b
    ∃ c R : ℝ → ℂ,
      Function.Even c ∧ Integrable (heightWeight w τ) ∧
      Integrable (fun t => heightWeight w τ t * linearResidue (ell q) c t) ∧
      Integrable (fun t => heightWeight w τ t * R t) ∧
      diagonal q = (∫ t, heightWeight w τ t * (1 + linearResidue (ell q) c t + R t)) ∧
      ‖∫ t, heightWeight w τ t * R t‖ ≤ C * (ell q * τ^2 + τ)

theorem finiteDiagonalSpec_of_residue (w : ℝ → ℂ) (b : ℝ) (hb : b < 1)
    (hw : NormalizedEvenTest w) (diagonal : ℕ → ℂ)
    (h : FiniteDiagonalExpansionSpec w b diagonal) :
    FiniteDiagonalSpec b diagonal := by
  obtain ⟨C, hC, q₀, hR⟩ := h
  refine ⟨2*C, by positivity, q₀, ?_⟩
  intro q hq hprime
  obtain ⟨c, R, hc, hiw, hil, hiR, heq, he⟩ := hR q hq hprime
  have hL := one_lt_ell_of_oddPrime q hprime
  have hL0 : 0 < ell q := zero_lt_one.trans hL
  have hpos : 0 < heightScale q b := Real.rpow_pos_of_pos hL0 _
  change ‖diagonal q - 1‖ ≤ 2*C * mainDiagonalError q b
  rw [heq]
  calc
    _ ≤ C * (ell q * heightScale q b ^ 2 + heightScale q b) :=
      finiteDiagonal_even_height w c R _ _ _ hpos hw hc hiw hil hiR he
    _ ≤ C * (2 * mainDiagonalError q b) :=
      mul_le_mul_of_nonneg_left (averagedDiagonalPower (ell q) b hL hb) hC.le
    _ = _ := by ring

def ZeroAFESpec (A : ℝ) (diagonal offDiagonal : ℕ → ℂ) : Prop :=
  ∀ q, OddPrime q → MomentZero q (zeroLength q A) = diagonal q + offDiagonal q

def ZeroDiagonalSpec (A : ℝ) (diagonal : ℕ → ℂ) : Prop :=
  PrimeErrorBound (fun q => diagonal q - 1) (fun q => zeroMomentError q A)

def ZeroOffDiagonalSpec (A : ℝ) (offDiagonal : ℕ → ℂ) : Prop :=
  PrimeErrorBound offDiagonal (fun q => zeroMomentError q A)

abbrev ShiftTerm := ℕ → ℝ → Fin 2 → ℂ → ℂ → ℂ → ℂ

def ShiftAFESpec (η Cht K : ℝ) (diagonal offDiagonal : ShiftTerm) : Prop :=
  ∀ q, OddPrime q → ∀ X j a c s, 1 ≤ X → X ≤ rp q K → ShiftWindow q η Cht a c s →
    ShiftMoment q X j a c s = diagonal q X j a c s + offDiagonal q X j a c s

def DisplacedDiagonalSpec (η Cht K eps : ℝ) (diagonal : ShiftTerm) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ, ∀ q ≥ q₀, OddPrime q →
    ∀ X j a c s, 1 ≤ X → X ≤ rp q K → ShiftWindow q η Cht a c s →
      ‖diagonal q X j a c s - ShiftModel q j a c s‖ ≤
        C * rp q eps * (rp X (-η) + rp q (-η))

def DisplacedOffDiagonalSpec (η Cht K eps : ℝ) (offDiagonal : ShiftTerm) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ, ∀ q ≥ q₀, OddPrime q →
    ∀ X j a c s, 1 ≤ X → X ≤ rp q K → ShiftWindow q η Cht a c s →
      ‖offDiagonal q X j a c s‖ ≤ C * rp q eps * rp q (-1/2) * rp X (1/2-η)

abbrev HeightKernel := Fin 2 → ℝ → ℝ → ℂ

noncomputable def productAFETerm (V : HeightKernel) (q : ℕ) (ε : Fin 2)
    (χ : DirichletCharacter ℂ q) (t : ℝ) (mn : ℕ × ℕ) : ℂ :=
  let m : ℕ := mn.1+1
  let n : ℕ := mn.2+1
  let x : ℝ := m*n
  χ (m : ZMod q) * star (χ (n : ZMod q)) / (Real.sqrt x : ℂ) *
    Complex.exp ((t * Real.log ((n : ℝ)/m) : ℝ) * Complex.I) * V ε (x/q) t

/-- Product AFE with its absolute double-series convergence on actual characters. -/
def HeightKernelAFESpec (V : HeightKernel) : Prop :=
  ∀ (q : ℕ) (ε : Fin 2) (χ : DirichletCharacter ℂ q) (t : ℝ),
    OddPrime q → χ ∈ FareyGoldbach.DirichletRatios.primitiveParity q ε →
    Summable (fun mn : ℕ × ℕ => ‖productAFETerm V q ε χ t mn‖) ∧
    (perCharacterMoment q χ t : ℂ) = 2 * ∑' mn : ℕ × ℕ, productAFETerm V q ε χ t mn

noncomputable def shiuSupport (q : ℕ) (x y : ℝ) (a : (ZMod q)ˣ) : Finset ℕ := by
  classical
  exact (hardSupport x).filter (fun n => x-y < (n : ℝ) ∧ (n : ZMod q) = (a : ZMod q))

def PrimeShiuSpec : Prop :=
  ∀ (α β : ℝ), 0 < α → α < 1 → 0 < β → β < 1 →
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧
      ∀ (x y : ℝ) (q : ℕ) (a : (ZMod q)ˣ),
        x₀ ≤ x → rp x β ≤ y → y ≤ x → OddPrime q → (q : ℝ) ≤ rp y (1-α) →
          (∑ n ∈ shiuSupport q x y a, (n.divisors.card : ℝ)) ≤
            C * y * Real.log (2*x) / ((q : ℝ)-1)

def OuterCountSpec : Prop :=
  PrimeShiuSpec ∧ ∀ eps : ℝ, 0 < eps → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * rp n eps

/-- The two sampling theorems on assigned observables and their Haar means. -/
def OrbitSamplingSpec (base : ℕ → ℕ → ℕ → ℂ) (baseMean : ℕ → ℕ → ℂ)
    (cover : ℕ → ℕ → ℕ → ℂ) (coverMean : ℕ → ℕ → ℂ)
    (baseError coverError : ℕ → ℕ → ℝ) : Prop :=
  (∀ (q h : ℕ) (S : RealInterval), OddPrime q →
    SharpBaseSamplingSpec q S h (base q h) (baseMean q h) (baseError q h)) ∧
  (∀ (q level : ℕ) (S : RealInterval), OddPrime q →
    SharpCoverSamplingSpec q level S (cover q level) (coverMean q level) (coverError q level))

/-- Siegel's mean and first absolute moment for the normalized lattice measure. -/
def LatticeSpec {Λ : Type} [MeasurableSpace Λ] (haar : Measure Λ)
    (F : ℝ → (ℝ × ℝ → ℂ) → Λ → ℂ) : Prop :=
  IsProbabilityMeasure haar ∧
  ∀ (S : Set (ℝ × ℝ)) (B : ℕ → ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ (φ : ℝ × ℝ → ℂ) (z : ℝ), ProfileBounds S B φ → 0 < z →
      Integrable (F z φ) haar ∧
      (∫ x, F z φ x ∂haar) = (z : ℂ) * ∫ v, φ v ∧
      (∫ x, ‖F z φ x‖ ∂haar) ≤ C*z

def HeckeSpec {Test : Type} (pairing : ℕ → ℕ → Test → ℂ)
    (meanZero : Test → Prop) (normL2 : Test → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p p' : ℕ) (f : Test),
    OddPrime p → OddPrime p' → p ≠ p' → meanZero f →
    ‖pairing p p' f‖ ≤ C * rp ((p*p' : ℕ) : ℝ) (-1/2+7/64) * (normL2 f)^2

private theorem norm_decomposed_sub_le (value diagonal offDiagonal model : ℂ)
    (h : value = diagonal + offDiagonal) :
    ‖value - model‖ ≤ ‖diagonal - model‖ + ‖offDiagonal‖ := by
  have h' : value - model = (diagonal - model) + offDiagonal := by rw [h]; ring
  rw [h']
  exact norm_add_le _ _

private theorem primeErrorBound_add (f g : ℕ → ℂ) (E F : ℕ → ℝ)
    (hf : PrimeErrorBound f E) (hg : PrimeErrorBound g F)
    (hE : ∀ q, OddPrime q → 0 ≤ E q) (hF : ∀ q, OddPrime q → 0 ≤ F q) :
    PrimeErrorBound (fun q => f q + g q) (fun q => E q + F q) := by
  obtain ⟨C, hC, q₁, h₁⟩ := hf
  obtain ⟨B, hB, q₂, h₂⟩ := hg
  refine ⟨C+B, by positivity, max q₁ q₂, ?_⟩
  intro q hq hprime
  calc
    ‖f q + g q‖ ≤ ‖f q‖ + ‖g q‖ := norm_add_le _ _
    _ ≤ C * E q + B * F q := add_le_add (h₁ q ((le_max_left _ _).trans hq) hprime)
      (h₂ q ((le_max_right _ _).trans hq) hprime)
    _ ≤ (C+B) * (E q + F q) := by
      nlinarith only [mul_nonneg hB.le (hE q hprime), mul_nonneg hC.le (hF q hprime)]

theorem oneSidedMoebiusMoment (w : ℝ → ℂ) (b k : ℝ)
    (_hw : NormalizedEvenTest w) (hb : MainRange b k)
    (diagonal offDiagonal : ℕ → ℂ)
    (afe : HeightAFESpec w b k diagonal offDiagonal)
    (hdiag : FiniteDiagonalSpec b diagonal) (hoff : MainOffDiagonalSpec b k offDiagonal) :
    MainMomentConclusion w b k := by
  have hlog (q : ℕ) (hprime : OddPrime q) : 1 ≤ ell q :=
    (one_lt_ell_of_oddPrime q hprime).le
  obtain ⟨C, hC, q₀, hbound⟩ :=
    primeErrorBound_add (fun q => diagonal q - 1) offDiagonal
      (fun q => mainDiagonalError q b) (fun q => mainOffDiagonalError q b k)
      hdiag hoff (fun q hq => Real.rpow_nonneg (by linarith [hlog q hq]) _)
      (fun q hq => mul_nonneg (Real.rpow_nonneg (by linarith [hlog q hq]) _)
        (Real.log_nonneg (hlog q hq)))
  refine ⟨C, hC, q₀, ?_⟩
  intro q hq hprime
  constructor
  · unfold mainLength rp
    have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hprime.1.one_lt.le
    exact one_le_mul_of_one_le_of_one_le hq1 (Real.one_le_rpow (hlog q hprime) hb.2.2.1)
  · have hsplit : MomentAverage q (mainLength q k) w (heightScale q b) - 1 =
        (diagonal q-1) + offDiagonal q := by rw [afe q hprime]; ring
    rw [hsplit]
    exact hbound q hq hprime

theorem oneSidedMoebiusMoment_of_finiteResidue (w : ℝ → ℂ) (b k : ℝ)
    (hw : NormalizedEvenTest w) (hb : MainRange b k) (diagonal offDiagonal : ℕ → ℂ)
    (afe : HeightAFESpec w b k diagonal offDiagonal)
    (hdiag : FiniteDiagonalExpansionSpec w b diagonal) (hoff : MainOffDiagonalSpec b k offDiagonal) :
    MainMomentConclusion w b k :=
  oneSidedMoebiusMoment w b k hw hb diagonal offDiagonal afe
    (finiteDiagonalSpec_of_residue w b hb.2.1 hw diagonal hdiag) hoff

theorem zeroHeightMoment (A : ℝ) (hA : 4 < A) (diagonal offDiagonal : ℕ → ℂ)
    (afe : ZeroAFESpec A diagonal offDiagonal)
    (hdiag : ZeroDiagonalSpec A diagonal) (hoff : ZeroOffDiagonalSpec A offDiagonal) :
    ZeroMomentConclusion A := by
  obtain ⟨C, hC, q₁, h₁⟩ := hdiag
  obtain ⟨B, hB, q₂, h₂⟩ := hoff
  obtain ⟨q₃, h₃⟩ := zeroLength_eventually A (by linarith)
  refine ⟨C+B, by positivity, max (max q₁ q₂) q₃, ?_⟩
  intro q hq hprime
  refine ⟨h₃ q ((le_max_right _ _).trans hq) hprime, ?_⟩
  rw [add_mul]
  exact (norm_decomposed_sub_le _ _ _ _ (afe q hprime)).trans
    (add_le_add (h₁ q ((le_max_left _ _).trans ((le_max_left _ _).trans hq)) hprime)
      (h₂ q ((le_max_right _ _).trans ((le_max_left _ _).trans hq)) hprime))

theorem positiveDisplacementMoment (η Cht K eps : ℝ)
    (_hη : 0 < η ∧ η < 1/2) (_heps : 0 < eps)
    (diagonal offDiagonal : ShiftTerm) (afe : ShiftAFESpec η Cht K diagonal offDiagonal)
    (hdiag : DisplacedDiagonalSpec η Cht K eps diagonal)
    (hoff : DisplacedOffDiagonalSpec η Cht K eps offDiagonal) :
    ShiftMomentConclusion η Cht K eps := by
  obtain ⟨C, hC, q₁, h₁⟩ := hdiag
  obtain ⟨B, hB, q₂, h₂⟩ := hoff
  refine ⟨C+B, by positivity, max q₁ q₂, ?_⟩
  intro q hq hprime X j a c s hX hK hwin
  have hq1 : (0 : ℝ) ≤ q := by positivity
  have hX1 : 0 ≤ X := by linarith
  have heA : 0 ≤ rp q eps * (rp X (-η) + rp q (-η)) :=
    mul_nonneg (Real.rpow_nonneg hq1 _) (add_nonneg (Real.rpow_nonneg hX1 _)
      (Real.rpow_nonneg hq1 _))
  have heB : 0 ≤ rp q eps * rp q (-1/2) * rp X (1/2-η) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hq1 _) (Real.rpow_nonneg hq1 _))
      (Real.rpow_nonneg hX1 _)
  calc
    _ ≤ ‖diagonal q X j a c s - ShiftModel q j a c s‖ + ‖offDiagonal q X j a c s‖ :=
      norm_decomposed_sub_le _ _ _ _ (afe q hprime X j a c s hX hK hwin)
    _ ≤ C * rp q eps * (rp X (-η) + rp q (-η)) +
          B * rp q eps * rp q (-1/2) * rp X (1/2-η) :=
      add_le_add (h₁ q ((le_max_left _ _).trans hq) hprime X j a c s hX hK hwin)
        (h₂ q ((le_max_right _ _).trans hq) hprime X j a c s hX hK hwin)
    _ ≤ (C+B) * (rp q eps * (rp X (-η) + rp q (-η))) +
        (C+B) * (rp q eps * rp q (-1/2) * rp X (1/2-η)) := by
      rw [show C * rp q eps * (rp X (-η) + rp q (-η)) =
        C * (rp q eps * (rp X (-η) + rp q (-η))) by ring]
      rw [show B * rp q eps * rp q (-1/2) * rp X (1/2-η) =
        B * (rp q eps * rp q (-1/2) * rp X (1/2-η)) by ring]
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) heA)
        (mul_le_mul_of_nonneg_right (by linarith) heB)
    _ = _ := by unfold shiftMomentError; ring

noncomputable def closedRealInterval (a b : ℝ) (h : a ≤ b) : RealInterval :=
  ⟨a, b, true, true, h⟩

noncomputable def translatedBox (q j : ℕ) (N : ℝ) (hN : 0 ≤ N) (plus : Bool) :
    RealInterval :=
  if plus then
    closedRealInterval (j*q+N/2) (j*q+2*N) (by linarith)
  else closedRealInterval (j*q-2*N) (j*q-N/2) (by linarith)

theorem translatedBox_length (q j : ℕ) (N : ℝ) (hN : 0 ≤ N) (plus : Bool) :
    (translatedBox q j N hN plus).length = 3*N/2 := by
  cases plus <;> simp [translatedBox, closedRealInterval, RealInterval.length] <;> ring

theorem translatedBox_pos (q j : ℕ) (N : ℝ) (hN : 0 ≤ N)
    (hq : 3 ≤ q) (hj : 1 ≤ j) (hsmall : N < (q : ℝ)/8) (plus : Bool) :
    1 ≤ (translatedBox q j N hN plus).lo := by
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hprod : (q : ℝ) ≤ (j : ℝ)*q := by nlinarith
  cases plus <;> simp [translatedBox, closedRealInterval] <;> linarith

noncomputable def shortMBox (M : ℝ) (hM : 1 ≤ M) : RealInterval :=
  closedRealInterval (M/2) (2*M) (by linarith)

/-- Counts all admissible multiples in a fixed translated window, before imposing the
    restrictions on the quotient d. This majorizes each congruence count at fixed j. -/
theorem shortMTranslatedCount (q j : ℕ) (M N : ℝ)
    (hq : 3 ≤ q) (hj : 1 ≤ j) (hM : 1 ≤ M) (hMN : 2*M ≤ N)
    (hsmall : N < (q : ℝ)/8) (plus : Bool) :
    ∑ m ∈ (shortMBox M hM).points,
      ((samplingPoints (translatedBox q j N (by linarith) plus) m).card : ℝ)
      ≤ 15*N := by
  let S := translatedBox q j N (by linarith) plus
  let T := shortMBox M hM
  have hSpos : 1 ≤ S.lo := translatedBox_pos q j N _ hq hj hsmall plus
  have hSlen : S.length = 3*N/2 := translatedBox_length q j N _ plus
  have hTlen : T.length = 3*M/2 := by
    dsimp [T, shortMBox, closedRealInterval, RealInterval.length]
    ring
  have hTlo : 0 ≤ T.lo := by dsimp [T, shortMBox, closedRealInterval]; linarith
  have hTcard : (T.points.card : ℝ) ≤ 5*M/2 := by
    have h := (abs_le.mp (T.points_card_discrepancy hTlo)).2
    rw [hTlen] at h
    linarith
  have hMp : 0 < M := by linarith
  have hNp : 0 < N := by linarith
  have hmBound (m : ℕ) (hm : m ∈ T.points) :
      ((samplingPoints S m).card : ℝ) ≤ 6*N/M := by
    have h1 := (interval_points_mem T m).mp hm
    have hmem := T.mem_bounds h1.2
    have hm1 : M/2 ≤ (m : ℝ) := hmem.1
    have hm2 : (m : ℝ) ≤ 2*M := hmem.2
    have hm0 : (0 : ℝ) < m := by exact_mod_cast h1.1
    have hcount := (abs_le.mp (sampling_card_discrepancy S m hSpos h1.1)).2
    rw [hSlen] at hcount
    have hOne : 1 ≤ N/(m : ℝ) := (le_div_iff₀ hm0).2 (by linarith)
    have haux : ((samplingPoints S m).card : ℝ) ≤ 3*N/(m : ℝ) := by
      have he : 3*N/2/(m : ℝ) = (3/2)*(N/(m : ℝ)) := by ring
      rw [he] at hcount
      rw [show 3*N/(m : ℝ) = 3*(N/(m : ℝ)) by ring]
      linarith
    have hd : 3*N/(m : ℝ) ≤ 3*N/(M/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hm1
    refine haux.trans (hd.trans_eq ?_)
    ring
  change ∑ m ∈ T.points, ((samplingPoints S m).card : ℝ) ≤ 15*N
  calc
    _ ≤ ∑ _m ∈ T.points, 6*N/M := Finset.sum_le_sum hmBound
    _ = (T.points.card : ℝ)*(6*N/M) := by simp
    _ ≤ (5*M/2)*(6*N/M) := mul_le_mul_of_nonneg_right hTcard (by positivity)
    _ = 15*N := by field_simp; norm_num

theorem eligibleTranslationBound (q j : ℕ) (U N a n : ℝ)
    (hq : 0 < q) (hj : 1 ≤ j) (hN : N < (q : ℝ)/8)
    (ha : a ≤ 4*U) (hn : |n| ≤ 2*N) (heq : a = (j : ℝ)*q+n) :
    j ∈ hardSupport (6*U/q) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hprod : (q : ℝ) ≤ (j : ℝ)*q := by nlinarith
  have hneg := (abs_le.mp hn).1
  rw [hardSupport_mem]
  exact ⟨hj, (le_div_iff₀ hqR).2 (by nlinarith)⟩

theorem shortMTranslatedTotal (q : ℕ) (U M N : ℝ)
    (hq : 3 ≤ q) (hU : 0 ≤ U) (hM : 1 ≤ M) (hMN : 2*M ≤ N)
    (hsmall : N < (q : ℝ)/8) (plus : Bool) :
    ∑ j ∈ hardSupport (6*U/q), ∑ m ∈ (shortMBox M hM).points,
      ((samplingPoints (translatedBox q j N (by linarith) plus) m).card : ℝ)
      ≤ 90*U*N/q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hn : 0 < N := by linarith
  have hcard : ((hardSupport (6*U/q)).card : ℝ) ≤ 6*U/q := by
    simpa [hardSupport, Nat.card_Icc] using
      (Nat.floor_le (show 0 ≤ 6*U/(q : ℝ) by positivity))
  calc
    _ ≤ ∑ _j ∈ hardSupport (6*U/q), 15*N := by
      apply Finset.sum_le_sum
      intro j hj
      exact shortMTranslatedCount q j M N hq ((hardSupport_mem _ _).mp hj).1
        hM hMN hsmall plus
    _ = ((hardSupport (6*U/q)).card : ℝ)*(15*N) := by simp
    _ ≤ (6*U/q)*(15*N) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 90*U*N/q := by ring

/-! The dyadic comparison uses separate bounds for each of the three scales. -/

theorem finiteDyadicProduct
    (D Z H : Finset ℕ) (d z h : ℕ → ℝ) (blocks : ℕ → ℕ → ℕ → ℂ) (c : ℝ)
    (bound : ∀ i ∈ D, ∀ j ∈ Z, ∀ k ∈ H, ‖blocks i j k‖ ≤ c * d i * z j * h k) :
    ‖∑ i ∈ D, ∑ j ∈ Z, ∑ k ∈ H, blocks i j k‖ ≤
      c * (∑ i ∈ D, d i) * (∑ j ∈ Z, z j) * (∑ k ∈ H, h k) := by
  calc
    _ ≤ ∑ i ∈ D, ∑ j ∈ Z, ∑ k ∈ H, ‖blocks i j k‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      exact norm_sum_le _ _
    _ ≤ ∑ i ∈ D, ∑ j ∈ Z, ∑ k ∈ H, c * d i * z j * h k :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        Finset.sum_le_sum fun k hk => bound i hi j hj k hk
    _ = ∑ i ∈ D, ∑ j ∈ Z, (c * d i * z j) * (∑ k ∈ H, h k) := by
      simp only [Finset.mul_sum]
    _ = ∑ i ∈ D, (c * d i) * (∑ j ∈ Z, z j) * (∑ k ∈ H, h k) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]

structure MainDyadicData (q : ℕ) (b k C : ℝ) (offDiagonal : ℂ) where
  dIndices : Finset ℕ
  zIndices : Finset ℕ
  hIndices : Finset ℕ
  dWeight : ℕ → ℝ
  zWeight : ℕ → ℝ
  hWeight : ℕ → ℝ
  blocks : ℕ → ℕ → ℕ → ℂ
  remainder : ℂ
  decomposition : offDiagonal =
    (∑ i ∈ dIndices, ∑ j ∈ zIndices, ∑ k₀ ∈ hIndices, blocks i j k₀) + remainder
  dNonneg : ∀ i ∈ dIndices, 0 ≤ dWeight i
  zNonneg : ∀ j ∈ zIndices, 0 ≤ zWeight j
  hNonneg : ∀ h ∈ hIndices, 0 ≤ hWeight h
  dMass : (∑ i ∈ dIndices, dWeight i) ≤ C * rp (ell q) (k/2)
  zMass : (∑ j ∈ zIndices, zWeight j) ≤ C
  hMass : (∑ h ∈ hIndices, hWeight h) ≤ C * (heightScale q b)⁻¹
  blockBound : ∀ i ∈ dIndices, ∀ j ∈ zIndices, ∀ h ∈ hIndices,
    ‖blocks i j h‖ ≤ (C * (Real.log (ell q) / ell q)) * dWeight i * zWeight j * hWeight h
  remainderBound : ‖remainder‖ ≤ C * rp (ell q) (-1)

/-- The analytic input consists of the bounds from the three scale sums, the local
    centered block estimate, and an independent outer and local remainder estimate. -/
def MainDyadicSummationSpec (b k : ℝ) (offDiagonal : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ,
    ∀ q ≥ q₀, OddPrime q →
      1 ≤ Real.log (ell q) ∧ 1 < ell q ∧ Nonempty (MainDyadicData q b k C (offDiagonal q))

theorem mainOffDiagonal_of_dyadic (b k : ℝ) (h : MainRange b k)
    (offDiagonal : ℕ → ℂ) (hdyadic : MainDyadicSummationSpec b k offDiagonal) :
    MainOffDiagonalSpec b k offDiagonal := by
  obtain ⟨C, hC, q₀, hdata⟩ := hdyadic
  refine ⟨C^4+C, by positivity, q₀, ?_⟩
  intro q hq hprime
  obtain ⟨hlog, hL, ⟨v⟩⟩ := hdata q hq hprime
  let L := ell q
  have hLp : 0 < L := lt_trans zero_lt_one hL
  have hlp : 0 ≤ Real.log L / L := div_nonneg (by linarith) hLp.le
  have hz : 0 ≤ ∑ i ∈ v.zIndices, v.zWeight i := Finset.sum_nonneg v.zNonneg
  have hh : 0 ≤ ∑ i ∈ v.hIndices, v.hWeight i := Finset.sum_nonneg v.hNonneg
  have hscale : heightScale q b = rp L (-b) := rfl
  have hdn : 0 ≤ C * rp L (k/2) := mul_nonneg hC.le (Real.rpow_nonneg hLp.le _)
  have hp : rp L (-1) ≤ mainOffDiagonalError q b k := by
    have hdeg : (-1 : ℝ) ≤ b+k/2-1 := by linarith [h.1, h.2.2.1]
    change rp L (-1) ≤ rp L (b+k/2-1) * Real.log L
    exact (Real.rpow_le_rpow_of_exponent_le hL.le hdeg).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg hLp.le _) hlog)
  have hcomp : (C*(Real.log L/L))*(C*rp L (k/2))*C*(C*(heightScale q b)⁻¹) =
      C^4 * mainOffDiagonalError q b k := by
    unfold mainOffDiagonalError
    change (C*(Real.log L/L))*(C*rp L (k/2))*C*(C*(heightScale q b)⁻¹) =
      C^4 * (rp L (b+k/2-1) * Real.log L)
    rw [hscale, ← offDiagonalPower L b k hLp]
    ring
  rw [v.decomposition]
  calc
    _ ≤ ‖∑ i ∈ v.dIndices, ∑ j ∈ v.zIndices, ∑ h ∈ v.hIndices, v.blocks i j h‖ +
          ‖v.remainder‖ := norm_add_le _ _
    _ ≤ (C*(Real.log L/L))*(∑ i ∈ v.dIndices, v.dWeight i)*
          (∑ j ∈ v.zIndices, v.zWeight j)*(∑ h ∈ v.hIndices, v.hWeight h) +
          C * rp L (-1) :=
      add_le_add (finiteDyadicProduct _ _ _ _ _ _ _ _ v.blockBound) v.remainderBound
    _ ≤ (C*(Real.log L/L))*(C*rp L (k/2))*C*(C*(heightScale q b)⁻¹) +
          C * mainOffDiagonalError q b k := by
      have hleft := mul_le_mul_of_nonneg_left v.dMass (mul_nonneg hC.le hlp)
      have hmiddle := mul_le_mul hleft v.zMass hz (mul_nonneg (mul_nonneg hC.le hlp) hdn)
      have hright := mul_le_mul hmiddle v.hMass hh
        (mul_nonneg (mul_nonneg (mul_nonneg hC.le hlp) hdn) hC.le)
      exact add_le_add hright (mul_le_mul_of_nonneg_left hp hC.le)
    _ = _ := by rw [hcomp, add_mul]

/-- The full height-averaged reduction retains both the finite residue and the
    separate sums in the twist, product and aspect variables. -/
theorem oneSidedMoebiusMoment_of_blocks (w : ℝ → ℂ) (b k : ℝ)
    (hw : NormalizedEvenTest w) (hb : MainRange b k) (diagonal offDiagonal : ℕ → ℂ)
    (afe : HeightAFESpec w b k diagonal offDiagonal)
    (hdiag : FiniteDiagonalExpansionSpec w b diagonal)
    (hblocks : MainDyadicSummationSpec b k offDiagonal) :
    MainMomentConclusion w b k :=
  oneSidedMoebiusMoment_of_finiteResidue w b k hw hb diagonal offDiagonal afe hdiag
    (mainOffDiagonal_of_dyadic b k hb offDiagonal hblocks)

theorem shiftErrorAtLength (q : ℕ) (η δ ε : ℝ) (hq : 0 < q) :
    shiftMomentError q (rp q (1+δ)) η ε =
      rp q (-η*(1+δ)+ε) + rp q (-η+δ*(1/2-η)+ε) + rp q (-η+ε) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  change (q : ℝ)^ε * (((q : ℝ)^(1+δ))^(-η) +
      (q : ℝ)^(-1/2 : ℝ)*(((q : ℝ)^(1+δ))^(1/2-η)) + (q : ℝ)^(-η)) =
    (q : ℝ)^(-η*(1+δ)+ε) + (q : ℝ)^(-η+δ*(1/2-η)+ε) + (q : ℝ)^(-η+ε)
  rw [← Real.rpow_mul hqR.le, ← Real.rpow_mul hqR.le, mul_add, mul_add,
    ← Real.rpow_add hqR, ← Real.rpow_add hqR, ← Real.rpow_add hqR, ← Real.rpow_add hqR]
  ring_nf

theorem fixedShiftPowerBound (η δ : ℝ)
    (hη : 0 < η ∧ η < 1/2) (hδ : 0 ≤ δ ∧ δ < 2*η/(1-2*η)) :
    ∃ ε α : ℝ, 0 < ε ∧ 0 < α ∧ ∀ q : ℕ, 1 ≤ q →
      shiftMomentError q (rp q (1+δ)) η ε ≤ 3 * rp q (-α) := by
  obtain ⟨e, he, h₁, h₂, h₃⟩ := positiveShiftSaving η δ hη hδ
  let a := min (η*(1+δ)-e) (min (η-δ*(1/2-η)-e) (η-e))
  have ha : 0 < a := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have ha₁ : a ≤ η*(1+δ)-e := min_le_left _ _
  have ha₂ : a ≤ η-δ*(1/2-η)-e := le_trans (min_le_right _ _) (min_le_left _ _)
  have ha₃ : a ≤ η-e := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨e, a, he, ha, fun q hq => ?_⟩
  rw [shiftErrorAtLength q η δ e (by omega)]
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hA : rp q (-η*(1+δ)+e) ≤ rp q (-a) :=
    Real.rpow_le_rpow_of_exponent_le hqR (by linarith)
  have hB : rp q (-η+δ*(1/2-η)+e) ≤ rp q (-a) :=
    Real.rpow_le_rpow_of_exponent_le hqR (by linarith)
  have hC : rp q (-η+e) ≤ rp q (-a) :=
    Real.rpow_le_rpow_of_exponent_le hqR (by linarith)
  linarith

theorem sieveMassAtLeastHalf (s : Finset ℕ) (weight : ℕ → ℝ) (Q : ℝ)
    (hQ : 1 < Q) (hweight : ∀ n ∈ s, 0 ≤ weight n)
    (hn : ∀ n ∈ s, 1 ≤ n)
    (hmoment : ∑ n ∈ s, weight n * Real.log (n : ℝ) ≤
      Real.log Q * ((∑ n ∈ s, weight n)/2)) :
    (∑ n ∈ s, weight n)/2 ≤ ∑ n ∈ s.filter (fun n : ℕ => (n : ℝ) ≤ Q), weight n := by
  classical
  let s₁ := s.filter (fun n : ℕ => (n : ℝ) ≤ Q)
  let s₂ := s.filter (fun n : ℕ => ¬(n : ℝ) ≤ Q)
  have hp : 0 < Real.log Q := Real.log_pos hQ
  have ht :
      Real.log Q * (∑ n ∈ s₂, weight n) ≤ ∑ n ∈ s₂, weight n * Real.log (n : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hmem
    have h := (Finset.mem_filter.mp hmem)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (le_of_lt (lt_of_not_ge h.2)))
      (hweight n h.1)
  have hsub :
      (∑ n ∈ s₂, weight n * Real.log (n : ℝ)) ≤ ∑ n ∈ s, weight n * Real.log (n : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro n hn₀ _
    exact mul_nonneg (hweight n hn₀) (Real.log_nonneg (by exact_mod_cast hn n hn₀))
  have hlarge : (∑ n ∈ s₂, weight n) ≤ (∑ n ∈ s, weight n)/2 :=
    le_of_mul_le_mul_left (ht.trans (hsub.trans hmoment)) hp
  have heq : (∑ n ∈ s₁, weight n) + (∑ n ∈ s₂, weight n) = ∑ n ∈ s, weight n :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  change (∑ n ∈ s, weight n)/2 ≤ ∑ n ∈ s₁, weight n
  linarith

section SieveArithmetic

open Finset

noncomputable section

/-- The Möbius function with values in the complex numbers. -/
abbrev mobC (d : ℕ) : ℂ := (ArithmeticFunction.moebius d : ℂ)

/-- The number of primes from the selected set that divide the original integer. -/
def primeCount (primes : Finset ℕ) (n : ℕ) : ℕ :=
  (primes.filter fun p => p ∣ n).card

/-- The Ramaré coefficient after a prime factor has been removed. -/
def ramareCoeff (primes : Finset ℕ) (m : ℕ) : ℂ :=
  mobC m / (1 + (primeCount primes m : ℂ))

/-- Original integers having none of the selected prime factors. -/
def ramareSifted (s primes : Finset ℕ) : Finset ℕ :=
  s.filter fun d => primeCount primes d = 0

/-- Positive quotients whose products lie in the original hard support. -/
def ramareFactors (s : Finset ℕ) (p : ℕ) : Finset ℕ :=
  (s.filter fun d => p ∣ d).image (fun d => d / p)

/-- Exact correction for extending the prime-factor sum to quotients divisible by that prime. -/
def ramareCorrection (s primes : Finset ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ p ∈ primes, ∑ m ∈ (ramareFactors s p).filter (fun m => p ∣ m),
    ramareCoeff primes m * f (p * m)

private theorem primeCount_mul {primes : Finset ℕ} (hpr : ∀ p ∈ primes, p.Prime)
    {p m : ℕ} (hp : p ∈ primes) (hpm : ¬ p ∣ m) :
    primeCount primes (p * m) = 1 + primeCount primes m := by
  classical
  have heq : primes.filter (fun v => v ∣ p * m) =
      insert p (primes.filter fun v => v ∣ m) := by
    ext v
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hv, hd⟩
      rcases (hpr v hv).dvd_mul.mp hd with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq (hpr v hv) (hpr p hp)).mp h)
      · exact Or.inr ⟨hv, h⟩
    · rintro (rfl | ⟨hv, hd⟩)
      · exact ⟨hp, dvd_mul_right _ _⟩
      · exact ⟨hv, dvd_mul_of_dvd_right hd _⟩
  unfold primeCount
  rw [heq, card_insert_of_notMem (by simp [hpm])]
  omega

private theorem mobC_mul_prime {p m : ℕ} (hp : p.Prime) :
    (if p ∣ m then 0 else -mobC m) = mobC (p * m) := by
  classical
  by_cases hpm : p ∣ m
  · have hsq : ¬ Squarefree (p * m) := fun h =>
      (Nat.squarefree_iff_prime_squarefree.mp h p hp) (Nat.mul_dvd_mul_left p hpm)
    simp [hpm, mobC, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
  · have hc : p.Coprime m := hp.coprime_iff_not_dvd.mpr hpm
    simp [hpm, mobC, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
      ArithmeticFunction.moebius_apply_prime hp]

private theorem ramare_point (primes : Finset ℕ) (hpr : ∀ p ∈ primes, p.Prime)
    (d : ℕ) (f : ℕ → ℂ) :
    mobC d * f d = (if primeCount primes d = 0 then mobC d * f d else 0) -
      ∑ p ∈ primes.filter (fun p => p ∣ d),
        if p ∣ d / p then 0 else ramareCoeff primes (d / p) * f d := by
  classical
  by_cases hd : primeCount primes d = 0
  · have hs : primes.filter (fun p => p ∣ d) = ∅ := card_eq_zero.mp hd
    simp [hd, hs]
  · have hden : (primeCount primes d : ℂ) ≠ 0 := by exact_mod_cast hd
    have hterm : ∀ p ∈ primes.filter (fun p => p ∣ d),
        (if p ∣ d / p then 0 else ramareCoeff primes (d / p) * f d) =
          -(mobC d * f d / (primeCount primes d : ℂ)) := by
      intro p hp
      obtain ⟨hpp, hpd⟩ := mem_filter.mp hp
      have hprod : p * (d / p) = d := Nat.mul_div_cancel' hpd
      have hμ := mobC_mul_prime (m := d / p) (hpr p hpp)
      rw [hprod] at hμ
      by_cases hpm : p ∣ d / p
      · simp [hpm] at hμ
        simp [hpm, ← hμ]
      · have hcnt := primeCount_mul hpr hpp hpm
        rw [hprod] at hcnt
        have hcnt' : (primeCount primes d : ℂ) =
            1 + (primeCount primes (d / p) : ℂ) := by exact_mod_cast hcnt
        simp only [ite_eq_right hpm] at hμ ⊢
        rw [ramareCoeff, ← hcnt', ← hμ]
        ring
    rw [ite_eq_right hd, sum_congr rfl hterm, sum_const]
    change mobC d * f d = 0 - (primeCount primes d : ℕ) •
      -(mobC d * f d / (primeCount primes d : ℂ))
    rw [nsmul_eq_mul]
    field_simp
    ring

private theorem ramare_reindex (s : Finset ℕ) {p : ℕ}
    (F : ℕ → ℕ → ℂ) :
    (∑ d ∈ s.filter (fun d => p ∣ d), F (d / p) d) =
      ∑ m ∈ ramareFactors s p, F m (p * m) := by
  classical
  rw [ramareFactors, sum_image]
  · exact sum_congr rfl fun d hd => by rw [Nat.mul_div_cancel' (mem_filter.mp hd).2]
  · intro d hd e he heq
    simpa [Nat.mul_div_cancel' (mem_filter.mp hd).2,
      Nat.mul_div_cancel' (mem_filter.mp he).2] using congrArg (p * ·) heq

/-- Ramaré's decomposition with the square-divisor correction as an exact sum. -/
theorem ramarePrimeSplit (s primes : Finset ℕ) (f : ℕ → ℂ)
    (hpr : ∀ p ∈ primes, p.Prime) :
    (∑ d ∈ s, mobC d * f d) =
      (∑ d ∈ ramareSifted s primes, mobC d * f d) -
      (∑ p ∈ primes, ∑ m ∈ ramareFactors s p, ramareCoeff primes m * f (p * m)) +
      ramareCorrection s primes f := by
  classical
  have hswap :
      (∑ d ∈ s, ∑ p ∈ primes.filter (fun p => p ∣ d),
        if p ∣ d / p then 0 else ramareCoeff primes (d / p) * f d) =
      ∑ p ∈ primes, ∑ m ∈ ramareFactors s p,
        if p ∣ m then 0 else ramareCoeff primes m * f (p * m) := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [← sum_filter]
    exact ramare_reindex s
      (fun m d => if p ∣ m then 0 else ramareCoeff primes m * f d)
  have hgood : (∑ p ∈ primes, ∑ m ∈ ramareFactors s p,
      if p ∣ m then 0 else ramareCoeff primes m * f (p * m)) +
      ramareCorrection s primes f =
      ∑ p ∈ primes, ∑ m ∈ ramareFactors s p, ramareCoeff primes m * f (p * m) := by
    unfold ramareCorrection
    simp_rw [sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro m _
    by_cases hm : p ∣ m <;> simp [hm]
  calc
    _ = ∑ d ∈ s, ((if primeCount primes d = 0 then mobC d * f d else 0) -
        ∑ p ∈ primes.filter (fun p => p ∣ d),
          if p ∣ d / p then 0 else ramareCoeff primes (d / p) * f d) :=
      sum_congr rfl fun d _ => ramare_point primes hpr d f
    _ = _ := by
      rw [sum_sub_distrib, hswap, ramareSifted, sum_filter, ← hgood]
      ring

private theorem ramare_product_mem {s : Finset ℕ} {p m : ℕ}
    (hm : m ∈ ramareFactors s p) : p * m ∈ s := by
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hm
  rw [Nat.mul_div_cancel' (mem_filter.mp hd).2]
  exact (mem_filter.mp hd).1

private theorem ramareCoeff_norm (primes : Finset ℕ) (m : ℕ) :
    ‖ramareCoeff primes m‖ ≤ 1 := by
  have hmu : ‖mobC m‖ ≤ 1 := by
    rcases ArithmeticFunction.moebius_eq_or m with h | h | h <;> simp [mobC, h]
  have hden : 1 ≤ ‖(1 : ℂ) + (primeCount primes m : ℂ)‖ := by
    have hc : (((1 + primeCount primes m : ℕ) : ℂ)) =
        1 + (primeCount primes m : ℂ) := by simp
    rw [← hc, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  rw [ramareCoeff, norm_div, div_le_iff₀ (zero_lt_one.trans_le hden), one_mul]
  exact hmu.trans hden

private theorem ramare_card_square {X : ℝ} {s : Finset ℕ} {p : ℕ}
    (hX : 0 ≤ X) (hs : ∀ d ∈ s, 1 ≤ d ∧ (d : ℝ) ≤ X) (hp : 0 < p) :
    (((ramareFactors s p).filter (fun m => p ∣ m)).card : ℝ) ≤
      X / (p : ℝ) ^ 2 := by
  classical
  let b : ℝ := X / (p : ℝ) ^ 2
  have hcard : ((ramareFactors s p).filter (fun m => p ∣ m)).card ≤
      (Icc 1 ⌊b⌋₊).card := by
    apply card_le_card_of_injOn (fun m => m / p)
    · intro m hm
      obtain ⟨hm', hpm⟩ := mem_filter.mp hm
      have hd := hs (p * m) (ramare_product_mem hm')
      have heq := Nat.mul_div_cancel' hpm
      have hk : 1 ≤ m / p := by
        have hmpos : 0 < m := Nat.pos_of_ne_zero fun hz => by simp [hz] at hd
        exact Nat.div_pos (Nat.le_of_dvd hmpos hpm) hp
      have hreal : ((m / p : ℕ) : ℝ) ≤ b := by
        have hprod : (p : ℝ) * ((m / p : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast heq
        have hpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
        have hd' : (p : ℝ) * (m : ℝ) ≤ X := by exact_mod_cast hd.2
        dsimp [b]
        apply (le_div_iff₀ (pow_pos hpos 2)).mpr
        rw [pow_two]
        calc
          _ = (p : ℝ) * ((p : ℝ) * ((m / p : ℕ) : ℝ)) := by ring
          _ ≤ X := by rw [hprod]; exact hd'
      exact mem_Icc.mpr ⟨hk, Nat.le_floor hreal⟩
    · intro m hm n hn heq
      have hm' := Nat.mul_div_cancel' (mem_filter.mp hm).2
      have hn' := Nat.mul_div_cancel' (mem_filter.mp hn).2
      exact hm'.symm.trans ((congrArg (p * ·) heq).trans hn')
  calc
    _ ≤ (⌊b⌋₊ : ℝ) := by exact_mod_cast (hcard.trans (by simp))
    _ ≤ b := Nat.floor_le (div_nonneg hX (sq_nonneg _))

/-- Square-divisor correction bounded by the finite selected-prime inverse-square sum. -/
theorem ramareSquareCorrectionBound (D : ℝ) (s primes : Finset ℕ) (f : ℕ → ℂ)
    (hD : 0 ≤ D) (hpr : ∀ p ∈ primes, p.Prime)
    (hs : ∀ d ∈ s, 1 ≤ d ∧ (d : ℝ) ≤ 2 * D) (F : ℝ) (hF : 0 ≤ F)
    (hf : ∀ d ∈ s, ‖f d‖ ≤ F) :
    ‖ramareCorrection s primes f‖ ≤
      2 * D * F * ∑ p ∈ primes, ((p : ℝ) ^ 2)⁻¹ := by
  classical
  unfold ramareCorrection
  apply (norm_sum_le _ _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  apply (norm_sum_le _ _).trans
  have hterm : ∀ m ∈ (ramareFactors s p).filter (fun m => p ∣ m),
      ‖ramareCoeff primes m * f (p * m)‖ ≤ F := by
    intro m hm
    rw [norm_mul]
    calc
      _ ≤ 1 * F := mul_le_mul (ramareCoeff_norm primes m)
        (hf _ (ramare_product_mem (mem_filter.mp hm).1)) (norm_nonneg _) zero_le_one
      _ = F := one_mul _
  calc
    _ ≤ ∑ _ ∈ (ramareFactors s p).filter (fun m => p ∣ m), F := sum_le_sum hterm
    _ = (((ramareFactors s p).filter (fun m => p ∣ m)).card : ℝ) * F := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * D / (p : ℝ) ^ 2) * F :=
      mul_le_mul_of_nonneg_right
        (ramare_card_square (mul_nonneg (by norm_num) hD) hs (hpr p hp).pos) hF
    _ = _ := by ring

/-- Extension of the finite square-divisor correction bound to all primes beyond the lower cutoff. -/
theorem ramareSquareCorrectionPrimeTail (D Z : ℝ) (s primes : Finset ℕ) (f : ℕ → ℂ)
    (hD : 0 ≤ D) (hpr : ∀ p ∈ primes, p.Prime ∧ Z ≤ (p : ℝ))
    (hs : ∀ d ∈ s, 1 ≤ d ∧ (d : ℝ) ≤ 2 * D) (F : ℝ) (hF : 0 ≤ F)
    (hf : ∀ d ∈ s, ‖f d‖ ≤ F) :
    ‖ramareCorrection s primes f‖ ≤ 2 * D * F * (∑' p : ℕ,
      if p.Prime ∧ Z ≤ (p : ℝ) then ((p : ℝ) ^ 2)⁻¹ else 0) := by
  classical
  let a : ℕ → ℝ := fun p =>
    if p.Prime ∧ Z ≤ (p : ℝ) then ((p : ℝ) ^ 2)⁻¹ else 0
  have hsum : Summable a := by
    have hb : Summable (fun p : ℕ => ((p : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    apply Summable.of_nonneg_of_le (g := a) _ _ hb
    · intro p
      dsimp [a]
      split_ifs <;> positivity
    · intro p
      dsimp [a]
      split_ifs
      · exact le_rfl
      · positivity
  have hem : ∀ p : ℕ, 0 ≤ a p := by
    intro p
    dsimp [a]
    split_ifs <;> positivity
  have hfin : (∑ p ∈ primes, ((p : ℝ)^2)⁻¹) = ∑ p ∈ primes, a p := by
    exact sum_congr rfl fun p hp => by simp [a, hpr p hp]
  refine (ramareSquareCorrectionBound D s primes f hD (fun p hp => (hpr p hp).1)
    hs F hF hf).trans ?_
  rw [hfin]
  exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun p _ => hem p))
    (mul_nonneg (mul_nonneg (by norm_num) hD) hF)

/-- The diagonal form of the finite Selberg quadratic form on a divisor-closed support. -/
theorem selbergQuadraticForm (A : Finset ℕ) (weights : ℕ → ℝ)
    (hpos : ∀ d ∈ A, 0 < d)
    (hdown : ∀ d ∈ A, ∀ v : ℕ, v ∣ d → v ∈ A) :
    (∑ v ∈ A, ∑ w ∈ A, weights v * weights w / (Nat.lcm v w : ℝ)) =
      ∑ u ∈ A, (Nat.totient u : ℝ) *
        (∑ v ∈ A.filter (fun v => u ∣ v), weights v / (v : ℝ)) ^ 2 := by
  classical
  have hlocal (v : ℕ) (hv : v ∈ A) (w : ℕ) (hw : w ∈ A) :
      weights v * weights w / (Nat.lcm v w : ℝ) =
      ∑ u ∈ A, if u ∣ v ∧ u ∣ w then
        (Nat.totient u : ℝ) * (weights v / (v : ℝ)) * (weights w / (w : ℝ)) else 0 := by
    have hgpos : 0 < Nat.gcd v w := Nat.gcd_pos_of_pos_left _ (hpos v hv)
    have hset : Nat.divisors (Nat.gcd v w) = A.filter (fun u => u ∣ v ∧ u ∣ w) := by
      ext u
      simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
      exact ⟨fun h => ⟨hdown v hv u h.1.1, h.1⟩, fun h => ⟨h.2, hgpos.ne'⟩⟩
    have htot : (∑ u ∈ A.filter (fun u => u ∣ v ∧ u ∣ w), (Nat.totient u : ℝ)) =
        (Nat.gcd v w : ℝ) := by
      rw [← hset]
      exact_mod_cast Nat.sum_totient (Nat.gcd v w)
    rw [← sum_filter, ← sum_mul, ← sum_mul, htot]
    have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast (hpos v hv).ne'
    have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast (hpos w hw).ne'
    have hl' : (Nat.lcm v w : ℝ) ≠ 0 := by
      exact_mod_cast Nat.lcm_ne_zero (hpos v hv).ne' (hpos w hw).ne'
    have hlcm : (Nat.gcd v w : ℝ) = (v : ℝ) * (w : ℝ) / (Nat.lcm v w : ℝ) :=
      (eq_div_iff hl').mpr (by exact_mod_cast Nat.gcd_mul_lcm v w)
    rw [hlcm]
    field_simp
  calc
    _ = ∑ v ∈ A, ∑ w ∈ A, ∑ u ∈ A,
        if u ∣ v ∧ u ∣ w then (Nat.totient u : ℝ) *
          (weights v / (v : ℝ)) * (weights w / (w : ℝ)) else 0 := by
      exact sum_congr rfl fun v hv => sum_congr rfl fun w hw => hlocal v hv w hw
    _ = ∑ v ∈ A, ∑ u ∈ A, ∑ w ∈ A,
        if u ∣ v ∧ u ∣ w then (Nat.totient u : ℝ) *
          (weights v / (v : ℝ)) * (weights w / (w : ℝ)) else 0 := by
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ u ∈ A, ∑ v ∈ A, ∑ w ∈ A,
        if u ∣ v ∧ u ∣ w then (Nat.totient u : ℝ) *
          (weights v / (v : ℝ)) * (weights w / (w : ℝ)) else 0 := by
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro u _
      simp only [pow_two, sum_filter]
      rw [mul_sum]
      simp_rw [mul_sum, sum_mul]
      apply sum_congr rfl
      intro v _
      rw [mul_sum]
      apply sum_congr rfl
      intro w _
      by_cases hv : u ∣ v
      · by_cases hw : u ∣ w
        · simp [hv, hw]
          ring
        · simp [hv, hw]
      · simp [hv]

/-- The square Selberg weight majorizes the coprimality indicator on integers. -/
theorem selbergSquare (A : Finset ℕ) (P n : ℕ) (weights : ℕ → ℝ)
    (hA : ∀ d ∈ A, d ∣ P) (hone : 1 ∈ A) (hw : weights 1 = 1) :
    (if n.Coprime P then (1 : ℝ) else 0) ≤
      (∑ v ∈ A.filter (fun v => v ∣ n), weights v) ^ 2 := by
  classical
  by_cases h : n.Coprime P
  · have hset : A.filter (fun v => v ∣ n) = {1} := by
      ext v
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hv, hvn⟩
        have hd : v ∣ n.gcd P := Nat.dvd_gcd hvn (hA v hv)
        rw [h.gcd_eq_one] at hd
        exact Nat.dvd_one.mp hd
      · rintro rfl
        exact ⟨hone, one_dvd n⟩
    rw [ite_eq_left h]
    simp [hset, hw]
  · simpa [h] using sq_nonneg (∑ v ∈ A.filter (fun v => v ∣ n), weights v)

/-- The Möbius function with values in the real numbers. -/
abbrev mobR (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℝ)

/-- The Selberg weights obtained by inversion on a finite divisor-closed support. -/
def selbergWeights (A : Finset ℕ) (y : ℕ → ℝ) (v : ℕ) : ℝ :=
  if v ∈ A then (v : ℝ) * ∑ d ∈ A.filter (fun d => v ∣ d), mobR (d / v) * y d else 0

private theorem mob_sum_quotient (n : ℕ) :
    (∑ v ∈ n.divisors, mobR (n / v)) = if n = 1 then 1 else 0 := by
  calc
    _ = ∑ x ∈ n.divisorsAntidiagonal, mobR x.1 :=
      (Nat.sum_divisorsAntidiagonal' (f := fun x _ => mobR x)).symm
    _ = ∑ v ∈ n.divisors, mobR v :=
      Nat.sum_divisorsAntidiagonal (f := fun x _ => mobR x)
    _ = _ := by
      change (∑ v ∈ n.divisors, (↑ArithmeticFunction.moebius : ArithmeticFunction ℝ) v) = _
      rw [← ArithmeticFunction.coe_mul_zeta_apply,
        ArithmeticFunction.coe_moebius_mul_coe_zeta]
      simp [ArithmeticFunction.one_apply]

private theorem selberg_mob_interval (A : Finset ℕ) (u d : ℕ) (hu : 0 < u)
    (hd : 0 < d) (hdA : d ∈ A) (hdown : ∀ v ∈ A, ∀ w : ℕ, w ∣ v → w ∈ A) :
    (∑ v ∈ A.filter (fun v => u ∣ v ∧ v ∣ d), mobR (d / v)) =
      if u = d then 1 else 0 := by
  classical
  by_cases hud : u ∣ d
  · have hdu := Nat.mul_div_cancel' hud
    have hnpos : 0 < d / u := Nat.div_pos (Nat.le_of_dvd hd hud) hu
    have heq : d / u = 1 ↔ u = d := by
      constructor
      · intro h
        simpa [h] using hdu
      · rintro rfl
        simp [Nat.div_self hu]
    have hreindex :
        (∑ t ∈ (d/u).divisors, mobR (d / u / t)) =
        ∑ v ∈ A.filter (fun v => u ∣ v ∧ v ∣ d), mobR (d / v) := by
      apply sum_bij (fun t _ => u * t)
      · intro t ht
        have htd : u * t ∣ d := hdu ▸ Nat.mul_dvd_mul_left u (Nat.dvd_of_mem_divisors ht)
        exact mem_filter.mpr ⟨hdown d hdA _ htd, dvd_mul_right _ _, htd⟩
      · intro t _ k _ he
        exact Nat.eq_of_mul_eq_mul_left hu he
      · intro v hv
        obtain ⟨_, huv, hvd⟩ := mem_filter.mp hv
        obtain ⟨t, rfl⟩ := huv
        have ht : t ∣ d / u := by
          rw [← hdu] at hvd
          exact (mul_dvd_mul_iff_left hu.ne').mp hvd
        exact ⟨t, Nat.mem_divisors.mpr ⟨ht, hnpos.ne'⟩, rfl⟩
      · intro t _
        rw [Nat.div_div_eq_div_mul]
    rw [← hreindex, mob_sum_quotient]
    simp [heq]
  · have hempty : A.filter (fun v => u ∣ v ∧ v ∣ d) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact hud ((mem_filter.mp hv).2.1.trans (mem_filter.mp hv).2.2)
    have hne : u ≠ d := fun hh => hud (hh ▸ dvd_rfl)
    simp [hempty, hne]

/-- Divisor inversion computes the auxiliary Selberg variable exactly. -/
theorem selbergWeights_invert (A : Finset ℕ) (y : ℕ → ℝ)
    (hpos : ∀ d ∈ A, 0 < d)
    (hdown : ∀ d ∈ A, ∀ v : ℕ, v ∣ d → v ∈ A) (u : ℕ) (hu : u ∈ A) :
    (∑ v ∈ A.filter (fun v => u ∣ v), selbergWeights A y v / (v : ℝ)) = y u := by
  classical
  calc
    _ = ∑ v ∈ A.filter (fun v => u ∣ v), ∑ d ∈ A.filter (fun d => v ∣ d),
        mobR (d / v) * y d := by
      apply sum_congr rfl
      intro v hv
      have hv' := (mem_filter.mp hv).1
      have hvc : (v : ℝ) ≠ 0 := by exact_mod_cast (hpos v hv').ne'
      rw [selbergWeights, ite_eq_left hv']
      field_simp
    _ = ∑ v ∈ A, ∑ d ∈ A, if u ∣ v ∧ v ∣ d then mobR (d / v) * y d else 0 := by
      simp only [sum_filter]
      apply sum_congr rfl
      intro v _
      by_cases hv : u ∣ v <;> simp [hv]
    _ = ∑ d ∈ A, (∑ v ∈ A.filter (fun v => u ∣ v ∧ v ∣ d), mobR (d / v)) * y d := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_mul]
      simp only [sum_filter]
    _ = _ := by
      rw [sum_congr rfl (fun d hd => congrArg (fun x => x * y d)
        (selberg_mob_interval A u d (hpos u hu) (hpos d hd) hd hdown))]
      simp only [ite_mul, one_mul, zero_mul]
      simp [hu]

/-- The mass of the finite Selberg support. -/
def selbergMass18 (A : Finset ℕ) : ℝ :=
  ∑ d ∈ A, (Nat.totient d : ℝ)⁻¹

/-- The optimizing auxiliary Selberg variables. -/
def selbergAux (A : Finset ℕ) (d : ℕ) : ℝ :=
  if d ∈ A then (ArithmeticFunction.moebius d : ℝ) /
    ((Nat.totient d : ℝ) * selbergMass18 A) else 0

/-- The mass is positive since the divisor support contains (1). -/
theorem selbergMass18_pos (A : Finset ℕ) (hone : 1 ∈ A) : 0 < selbergMass18 A := by
  have ha : (0 : ℝ) < (Nat.totient (1 : ℕ) : ℝ)⁻¹ := by simp
  unfold selbergMass18
  exact ha.trans_le (single_le_sum (f := fun d => (d.totient : ℝ)⁻¹)
    (fun d _ => inv_nonneg.mpr (Nat.cast_nonneg d.totient)) hone)

private theorem mobR_sq {d : ℕ} (hd : Squarefree d) : (mobR d)^2 = 1 := by
  have h := ArithmeticFunction.abs_moebius_eq_one_of_squarefree hd
  have hr : |mobR d| = 1 := by exact_mod_cast h
  rw [← sq_abs, hr, one_pow]

/-- Exact normalization of the optimizing weights and the inverse-mass quadratic form. -/
theorem selbergOptimal (A : Finset ℕ) (hone : 1 ∈ A)
    (hpos : ∀ d ∈ A, 0 < d) (hsf : ∀ d ∈ A, Squarefree d)
    (hdown : ∀ d ∈ A, ∀ v : ℕ, v ∣ d → v ∈ A) :
    selbergWeights A (selbergAux A) 1 = 1 ∧
    (∑ v ∈ A, ∑ w ∈ A, selbergWeights A (selbergAux A) v *
      selbergWeights A (selbergAux A) w / (Nat.lcm v w : ℝ)) = (selbergMass18 A)⁻¹ := by
  classical
  have hm := selbergMass18_pos A hone
  constructor
  · rw [selbergWeights, ite_eq_left hone]
    simp only [Nat.cast_one, one_mul, one_dvd, filter_true, Nat.div_one]
    calc
      _ = ∑ d ∈ A, (Nat.totient d : ℝ)⁻¹ / selbergMass18 A := by
        apply sum_congr rfl
        intro d hd
        rw [selbergAux, ite_eq_left hd]
        change mobR d * (mobR d / ((d.totient : ℝ) * selbergMass18 A)) =
          (d.totient : ℝ)⁻¹ / selbergMass18 A
        rw [← mul_div_assoc, ← pow_two, mobR_sq (hsf d hd), div_mul_eq_div_div, one_div]
      _ = _ := by rw [← sum_div]; change selbergMass18 A / selbergMass18 A = 1
                  exact div_self hm.ne'
  · rw [selbergQuadraticForm A _ hpos hdown]
    calc
      _ = ∑ u ∈ A, (Nat.totient u : ℝ)⁻¹ / selbergMass18 A ^ 2 := by
        apply sum_congr rfl
        intro u hu
        rw [selbergWeights_invert A _ hpos hdown u hu, selbergAux, ite_eq_left hu, div_pow]
        change (u.totient : ℝ) * (mobR u ^ 2 / (↑u.totient * selbergMass18 A)^2) =
          (u.totient : ℝ)⁻¹ / selbergMass18 A ^ 2
        rw [mobR_sq (hsf u hu)]
        have ht : (u.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (hpos u hu)).ne'
        field_simp
      _ = _ := by
        rw [← sum_div]; change selbergMass18 A / (selbergMass18 A)^2 = _
        field_simp

private theorem totient_divisor_sum_inv {v : ℕ} (hv : Squarefree v) :
    (∑ e ∈ v.divisors, (e.totient : ℝ)⁻¹) = (v : ℝ) / (v.totient : ℝ) := by
  have hvt : (v.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero hv.ne_zero)).ne'
  calc
    _ = ∑ e ∈ v.divisors, ((v / e).totient : ℝ) / (v.totient : ℝ) := by
      apply sum_congr rfl
      intro e he
      have heprod := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he)
      have hecop : e.Coprime (v/e) := Nat.coprime_of_squarefree_mul (by rwa [heprod])
      have htet : (v.totient : ℝ) = (e.totient : ℝ) * ((v / e).totient : ℝ) := by
        exact_mod_cast calc
          v.totient = (e * (v / e)).totient := congrArg Nat.totient heprod.symm
          _ = e.totient * (v / e).totient := Nat.totient_mul hecop
      have het : (e.totient : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_mem_divisors he)).ne'
      field_simp
      exact htet
    _ = _ := by
      rw [← sum_div]
      congr 1
      calc
        _ = ∑ x ∈ v.divisorsAntidiagonal, (x.1.totient : ℝ) :=
          (Nat.sum_divisorsAntidiagonal' (f := fun x _ => (x.totient : ℝ))).symm
        _ = ∑ e ∈ v.divisors, (e.totient : ℝ) :=
          Nat.sum_divisorsAntidiagonal (f := fun x _ => (x.totient : ℝ))
        _ = _ := by exact_mod_cast Nat.sum_totient v

private theorem gcd_of_selberg_factor {v j e : ℕ} (hc : v.Coprime j) (he : e ∣ v) :
    (j * e).gcd v = e := by
  obtain ⟨k, rfl⟩ := he
  have hcop : j.Coprime k := Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hc.symm
  rw [mul_comm j e, Nat.gcd_mul_left, hcop.gcd_eq_one, Nat.mul_one]

private theorem selberg_pair_mass (A : Finset ℕ) (v : ℕ) (hsf : ∀ d ∈ A, Squarefree d)
    (hdown : ∀ d ∈ A, ∀ u : ℕ, u ∣ d → u ∈ A) :
    (∑ u ∈ A.filter (fun u => v ∣ u), ∑ e ∈ v.divisors,
      ((u / v * e).totient : ℝ)⁻¹) ≤ selbergMass18 A := by
  classical
  let S := (A.filter (fun u => v ∣ u)) ×ˢ v.divisors
  let F : ℕ × ℕ → ℕ := fun p => (p.1 / v) * p.2
  have hsub : S.image F ⊆ A := by
    intro d hd
    obtain ⟨⟨u,e⟩, hpair, rfl⟩ := mem_image.mp hd
    obtain ⟨hu, he⟩ := mem_product.mp hpair
    obtain ⟨huA, hvu⟩ := mem_filter.mp hu
    apply hdown u huA
    change u / v * e ∣ u
    have hdvd : (u / v * e) ∣ (u / v * v) :=
      Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors he)
    rwa [Nat.div_mul_cancel hvu] at hdvd
  have hinj : Set.InjOn F S := by
    rintro ⟨u,e⟩ hp ⟨u',e'⟩ hp' heq
    obtain ⟨hu, he⟩ := mem_product.mp hp
    obtain ⟨hu', he'⟩ := mem_product.mp hp'
    obtain ⟨huA, hvu⟩ := mem_filter.mp hu
    obtain ⟨huA', hvu'⟩ := mem_filter.mp hu'
    have hprod : v * (u / v) = u := Nat.mul_div_cancel' hvu
    have hprod' : v * (u' / v) = u' := Nat.mul_div_cancel' hvu'
    have hcop : v.Coprime (u / v) := Nat.coprime_of_squarefree_mul (hprod.symm ▸ hsf u huA)
    have hcop' : v.Coprime (u' / v) := Nat.coprime_of_squarefree_mul (hprod'.symm ▸ hsf u' huA')
    change (u / v) * e = (u' / v) * e' at heq
    have hee : e = e' := by
      have h := congrArg (fun x => x.gcd v) heq
      rwa [gcd_of_selberg_factor hcop (Nat.dvd_of_mem_divisors he),
        gcd_of_selberg_factor hcop' (Nat.dvd_of_mem_divisors he')] at h
    subst e'
    have hd : u / v = u' / v := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mem_divisors he) heq
    exact Prod.ext (hprod.symm.trans ((congrArg (v * ·) hd).trans hprod')) rfl
  calc
    _ = ∑ p ∈ S, ((F p).totient : ℝ)⁻¹ := by simp [S, F, sum_product]
    _ = ∑ d ∈ S.image F, (d.totient : ℝ)⁻¹ := by rw [sum_image hinj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
      inv_nonneg.mpr (Nat.cast_nonneg d.totient)

/-- The optimizing weights have absolute value at most one. -/
theorem selbergOptimal_abs_le (A : Finset ℕ) (v : ℕ) (hone : 1 ∈ A)
    (hpos : ∀ d ∈ A, 0 < d) (hsf : ∀ d ∈ A, Squarefree d)
    (hdown : ∀ d ∈ A, ∀ u : ℕ, u ∣ d → u ∈ A) :
    |selbergWeights A (selbergAux A) v| ≤ 1 := by
  classical
  by_cases hv : v ∈ A
  · let U := A.filter (fun u => v ∣ u)
    let G := selbergMass18 A
    have hG : 0 < G := selbergMass18_pos A hone
    have hg : G ≠ 0 := hG.ne'
    have hsum (u : ℕ) (hu : u ∈ U) :
        (v : ℝ) * ((u.totient : ℝ) * G)⁻¹ =
          (∑ e ∈ v.divisors, ((u / v * e).totient : ℝ)⁻¹) / G := by
      obtain ⟨huA, hvu⟩ := mem_filter.mp hu
      have hjpos : 0 < u / v := Nat.div_pos (Nat.le_of_dvd (hpos u huA) hvu) (hpos v hv)
      have hprod := Nat.mul_div_cancel' hvu
      have hcop : v.Coprime (u / v) := Nat.coprime_of_squarefree_mul (hprod.symm ▸ hsf u huA)
      have ht : (u.totient : ℝ) = (v.totient : ℝ) * ((u / v).totient : ℝ) := by
        exact_mod_cast calc
          u.totient = (v * (u / v)).totient := congrArg Nat.totient hprod.symm
          _ = v.totient * (u / v).totient := Nat.totient_mul hcop
      have hvt : (v.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (hpos v hv)).ne'
      have hj : ((u / v).totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 hjpos).ne'
      have hsum' : (∑ e ∈ v.divisors, ((u / v * e).totient : ℝ)⁻¹) =
          ((u / v).totient : ℝ)⁻¹ * ∑ e ∈ v.divisors, (e.totient : ℝ)⁻¹ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro e he
        have hc : (u / v).Coprime e :=
          Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors he) hcop.symm
        rw [Nat.totient_mul hc, Nat.cast_mul, mul_inv]
      rw [hsum', totient_divisor_sum_inv (hsf v hv), ht]
      field_simp
    have hterm (u : ℕ) (hu : u ∈ U) :
        |mobR (u/v) * selbergAux A u| ≤ ((u.totient : ℝ) * G)⁻¹ := by
      have huA := (mem_filter.mp hu).1
      have hm : |mobR (u/v)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := u/v)
      have hμ : |mobR u| = 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree (hsf u huA)
      have ht : 0 ≤ (u.totient : ℝ) * G := mul_nonneg (Nat.cast_nonneg _) hG.le
      rw [selbergAux, ite_eq_left huA]
      change |mobR (u/v) * (mobR u / ((u.totient : ℝ) * G))| ≤ _
      rw [abs_mul, abs_div, hμ, abs_of_nonneg ht, one_div]
      exact mul_le_of_le_one_left (inv_nonneg.mpr ht) hm
    calc
      _ = (v : ℝ) * |∑ u ∈ U, mobR (u/v) * selbergAux A u| := by
        rw [selbergWeights, ite_eq_left hv, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ (v : ℝ) * ∑ u ∈ U, ((u.totient : ℝ) * G)⁻¹ :=
        mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm))
          (Nat.cast_nonneg _)
      _ = (∑ u ∈ U, ∑ e ∈ v.divisors, ((u / v * e).totient : ℝ)⁻¹) / G := by
        rw [mul_sum, sum_div]
        exact sum_congr rfl hsum
      _ ≤ 1 := (div_le_one hG).mpr (selberg_pair_mass A v hsf hdown)
  · simp [selbergWeights, hv]

/-- Positive divisors of the prime product up to the real Selberg cutoff. -/
def selbergSupport (P : ℕ) (Q : ℝ) : Finset ℕ :=
  (Icc 1 ⌊Q⌋₊).filter fun u => u ∣ P

/-- Membership uses the original real cutoff, including its right endpoint. -/
theorem mem_selbergSupport (P u : ℕ) (Q : ℝ) (hQ : 0 ≤ Q) :
    u ∈ selbergSupport P Q ↔ 1 ≤ u ∧ (u : ℝ) ≤ Q ∧ u ∣ P := by
  simp [selbergSupport, Nat.le_floor_iff hQ, and_assoc]

/-- Paper 18's normalized finite sieve on the truncated divisor support. -/
theorem selbergCutoffCertificate (P : ℕ) (Q : ℝ) (hP : Squarefree P) (hQ : 1 ≤ Q) :
    let A := selbergSupport P Q
    let w := selbergWeights A (selbergAux A)
    0 < selbergMass18 A ∧ w 1 = 1 ∧ (∀ v : ℕ, |w v| ≤ 1) ∧
    (∑ v ∈ A, ∑ u ∈ A, w v * w u / (Nat.lcm v u : ℝ)) = (selbergMass18 A)⁻¹ ∧
    ∀ n : ℕ, (if n.Coprime P then (1 : ℝ) else 0) ≤
      (∑ v ∈ A.filter (fun v => v ∣ n), w v) ^ 2 := by
  classical
  let A := selbergSupport P Q
  have hQ' : 0 ≤ Q := zero_le_one.trans hQ
  have hm : ∀ u : ℕ, u ∈ A ↔ 1 ≤ u ∧ (u : ℝ) ≤ Q ∧ u ∣ P :=
    fun u => mem_selbergSupport P u Q hQ'
  have h1 : 1 ∈ A := (hm 1).mpr ⟨le_rfl, by exact_mod_cast hQ, one_dvd P⟩
  have hpos : ∀ u ∈ A, 0 < u := fun u hu => (hm u).mp hu |>.1
  have hdiv : ∀ u ∈ A, u ∣ P := fun u hu => (hm u).mp hu |>.2.2
  have hsf : ∀ u ∈ A, Squarefree u := fun u hu => hP.squarefree_of_dvd (hdiv u hu)
  have hdown : ∀ u ∈ A, ∀ v : ℕ, v ∣ u → v ∈ A := by
    intro u hu v hv
    have hvp : 0 < v := Nat.pos_of_dvd_of_pos hv (hpos u hu)
    have hle : (v : ℝ) ≤ (u : ℝ) := by exact_mod_cast Nat.le_of_dvd (hpos u hu) hv
    exact (hm v).mpr ⟨hvp, hle.trans ((hm u).mp hu).2.1, hv.trans (hdiv u hu)⟩
  have hop := selbergOptimal A h1 hpos hsf hdown
  exact ⟨selbergMass18_pos A h1, hop.1,
    fun v => selbergOptimal_abs_le A v h1 hpos hsf hdown, hop.2,
    fun n => selbergSquare A P n _ hdiv h1 hop.1⟩

/-- A positive envelope with the scale in the regularizing term. -/
def sqrtEnvelope (z : ℝ) (v : ℂ) : ℝ := Real.sqrt (z ^ 2 + ‖v‖ ^ 2)

/-- The scale regularization preserves an (O(z)) bound on the envelope mass. -/
theorem sqrtEnvelope_bounds (z : ℝ) (v : ℂ) (hz : 0 ≤ z) :
    ‖v‖ ≤ sqrtEnvelope z v ∧ sqrtEnvelope z v ≤ z + ‖v‖ := by
  have ha : 0 ≤ z ^ 2 + ‖v‖ ^ 2 := by positivity
  have hs := Real.sq_sqrt ha
  have h0 := Real.sqrt_nonneg (z ^ 2 + ‖v‖ ^ 2)
  have h1 := norm_nonneg v
  unfold sqrtEnvelope
  constructor
  · by_contra! ht
    have hv : 0 < ‖v‖ := h0.trans_lt ht
    nlinarith [sq_nonneg z, mul_pos (sub_pos.mpr ht) (add_pos_of_pos_of_nonneg hv h0)]
  · by_contra! ht
    have hv : 0 < Real.sqrt (z ^ 2 + ‖v‖ ^ 2) := (add_nonneg hz h1).trans_lt ht
    nlinarith [mul_nonneg hz h1, mul_pos (sub_pos.mpr ht)
      (add_pos_of_pos_of_nonneg hv (add_nonneg hz h1))]

/-- Finite weighted means preserve the small rectangular scale in the positive envelope. -/
theorem weightedSievePreservesZ {α : Type*} (s : Finset α) (mass : α → ℝ)
    (f : α → ℂ) (z C : ℝ) (hz : 0 ≤ z)
    (hm : ∀ x ∈ s, 0 ≤ mass x) (hunit : ∑ x ∈ s, mass x = 1)
    (hf : (∑ x ∈ s, mass x * ‖f x‖) ≤ C * z) :
    (∑ x ∈ s, mass x * sqrtEnvelope z (f x)) ≤ (1 + C) * z := by
  calc
    _ ≤ ∑ x ∈ s, mass x * (z + ‖f x‖) :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (sqrtEnvelope_bounds z (f x) hz).2
        (hm x hx)
    _ = z + ∑ x ∈ s, mass x * ‖f x‖ := by
      simp_rw [mul_add, sum_add_distrib, ← sum_mul, hunit, one_mul]
    _ ≤ (1 + C) * z := by nlinarith

/-- Mass on one divisibility class, evaluated at the original integer samples. -/
def selbergDivisibleMass (samples : Finset ℕ) (H : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ n ∈ samples.filter (fun n => d ∣ n), H n

private theorem selberg_expand_weighted (A S : Finset ℕ) (weights H : ℕ → ℝ) :
    (∑ n ∈ S, H n * (∑ v ∈ A.filter (fun v => v ∣ n), weights v)^2) =
      ∑ v ∈ A, ∑ w ∈ A, weights v * weights w *
        selbergDivisibleMass S H (v.lcm w) := by
  classical
  calc
    _ = ∑ n ∈ S, ∑ v ∈ A, ∑ w ∈ A,
        if v.lcm w ∣ n then weights v * weights w * H n else 0 := by
      apply sum_congr rfl
      intro n _
      simp only [pow_two, sum_filter, Nat.lcm_dvd_iff]
      rw [← mul_assoc, mul_sum]
      apply sum_congr rfl
      intro v _
      rw [mul_sum, sum_mul]
      apply sum_congr rfl
      intro w _
      by_cases hv : v ∣ n
      · by_cases hw : w ∣ n
        · simp [hv, hw]
          ring
        · simp [hv, hw]
      · simp [hv]
    _ = ∑ v ∈ A, ∑ n ∈ S, ∑ w ∈ A,
        if v.lcm w ∣ n then weights v * weights w * H n else 0 := sum_comm
    _ = ∑ v ∈ A, ∑ w ∈ A, ∑ n ∈ S,
        if v.lcm w ∣ n then weights v * weights w * H n else 0 :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro v _
      apply sum_congr rfl
      intro w _
      simp only [selbergDivisibleMass, sum_filter, mul_sum]
      apply sum_congr rfl
      intro n _
      by_cases h : v.lcm w ∣ n <;> simp [h]

/-- The weighted finite sieve with additive local errors and the optimized main mass. -/
theorem weightedSelbergBound (P : ℕ) (Q : ℝ) (hP : Squarefree P) (hQ : 1 ≤ Q)
    (samples : Finset ℕ) (H : ℕ → ℝ) (hH : ∀ n ∈ samples, 0 ≤ H n)
    (mass E : ℝ)
    (hsample : ∀ v ∈ selbergSupport P Q, ∀ w ∈ selbergSupport P Q,
      |selbergDivisibleMass samples H (Nat.lcm v w) - mass / (Nat.lcm v w : ℝ)| ≤ E) :
    selbergDivisibleMass samples H 1 -
        (∑ n ∈ samples.filter (fun n => ¬ n.Coprime P), H n) ≤
      mass / selbergMass18 (selbergSupport P Q) +
        ((selbergSupport P Q).card : ℝ)^2 * E := by
  classical
  let A := selbergSupport P Q
  let w := selbergWeights A (selbergAux A)
  obtain ⟨_, _, hweights, hquad, hupper⟩ := selbergCutoffCertificate P Q hP hQ
  have hrow (v u : ℕ) (hv : v ∈ A) (hu : u ∈ A) :
      w v * w u * selbergDivisibleMass samples H (v.lcm u) ≤
        mass * (w v * w u / (v.lcm u : ℝ)) + E := by
    let d := v.lcm u
    let r := selbergDivisibleMass samples H d - mass / (d : ℝ)
    have hr : |r| ≤ E := hsample v hv u hu
    have he : w v * w u * r ≤ E := by
      calc
        _ ≤ |w v * w u * r| := le_abs_self _
        _ = |w v| * |w u| * |r| := by simp only [abs_mul]
        _ ≤ 1 * 1 * E := by
          gcongr
          · exact hweights v
          · exact hweights u
        _ = E := by ring
    calc
      _ = mass * (w v * w u / (v.lcm u : ℝ)) + w v * w u * r := by
        dsimp [r, d]
        ring
      _ ≤ _ := add_le_add (le_refl _) he
  calc
    _ = ∑ n ∈ samples, (if n.Coprime P then (1 : ℝ) else 0) * H n := by
      simp only [selbergDivisibleMass, one_dvd, filter_true, sum_filter, ← sum_sub_distrib]
      apply sum_congr rfl
      intro n _
      by_cases hn : n.Coprime P
      · rw [ite_eq_left hn]; simp [Nat.coprime_iff_gcd_eq_one.mp hn]
      · rw [ite_eq_right hn, ite_eq_left hn]; ring
    _ ≤ ∑ n ∈ samples, H n * (∑ v ∈ A.filter (fun v => v ∣ n), w v)^2 := by
      apply sum_le_sum
      intro n hn
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hupper n) (hH n hn)
    _ = ∑ v ∈ A, ∑ u ∈ A, w v * w u *
        selbergDivisibleMass samples H (v.lcm u) := selberg_expand_weighted A samples w H
    _ ≤ ∑ v ∈ A, ∑ u ∈ A, (mass * (w v * w u / (v.lcm u : ℝ)) + E) :=
      sum_le_sum fun v hv => sum_le_sum fun u hu => hrow v u hv hu
    _ = _ := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      change mass * (∑ v ∈ A, ∑ u ∈ A, w v * w u / (v.lcm u : ℝ)) +
        (A.card : ℝ) * ((A.card : ℝ) * E) = _
      rw [hquad]
      ring

end

end SieveArithmetic

end FareyGoldbach.OneSidedMoebiusMoment
