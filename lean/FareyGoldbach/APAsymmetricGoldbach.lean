import FareyGoldbach.AveragedRemainder
import FareyGoldbach.Defs
import FareyGoldbach.DyadicAssembly
import FareyGoldbach.MidscaleLocalizedParity
import FareyGoldbach.ModelAndRemainder
import FareyGoldbach.PrimeSums
import FareyGoldbach.SharpRankin
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.EulerProduct.Basic
import FareyGoldbach.MertensClassical
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Paper 8: asymmetric Goldbach in arithmetic progressions

This module proves the discrete, character, singular-series and Fourier
arguments used in Paper 8. The analytic inputs are quantified separately
from the conclusions on prime counts and exceptional sets.
-/

/-! ## Progression coordinates and genuine-prime convolution -/

open scoped BigOperators

namespace FareyGoldbach.APAsymmetricGoldbach

/-- Reduced residues in the canonical interval from zero through r minus one. -/
structure ReducedPair where
  r : ℕ
  hr : 0 < r
  b₁ : ℕ
  b₂ : ℕ
  hb₁ : b₁ < r
  hb₂ : b₂ < r
  hc₁ : Nat.Coprime b₁ r
  hc₂ : Nat.Coprime b₂ r

/-- The compatible even targets in the closed dyadic interval. -/
noncomputable def targets (P : ReducedPair) (X : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter
    (fun N => Even N ∧ N ≡ P.b₁ + P.b₂ [MOD P.r])

theorem mem_targets {P : ReducedPair} {X : ℝ} {N : ℕ} (hX : 0 ≤ X) :
    N ∈ targets P X ↔
      X ≤ (N : ℝ) ∧ (N : ℝ) ≤ 2 * X ∧ Even N ∧ N ≡ P.b₁ + P.b₂ [MOD P.r] := by
  classical
  simp only [targets, Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le,
    Nat.le_floor_iff (by positivity : 0 ≤ 2 * X), and_assoc]

/-- Weighted true-prime count with a real cutoff on the first prime. -/
noncomputable def sharpCount (P : ReducedPair) (M : ℝ) (N : ℕ) : ℝ := by
  classical
  exact ∑ p ∈ (Finset.Ico 1 N).filter (fun p : ℕ =>
      (p : ℝ) ≤ M ∧ p ≡ P.b₁ [MOD P.r] ∧ N - p ≡ P.b₂ [MOD P.r]),
    primeWeight p * primeWeight (N - p)

private theorem exists_target_residue (P : ReducedPair) :
    ∃ a : ℕ, Even a ∧ a ≡ P.b₁ + P.b₂ [MOD P.r] := by
  let s := P.b₁ + P.b₂
  by_cases hs : Even s
  · exact ⟨s, hs, Nat.ModEq.rfl⟩
  · have hr : Odd P.r := by
      rw [← Nat.not_even_iff_odd]
      intro her
      have hdiv := even_iff_two_dvd.mp her
      have h₁ := (P.hc₁.coprime_dvd_right hdiv).odd_of_right
      have h₂ := (P.hc₂.coprime_dvd_right hdiv).odd_of_right
      exact hs (h₁.add_odd h₂)
    refine ⟨s + P.r, (Nat.not_even_iff_odd.mp hs).add_odd hr, ?_⟩
    simp [s, Nat.ModEq, Nat.add_mod]

private theorem modEq_iff_int_dvd_sub {a n d : ℕ} :
    n ≡ a [MOD d] ↔ (d : ℤ) ∣ (n : ℤ) - a := by
  rw [Nat.modEq_iff_dvd, ← dvd_neg, neg_sub]

/-- Count an arbitrary congruence class in a closed real interval. -/
theorem residue_interval_card (d a : ℕ) (hd : 0 < d) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    |(((Finset.Icc ⌈u⌉₊ ⌊v⌋₊).filter (fun n => n ≡ a [MOD d])).card : ℝ) -
      (v - u) / (d : ℝ)| ≤ 2 := by
  classical
  let S := (Finset.Icc ⌈u⌉₊ ⌊v⌋₊).filter (fun n => n ≡ a [MOD d])
  have hmem (n : ℕ) : n ∈ S ↔ u ≤ (n : ℝ) ∧ (n : ℝ) ≤ v ∧ n ≡ a [MOD d] := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le,
      Nat.le_floor_iff (hu.trans huv), and_assoc]
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  change |(S.card : ℝ) - (v - u) / (d : ℝ)| ≤ 2
  let L := (u - (a : ℝ)) / (d : ℝ)
  let U := (v - (a : ℝ)) / (d : ℝ)
  let T : Finset ℤ := Finset.Icc ⌈L⌉ ⌊U⌋
  let coord (n : ℕ) : ℤ := ((n : ℤ) - a) / (d : ℤ)
  have hcoord {n : ℕ} (hn : n ≡ a [MOD d]) :
      (n : ℤ) = (a : ℤ) + (d : ℤ) * coord n := by
    obtain ⟨k, hk⟩ := modEq_iff_int_dvd_sub.mp hn
    dsimp [coord]
    have hcancel : ((d : ℤ) * k) / (d : ℤ) = k := by
      rw [mul_comm, Int.mul_ediv_cancel _ hdZ]
    rw [hk, hcancel]
    omega
  have hcoord_mem (n : ℕ) (hn : n ∈ S) : coord n ∈ T := by
    obtain ⟨h₁,h₂,h₃⟩ := (hmem n).mp hn
    have hcR : (n : ℝ) = (a : ℝ) + (d : ℝ) * (coord n : ℝ) := by
      exact_mod_cast hcoord h₃
    refine Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
    · exact (div_le_iff₀ hdR).mpr (by linarith)
    · exact (le_div_iff₀ hdR).mpr (by linarith)
  have hcard : (S).card = T.card := by
    refine Finset.card_bij (fun n _ => coord n) hcoord_mem ?_ ?_
    · intro n hn m hm heq
      have h₁ := hcoord ((hmem n).mp hn).2.2
      have h₂ := hcoord ((hmem m).mp hm).2.2
      rw [heq, ← h₂] at h₁
      exact_mod_cast h₁
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have hlo := (div_le_iff₀ hdR).mp (Int.ceil_le.mp hk'.1)
      have hhi := (le_div_iff₀ hdR).mp (Int.le_floor.mp hk'.2)
      let w : ℤ := (a : ℤ) + (d : ℤ) * k
      have hvR : (w : ℝ) = (a : ℝ) + (d : ℝ) * (k : ℝ) := by
        simp [w]
      have hv : 0 ≤ w := Int.cast_nonneg_iff.mp (by rw [hvR]; linarith)
      have hnZ : (w.toNat : ℤ) = w := Int.toNat_of_nonneg hv
      have hnR : (w.toNat : ℝ) = (w : ℝ) := by exact_mod_cast hnZ
      have hnmod : w.toNat ≡ a [MOD d] := modEq_iff_int_dvd_sub.mpr ⟨k, by
        rw [hnZ]
        dsimp [w]
        ring⟩
      refine ⟨w.toNat, (hmem _).mpr ⟨by rw [hnR, hvR]; linarith,
        by rw [hnR, hvR]; linarith, hnmod⟩, ?_⟩
      unfold coord
      rw [hnZ]
      have : w - (a : ℤ) = k * (d : ℤ) := by dsimp [w]; ring
      rw [this, Int.mul_ediv_cancel _ hdZ]
  have hlen : U - L = (v - u) / (d : ℝ) := by dsimp [L, U]; ring
  have hf₁ := Int.floor_le U
  have hf₂ := Int.lt_floor_add_one U
  have hc₁ := Int.le_ceil L
  have hc₂ := Int.ceil_lt_add_one L
  rw [hcard]
  by_cases hh : ⌈L⌉ ≤ ⌊U⌋ + 1
  · have hcount : (T.card : ℝ) = (⌊U⌋ : ℝ) + 1 - (⌈L⌉ : ℝ) := by
      exact_mod_cast Int.card_Icc_of_le ⌈L⌉ ⌊U⌋ hh
    rw [hcount, ← hlen]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hempty : T = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    have hdiffZ : ⌊U⌋ + 1 < ⌈L⌉ := by omega
    have hdiff : (⌊U⌋ : ℝ) + 1 < (⌈L⌉ : ℝ) := by exact_mod_cast hdiffZ
    rw [hempty, Finset.card_empty, Nat.cast_zero, ← hlen]
    exact abs_le.mpr ⟨by linarith, by nlinarith [div_nonneg (sub_nonneg.mpr huv) hdR.le]⟩

/-- The exact residue class and an error of at most two in its real dyadic count. -/
theorem targets_card (P : ReducedPair) {X : ℝ} (hX : 2 ≤ X) :
    ∃ a : ℕ,
      (∀ n : ℕ, n ∈ targets P X ↔
        X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X ∧ n ≡ a [MOD Nat.lcm 2 P.r]) ∧
      |((targets P X).card : ℝ) - X / (Nat.lcm 2 P.r : ℝ)| ≤ 2 := by
  classical
  obtain ⟨a, ha, ham⟩ := exists_target_residue P
  have hX0 : 0 ≤ X := by linarith
  have hequiv : ∀ n : ℕ, Even n ∧ n ≡ P.b₁ + P.b₂ [MOD P.r] ↔
      n ≡ a [MOD Nat.lcm 2 P.r] := by
    intro n
    rw [← Nat.modEq_and_modEq_iff_modEq_lcm]
    have ha0 : a ≡ 0 [MOD 2] := Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp ha)
    have hna0 : Even n ↔ n ≡ a [MOD 2] :=
      ⟨fun hn => (Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp hn)).trans ha0.symm,
       fun hn => even_iff_two_dvd.mpr (Nat.modEq_zero_iff_dvd.mp (hn.trans ha0))⟩
    exact and_congr hna0 ⟨fun hn => hn.trans ham.symm, fun hn => hn.trans ham⟩
  have hlcm : 0 < Nat.lcm 2 P.r := Nat.lcm_pos (by decide) P.hr
  have hmem (n : ℕ) :
      n ∈ targets P X ↔ X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X ∧ n ≡ a [MOD Nat.lcm 2 P.r] := by
    rw [mem_targets hX0, hequiv]
  refine ⟨a, hmem, ?_⟩
  have hset : targets P X =
      (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n => n ≡ a [MOD Nat.lcm 2 P.r]) := by
    ext n
    simp only [hmem, Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le,
      Nat.le_floor_iff (by positivity : 0 ≤ 2 * X), and_assoc]
  rw [hset]
  convert residue_interval_card (Nat.lcm 2 P.r) a hlcm hX0 (show X ≤ 2 * X by linarith) using 2
  ring

/-- The coordinate sum condition is precisely the original target equation. -/
theorem latticeCoordinate_add_iff (P : ReducedPair) (k₁ k₂ kN : ℤ) (N : ℕ)
    (hN : (P.r : ℤ) * kN + (P.b₁ : ℤ) + (P.b₂ : ℤ) = (N : ℤ)) :
    k₁ + k₂ = kN ↔
      ((P.r : ℤ) * k₁ + (P.b₁ : ℤ)) + ((P.r : ℤ) * k₂ + (P.b₂ : ℤ)) = (N : ℤ) := by
  have hr : (P.r : ℤ) ≠ 0 := by exact_mod_cast P.hr.ne'
  constructor
  · intro h
    rw [← hN, ← h]
    ring
  · intro h
    have hprod : (P.r : ℤ) * (k₁ + k₂) = (P.r : ℤ) * kN := by
      nlinarith
    exact mul_left_cancel₀ hr hprod

def progressionCoordinate (r b n : ℕ) : ℤ := ((n : ℤ) - b) / (r : ℤ)

private theorem progressionCoordinate_spec {r b n : ℕ} (hr : 0 < r)
    (hn : n ≡ b [MOD r]) :
    (r : ℤ) * progressionCoordinate r b n + (b : ℤ) = (n : ℤ) := by
  obtain ⟨k, hk⟩ := modEq_iff_int_dvd_sub.mp hn
  have hq : progressionCoordinate r b n = k := by
    rw [progressionCoordinate, hk, mul_comm, Int.mul_ediv_cancel _ (by exact_mod_cast hr.ne')]
  rw [hq]
  omega

/-- Relate the canonical residue to its first positive representative and first allowed index. -/
theorem progressionCoordinate_positiveRep {r b n : ℕ} (hr : 0 < r) (hb : b < r)
    (hn : 0 < n) (hnr : n ≡ b [MOD r]) :
    let a := if b = 0 then r else b
    let start : ℤ := if b = 0 then 1 else 0
    progressionCoordinate r b n = progressionCoordinate r a n + start ∧
      start ≤ progressionCoordinate r b n := by
  have hrZ : (0 : ℤ) < (r : ℤ) := Int.natCast_pos.mpr hr
  have hnZ : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hbZ : (b : ℤ) < (r : ℤ) := Int.ofNat_lt.mpr hb
  have hspec := progressionCoordinate_spec hr hnr
  by_cases h0 : b = 0
  · subst b
    dsimp
    have hr0 : r ≡ 0 [MOD r] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl r)
    have hR := progressionCoordinate_spec hr (hnr.trans hr0.symm)
    have heq : (r : ℤ) * progressionCoordinate r 0 n =
        (r : ℤ) * (progressionCoordinate r r n + 1) := by
      push_cast at hspec
      linarith [mul_add (r : ℤ) (progressionCoordinate r r n) 1]
    refine ⟨mul_left_cancel₀ hrZ.ne' heq, ?_⟩
    by_contra! h
    have hh : (r : ℤ) * progressionCoordinate r 0 n ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hrZ.le (by omega)
    omega
  · simp only [ite_eq_right h0, add_zero]
    refine ⟨trivial, ?_⟩
    by_contra! h
    have hh : (r : ℤ) * progressionCoordinate r b n ≤ -(r : ℤ) := by
      have hh' := mul_le_mul_of_nonneg_left (show progressionCoordinate r b n ≤ -1 by omega) hrZ.le
      simpa using hh'
    omega

private theorem integer_residue_interval_count (r a A B : ℕ) (hr : 0 < r) :
    ((Finset.Ioc A B).filter (fun n => n ≡ a [MOD r])).card =
      (⌊((B : ℝ) - a) / r⌋ - ⌊((A : ℝ) - a) / r⌋).toNat := by
  let S := (Finset.Ioc A B).filter (fun n => n ≡ a [MOD r])
  let lo := ⌊((A : ℝ) - a) / r⌋
  let hi := ⌊((B : ℝ) - a) / r⌋
  let T : Finset ℤ := Finset.Ioc lo hi
  have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hrZ : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  have hcard : S.card = T.card := by
    refine Finset.card_bij (fun n _ => progressionCoordinate r a n) ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnI,hnR⟩ := Finset.mem_filter.mp hn
      obtain ⟨hl,hh⟩ := Finset.mem_Ioc.mp hnI
      have hcoord : (r : ℝ) * (progressionCoordinate r a n : ℝ) + (a : ℝ) = (n : ℝ) := by
        exact_mod_cast (progressionCoordinate_spec hr hnR)
      have hleft : (A : ℝ) < n := Nat.cast_lt.mpr hl
      have hright : (n : ℝ) ≤ B := Nat.cast_le.mpr hh
      refine Finset.mem_Ioc.mpr ⟨Int.floor_lt.mpr ?_, Int.le_floor.mpr ?_⟩
      · exact (div_lt_iff₀ hrR).mpr (by linarith)
      · exact (le_div_iff₀ hrR).mpr (by linarith)
    · intro n hn m hm hnm
      have hleft := progressionCoordinate_spec hr (Finset.mem_filter.mp hn).2
      have hright := progressionCoordinate_spec hr (Finset.mem_filter.mp hm).2
      rw [hnm, hright] at hleft
      exact_mod_cast hleft.symm
    · intro k hk
      have hk' := Finset.mem_Ioc.mp hk
      have hlo := (div_lt_iff₀ hrR).mp (Int.floor_lt.mp hk'.1)
      have hhi := (le_div_iff₀ hrR).mp (Int.le_floor.mp hk'.2)
      let w : ℤ := (a : ℤ) + (r : ℤ) * k
      have hwR : (w : ℝ) = (a : ℝ) + (r : ℝ) * (k : ℝ) := by simp [w]
      have hA : 0 ≤ (A : ℝ) := Nat.cast_nonneg _
      have hw : 0 ≤ w := Int.cast_nonneg_iff.mp (by rw [hwR]; linarith)
      have hnZ : (w.toNat : ℤ) = w := Int.toNat_of_nonneg hw
      have hnR : (w.toNat : ℝ) = (w : ℝ) := by exact_mod_cast hnZ
      have hnmod : w.toNat ≡ a [MOD r] := modEq_iff_int_dvd_sub.mpr ⟨k, by
        rw [hnZ]
        dsimp [w]
        ring⟩
      have hleft : (A : ℝ) < w.toNat := by rw [hnR, hwR]; linarith
      have hright : (w.toNat : ℝ) ≤ B := by rw [hnR, hwR]; linarith
      refine ⟨w.toNat, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨Nat.cast_lt.mp hleft, Nat.cast_le.mp hright⟩, hnmod⟩, ?_⟩
      unfold progressionCoordinate
      rw [hnZ]
      have : w - (a : ℤ) = k * (r : ℤ) := by dsimp [w]; ring
      rw [this, Int.mul_ediv_cancel _ hrZ]
  exact hcard.trans (Int.card_Ioc lo hi)

noncomputable def dampedPrimeWeight (X : ℝ) (n : ℕ) : ℂ :=
  ((primeWeight n * Real.exp (-(n : ℝ) / X)) : ℝ)

/-- The finite prime generating function in progression coordinates. -/
noncomputable def dampedProgressionPolynomial (r b N : ℕ) (M X α : ℝ) : ℂ := by
  classical
  exact ∑ n ∈ (Finset.Ico 1 N).filter (fun n : ℕ => (n : ℝ) ≤ M ∧ n ≡ b [MOD r]),
    dampedPrimeWeight X n * e ((progressionCoordinate r b n : ℝ) * α)

/-- The coefficient of the damped progression product at the compatible integer index.
The two finite sums retain all possible positive summands of this coefficient. -/
private theorem dampedConv_coeff_finite (P : ReducedPair) (N : ℕ) (M X : ℝ) (kN : ℤ)
    (hN : (P.r : ℤ) * kN + (P.b₁ : ℤ) + (P.b₂ : ℤ) = (N : ℤ)) :
    (∫ α in (0 : ℝ)..1,
      dampedProgressionPolynomial P.r P.b₁ N M X α *
        dampedProgressionPolynomial P.r P.b₂ N N X α * e (-(kN : ℝ) * α)) =
      (Real.exp (-(N : ℝ) / X) : ℂ) * (sharpCount P M N : ℂ) := by
  classical
  let A := (Finset.Ico 1 N).filter (fun n : ℕ => (n : ℝ) ≤ M ∧ n ≡ P.b₁ [MOD P.r])
  let B := (Finset.Ico 1 N).filter (fun n : ℕ => (n : ℝ) ≤ N ∧ n ≡ P.b₂ [MOD P.r])
  let C := (Finset.Ico 1 N).filter (fun p : ℕ =>
      (p : ℝ) ≤ M ∧ p ≡ P.b₁ [MOD P.r] ∧ N - p ≡ P.b₂ [MOD P.r])
  let W (z : ℕ × ℕ) := dampedPrimeWeight X z.1 * dampedPrimeWeight X z.2
  let freq (z : ℕ × ℕ) :=
    progressionCoordinate P.r P.b₁ z.1 + progressionCoordinate P.r P.b₂ z.2 - kN
  have hmul (α : ℝ) :
      dampedProgressionPolynomial P.r P.b₁ N M X α *
        dampedProgressionPolynomial P.r P.b₂ N N X α * e (-(kN : ℝ) * α) =
      ∑ z ∈ A ×ˢ B, W z * e ((freq z : ℝ) * α) := by
    change ((∑ n ∈ A, _) * (∑ n ∈ B, _)) * _ = _
    rw [Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp [W, freq]
    push_cast
    rw [show ((progressionCoordinate P.r P.b₁ n : ℝ) +
      (progressionCoordinate P.r P.b₂ p : ℝ) - (kN : ℝ)) * α =
      (progressionCoordinate P.r P.b₁ n : ℝ) * α +
        (progressionCoordinate P.r P.b₂ p : ℝ) * α + (-(kN : ℝ) * α) by ring]
    rw [e_add, e_add]
    ring
  have hzero {z : ℕ × ℕ} (hz : z ∈ A ×ˢ B) : freq z = 0 ↔ z.1 + z.2 = N := by
    have h₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hz).1).2.2
    have h₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hz).2).2.2
    have hspec₁ := progressionCoordinate_spec P.hr h₁
    have hspec₂ := progressionCoordinate_spec P.hr h₂
    have hh := latticeCoordinate_add_iff P (progressionCoordinate P.r P.b₁ z.1)
      (progressionCoordinate P.r P.b₂ z.2) kN N hN
    rw [hspec₁, hspec₂] at hh
    rw [← Nat.cast_add, Nat.cast_inj] at hh
    simpa [freq, sub_eq_zero] using hh
  have hI (z : ℕ × ℕ) : IntervalIntegrable
      (fun α : ℝ => W z * e ((freq z : ℝ) * α)) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_e_mul (freq z : ℝ))).intervalIntegrable 0 1
  simp_rw [hmul, intervalIntegral_finset_sum (fun z _ => hI z),
    intervalIntegral.integral_const_mul, integral_e_int]
  have hfiltered : (∑ z ∈ A ×ˢ B, W z * (if freq z = 0 then 1 else 0)) =
      ∑ z ∈ (A ×ˢ B).filter (fun z : ℕ × ℕ => z.1 + z.2 = N), W z := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z hz => ?_
    by_cases h : z.1 + z.2 = N
    · simp [h, (hzero hz).mpr h]
    · simp [h, (hzero hz).not.mpr h]
  rw [hfiltered]
  change _ = _ * (↑(∑ p ∈ C, primeWeight p * primeWeight (N - p)) : ℂ)
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hzab, hsum⟩ := Finset.mem_filter.mp hz
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hzab
    obtain ⟨haI, haM, haR⟩ := Finset.mem_filter.mp ha
    have hbR := (Finset.mem_filter.mp hb).2.2
    have hsub : N - z.1 = z.2 := by omega
    exact Finset.mem_filter.mpr ⟨haI, haM, haR, hsub.symm ▸ hbR⟩
  · intro z hz z' hz' heq
    apply Prod.ext heq
    have hzN := (Finset.mem_filter.mp hz).2
    have hzN' := (Finset.mem_filter.mp hz').2
    omega
  · intro p hp
    obtain ⟨hpI, hpM, hpR, hNpR⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hpN⟩ := Finset.mem_Ico.mp hpI
    refine ⟨(p, N - p), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
      Finset.mem_filter.mpr ⟨hpI, hpM, hpR⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        Nat.cast_le.mpr (Nat.sub_le N p), hNpR⟩⟩, by simp; omega⟩
  · intro z hz
    have hzN := (Finset.mem_filter.mp hz).2
    have hsub : N - z.1 = z.2 := by omega
    have hex : -(z.1 : ℝ) / X + -(z.2 : ℝ) / X = -(N : ℝ) / X := by
      have hh : (z.1 : ℝ) + (z.2 : ℝ) = N := by exact_mod_cast hzN
      rw [← add_div, ← neg_add, hh]
    have hexC : -(z.1 : ℂ) / (X : ℂ) + -(z.2 : ℂ) / (X : ℂ) =
        -(N : ℂ) / (X : ℂ) := by exact_mod_cast hex
    simp only [W, dampedPrimeWeight, hsub]
    rw [← hexC, Complex.exp_add]
    push_cast
    ring

private noncomputable def dampedProgressionWeight (r b : ℕ) (X : ℝ)
    (keep : ℕ → Prop) (n : ℕ) : ℂ := by
  classical
  exact if 1 ≤ n ∧ n ≡ b [MOD r] ∧ keep n then dampedPrimeWeight X n else 0

/-- The prime generating series in progression coordinates, with an optional predicate cutoff. -/
noncomputable def dampedProgressionSeries (r b : ℕ) (X α : ℝ)
    (keep : ℕ → Prop) : ℂ :=
  ∑' n : ℕ, dampedProgressionWeight r b X keep n * e ((progressionCoordinate r b n : ℝ) * α)

private theorem summable_dampedProgressionWeight {X : ℝ} (hX : 0 < X)
    (r b : ℕ) (keep : ℕ → Prop) :
    Summable (fun n : ℕ => ‖dampedProgressionWeight r b X keep n‖) := by
  classical
  let v := Real.exp (-(1 / X))
  have hv0 : 0 < v := Real.exp_pos _
  have hv1 : ‖v‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hv0]
    dsimp only [v]
    rw [Real.exp_lt_one_iff]
    exact neg_neg_of_pos (one_div_pos.mpr hX)
  have hs : Summable (fun n : ℕ => (n : ℝ) * v ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hv1
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs
  unfold dampedProgressionWeight
  split
  · rename_i hvalid
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := hvalid.1; omega)
    have hp : 0 ≤ primeWeight n ∧ primeWeight n ≤ (n : ℝ) := by
      unfold primeWeight
      split
      · exact ⟨Real.log_nonneg (Nat.one_le_cast.mpr hvalid.1),
          (Real.log_le_sub_one_of_pos hn).trans (by linarith)⟩
      · exact ⟨le_rfl, hn.le⟩
    rw [dampedPrimeWeight, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hp.1 (Real.exp_pos _).le)]
    have heq : Real.exp (-(n : ℝ) / X) = v ^ n := by
      dsimp only [v]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hp.2 (pow_nonneg hv0.le n)
  · rw [norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hv0.le n)

private theorem integral_absolute_fourierSeries {ι : Type*} [Countable ι]
    (w : ι → ℂ) (ν : ι → ℤ) (hw : Summable (fun i => ‖w i‖)) :
    (∫ α in (0 : ℝ)..1, ∑' i, w i * e ((ν i : ℝ) * α)) =
      ∑' i, w i * (if ν i = 0 then 1 else 0) := by
  classical
  let μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
  let f (i : ι) (α : ℝ) := w i * e ((ν i : ℝ) * α)
  have hfI (i : ι) : IntervalIntegrable (f i) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_e_mul (ν i : ℝ))).intervalIntegrable 0 1
  have hfμ (i : ι) : MeasureTheory.Integrable (f i) μ := (hfI i).1
  have hn (i : ι) : (∫ α, ‖f i α‖ ∂μ) = ‖w i‖ := by
    change (∫ α, ‖f i α‖ ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) = _
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simp [f, norm_e, intervalIntegral.integral_const]
  have hs : Summable (fun i => ∫ α, ‖f i α‖ ∂μ) := by simpa only [hn] using hw
  have hf (i : ι) : (∫ α, f i α ∂μ) =
      w i * (if ν i = 0 then 1 else 0) := by
    change (∫ α, f i α ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) = _
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simp only [f, intervalIntegral.integral_const_mul, integral_e_int]
  rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫ α, (∑' i, f i α) ∂μ) = _
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hfμ hs]
  simp only [hf]

/-- The damped prime coefficient, obtained by absolute summability and Fourier orthogonality. -/
theorem dampedConv_coeff (P : ReducedPair) (N : ℕ) (M X : ℝ) (kN : ℤ) (hX : 0 < X)
    (hN : (P.r : ℤ) * kN + (P.b₁ : ℤ) + (P.b₂ : ℤ) = (N : ℤ)) :
    (∫ α in (0 : ℝ)..1,
      dampedProgressionSeries P.r P.b₁ X α (fun n => (n : ℝ) ≤ M) *
        dampedProgressionSeries P.r P.b₂ X α (fun _ => True) * e (-(kN : ℝ) * α)) =
      (Real.exp (-(N : ℝ) / X) : ℂ) * (sharpCount P M N : ℂ) := by
  classical
  let w₁ := dampedProgressionWeight P.r P.b₁ X (fun n => (n : ℝ) ≤ M)
  let w₂ := dampedProgressionWeight P.r P.b₂ X (fun _ => True)
  let W (z : ℕ × ℕ) := w₁ z.1 * w₂ z.2
  let ν (z : ℕ × ℕ) := progressionCoordinate P.r P.b₁ z.1 +
      progressionCoordinate P.r P.b₂ z.2 - kN
  let A := (Finset.Ico 1 N).filter (fun n : ℕ => (n : ℝ) ≤ M ∧ n ≡ P.b₁ [MOD P.r])
  let B := (Finset.Ico 1 N).filter (fun n : ℕ => (n : ℝ) ≤ N ∧ n ≡ P.b₂ [MOD P.r])
  have hs₁ : Summable (fun n => ‖w₁ n‖) := summable_dampedProgressionWeight hX _ _ _
  have hs₂ : Summable (fun n => ‖w₂ n‖) := summable_dampedProgressionWeight hX _ _ _
  have hsW : Summable (fun z => ‖W z‖) := hs₁.mul_norm hs₂
  have hphase (z : ℕ × ℕ) (α : ℝ) :
      e ((progressionCoordinate P.r P.b₁ z.1 : ℝ) * α) *
        e ((progressionCoordinate P.r P.b₂ z.2 : ℝ) * α) * e (-(kN : ℝ) * α) =
      e ((ν z : ℝ) * α) := by
    rw [← e_add, ← e_add]
    congr 1
    dsimp [ν]
    push_cast
    ring
  have hinfinite (α : ℝ) :
      dampedProgressionSeries P.r P.b₁ X α (fun n => (n : ℝ) ≤ M) *
        dampedProgressionSeries P.r P.b₂ X α (fun _ => True) * e (-(kN : ℝ) * α) =
        ∑' z, W z * e ((ν z : ℝ) * α) := by
    have hs₁α : Summable (fun n : ℕ =>
        ‖w₁ n * e ((progressionCoordinate P.r P.b₁ n : ℝ) * α)‖) := by
      simp only [norm_mul, norm_e, mul_one]; exact hs₁
    have hs₂α : Summable (fun n : ℕ =>
        ‖w₂ n * e ((progressionCoordinate P.r P.b₂ n : ℝ) * α)‖) := by
      simp only [norm_mul, norm_e, mul_one]; exact hs₂
    change ((∑' n : ℕ, w₁ n * _) * (∑' n : ℕ, w₂ n * _)) * _ = _
    rw [tsum_mul_tsum_of_summable_norm hs₁α hs₂α,
      ← ((hs₁α.mul_norm hs₂α).of_norm).tsum_mul_right]
    refine tsum_congr fun z => ?_
    rw [← hphase]
    dsimp [W]
    ring
  have hfinite (α : ℝ) :
      dampedProgressionPolynomial P.r P.b₁ N M X α *
        dampedProgressionPolynomial P.r P.b₂ N N X α * e (-(kN : ℝ) * α) =
        ∑ z ∈ A ×ˢ B, W z * e ((ν z : ℝ) * α) := by
    change ((∑ n ∈ A, _) * (∑ n ∈ B, _)) * _ = _
    rw [Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hnI,hnM,hnR⟩ := Finset.mem_filter.mp hn
    obtain ⟨hpI,_,hpR⟩ := Finset.mem_filter.mp hp
    dsimp [W, w₁, w₂, dampedProgressionWeight]
    rw [ite_eq_left ⟨(Finset.mem_Ico.mp hnI).1, hnR, hnM⟩,
      ite_eq_left ⟨(Finset.mem_Ico.mp hpI).1, hpR, trivial⟩, ← hphase]
    ring
  have hzero (z : ℕ × ℕ) (hz : z ∉ A ×ˢ B) :
      W z * (if ν z = 0 then 1 else 0) = 0 := by
    by_cases hf : ν z = 0
    · rw [ite_eq_left hf, mul_one]
      by_contra hW
      have hne₁ : w₁ z.1 ≠ 0 := fun hh => hW (by simp [W, hh])
      have hne₂ : w₂ z.2 ≠ 0 := fun hh => hW (by simp [W, hh])
      have hv₁ : 1 ≤ z.1 ∧ z.1 ≡ P.b₁ [MOD P.r] ∧ (z.1 : ℝ) ≤ M := by
        by_contra h
        exact hne₁ (by simp [w₁, dampedProgressionWeight, h])
      have hv₂ : 1 ≤ z.2 ∧ z.2 ≡ P.b₂ [MOD P.r] ∧ True := by
        by_contra h
        apply hne₂
        dsimp only [w₂, dampedProgressionWeight]
        rw [ite_eq_right h]
      have hs := (latticeCoordinate_add_iff P (progressionCoordinate P.r P.b₁ z.1)
        (progressionCoordinate P.r P.b₂ z.2) kN N hN).mp (by simpa [ν, sub_eq_zero] using hf)
      rw [progressionCoordinate_spec P.hr hv₁.2.1,
        progressionCoordinate_spec P.hr hv₂.2.1] at hs
      have hsN : z.1 + z.2 = N := by exact_mod_cast hs
      exact hz (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨
        Finset.mem_Ico.mpr ⟨hv₁.1, by omega⟩, hv₁.2.2, hv₁.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hv₂.1, by omega⟩,
          Nat.cast_le.mpr (by omega), hv₂.2.1⟩⟩)
    · simp [hf]
  have hI (z : ℕ × ℕ) : IntervalIntegrable (fun α : ℝ => W z * e ((ν z : ℝ) * α))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_e_mul (ν z : ℝ))).intervalIntegrable 0 1
  simp_rw [hinfinite, integral_absolute_fourierSeries W ν hsW]
  rw [tsum_eq_sum (s := A ×ˢ B) hzero]
  rw [← dampedConv_coeff_finite P N M X kN hN]
  simp_rw [hfinite, intervalIntegral_finset_sum (fun z _ => hI z),
    intervalIntegral.integral_const_mul, integral_e_int]

/-- Unit roots of the prescribed residue class. -/
noncomputable def powerResidueRoots (r b j : ℕ) [NeZero r] : Finset (ZMod r) := by
  classical
  exact Finset.univ.filter (fun u : ZMod r => IsUnit u ∧ u ^ j = (b : ZMod r))

/-- Exact partition of eligible integer bases into unit roots, with the prime-weight bound. -/
theorem primePowerMass_residue_roots {r b j A B : ℕ} [NeZero r]
    (hb : Nat.Coprime b r) (hj : 2 ≤ j) {V : ℝ} (hV : 0 < V) (hupper : (B : ℝ) ^ j ≤ V) :
    let S := (Finset.Ioc A B).filter (fun n : ℕ => n ^ j ≡ b [MOD r])
    let R := powerResidueRoots r b j
    let count (u : ZMod r) := (⌊((B : ℝ) - u.val) / r⌋ - ⌊((A : ℝ) - u.val) / r⌋).toNat
    S.card = ∑ u ∈ R, count u ∧
    (∑ p ∈ S, primeWeight p) ≤
      (Real.log V / (j : ℝ)) * ∑ u ∈ R, (count u : ℝ) := by
  classical
  let S := (Finset.Ioc A B).filter (fun n : ℕ => n ^ j ≡ b [MOD r])
  let R := powerResidueRoots r b j
  let count (u : ZMod r) := (⌊((B : ℝ) - u.val) / r⌋ - ⌊((A : ℝ) - u.val) / r⌋).toNat
  have hMap (n : ℕ) (hn : n ∈ S) : (n : ZMod r) ∈ R := by
    have hpower : (n : ZMod r) ^ j = (b : ZMod r) := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
      exact (Finset.mem_filter.mp hn).2
    have hunit : IsUnit (b : ZMod r) := by
      rw [← ZMod.coe_unitOfCoprime b hb]
      exact (ZMod.unitOfCoprime b hb).isUnit
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hpower⟩
    exact (isUnit_pow_iff (by omega : j ≠ 0)).mp (hpower ▸ hunit)
  have hFib (u : ZMod r) (hu : u ∈ R) :
      S.filter (fun n : ℕ => (n : ZMod r) = u) =
        (Finset.Ioc A B).filter (fun n : ℕ => (n : ZMod r) = u) := by
    refine Finset.Subset.antisymm (fun n hn => ?_) (fun n hn => ?_)
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1,
        (Finset.mem_filter.mp hn).2⟩
    · obtain ⟨hnI, hnEq⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hnI, ?_⟩, hnEq⟩
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, hnEq]
      exact (Finset.mem_filter.mp hu).2.2
  have hc : S.card = ∑ u ∈ R, count u := by
    rw [Finset.card_eq_sum_card_fiberwise hMap]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hFib u hu]
    have hfilters : (Finset.Ioc A B).filter (fun n : ℕ => (n : ZMod r) = u) =
        (Finset.Ioc A B).filter (fun n : ℕ => n ≡ u.val [MOD r]) := by
      ext n
      simp only [Finset.mem_filter, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    rw [hfilters]
    exact integer_residue_interval_count r u.val A B (Nat.pos_of_ne_zero (NeZero.ne _))
  have hw (p : ℕ) (hp : p ∈ S) : primeWeight p ≤ Real.log V / (j : ℝ) := by
    have hpI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    have hp_le : (p : ℝ) ≤ B := Nat.cast_le.mpr hpI.2
    have ht : (p : ℝ) ^ j ≤ V := (pow_le_pow_left₀ hp_pos.le hp_le j).trans hupper
    have hlog := (Real.log_le_log_iff (by positivity) hV).mpr ht
    rw [Real.log_pow] at hlog
    have hj_pos : (0 : ℝ) < j := by positivity
    have hbound : Real.log (p : ℝ) ≤ Real.log V / j :=
      (le_div_iff₀ hj_pos).mpr (by linarith)
    unfold primeWeight
    split
    · exact hbound
    · exact (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))).trans hbound
  refine ⟨hc, ?_⟩
  calc
    _ ≤ ∑ _p ∈ S, Real.log V / (j : ℝ) := Finset.sum_le_sum fun p hp => hw p hp
    _ = (Real.log V / (j : ℝ)) * (S.card : ℝ) := by
      simp [nsmul_eq_mul, mul_comm]
    _ = _ := by rw [hc]; push_cast; rfl

end FareyGoldbach.APAsymmetricGoldbach

/-! ## Shifted character coefficients and numerator projection -/

open scoped BigOperators

namespace FareyGoldbach.APAsymmetricGoldbach

/-- The normalized character coefficient in the translated progression coordinate. -/
noncomputable def shiftedCharCoeff (r q a b : ℕ) [NeZero (r * q)]
    (χ : DirichletCharacter ℂ (r * q)) : ℂ :=
  (1 / ((r * q).totient : ℂ)) *
    ∑ u ∈ charSupp r q b,
      e ((a : ℝ) * ((u.val : ℝ) - b) / ((r * q : ℕ) : ℝ)) * star (χ u)

theorem shiftedCharCoeff_eq (r q a b : ℕ) [NeZero (r * q)]
    (χ : DirichletCharacter ℂ (r * q)) :
    shiftedCharCoeff r q a b χ =
      e (-((a : ℝ) * b / ((r * q : ℕ) : ℝ))) * charCoeff r q a b χ := by
  unfold shiftedCharCoeff charCoeff charSupp
  conv_rhs =>
    rw [mul_left_comm, Finset.mul_sum]
  apply congrArg (((1 : ℂ) / ((r * q).totient : ℂ)) * ·)
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← mul_assoc, ← e_add]
  push_cast
  ring_nf

/-- The principal lattice coefficient vanishes on non-coprime Farey denominators. -/
theorem principalCoeff_cases {r q a b : ℕ} (hr : 0 < r) (hq : 0 < q) (hb : b < r)
    (ha : Nat.Coprime a q) (hbr : Nat.Coprime b r) [NeZero (r * q)] :
    (r : ℂ) * shiftedCharCoeff r q a b 1 =
      if Nat.Coprime q r then
        (r : ℂ) / (r.totient : ℂ) * (ArithmeticFunction.moebius q : ℂ) /
          (q.totient : ℂ) * e (-((a : ℝ) * (rInv r q : ℝ) * b / q))
      else 0 := by
  classical
  rw [shiftedCharCoeff_eq]
  by_cases hc : Nat.Coprime q r
  · rw [ite_eq_left hc, charCoeff_one_coprime hr hq hb ha hbr hc]
    ring
  · rw [ite_eq_right hc]
    have hg : 1 < Nat.gcd r q := by
      have hg0 : 0 < Nat.gcd r q := Nat.gcd_pos_of_pos_left q hr
      rw [Nat.Coprime, Nat.gcd_comm] at hc
      omega
    rw [charCoeff_one_eq_zero_of_one_lt_gcd r q a b hr hq ha hbr hg, mul_zero, mul_zero]

theorem shiftedCharCoeff_l1_le (r q a b : ℕ) (hr : 0 < r) (hq : 0 < q)
    (hb : Nat.Coprime b r) [NeZero (r * q)] :
    ∑ χ : DirichletCharacter ℂ (r * q), ‖shiftedCharCoeff r q a b χ‖ ≤
      Real.sqrt (((r * q).totient : ℝ) / ((Nat.gcd r q : ℝ) * (r.totient : ℝ))) := by
  simpa only [shiftedCharCoeff_eq, norm_mul, norm_e, one_mul]
    using charCoeff_l1_le_sharp r q a b hr hq hb

private theorem star_character_column_parseval {d : ℕ} (hd : 0 < d) [NeZero d]
    (v : DirichletCharacter ℂ d → ℂ) :
    (∑ u ∈ zmodUnitsFinset d, ‖∑ χ : DirichletCharacter ℂ d, star (χ u) * v χ‖ ^ 2) =
      (d.totient : ℝ) * ∑ χ : DirichletCharacter ℂ d, ‖v χ‖ ^ 2 := by
  classical
  let Δ (u : ZMod d) := ∑ χ : DirichletCharacter ℂ d, star (χ u) * v χ
  have ho (χ ψ : DirichletCharacter ℂ d) :
      ∑ u ∈ zmodUnitsFinset d, star (χ u) * ψ u =
        if χ = ψ then (d.totient : ℂ) else 0 := by
    calc
      _ = ∑ u ∈ zmodUnitsFinset d, (χ⁻¹ * ψ : DirichletCharacter ℂ d) u := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [MulChar.star_apply', MulChar.mul_apply]
      _ = _ := by
        rw [sum_dirichletChar_over_units]
        simp only [inv_mul_eq_one]
  have hv (ψ : DirichletCharacter ℂ d) :
      ∑ u ∈ zmodUnitsFinset d, Δ u * ψ u = (d.totient : ℂ) * v ψ := by
    calc
      _ = ∑ u ∈ zmodUnitsFinset d, ∑ χ : DirichletCharacter ℂ d,
          (star (χ u) * ψ u) * v χ := by
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [Δ]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun χ _ => mul_right_comm _ _ _
      _ = ∑ χ : DirichletCharacter ℂ d,
          ((if χ = ψ then (d.totient : ℂ) else 0) * v χ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [← Finset.sum_mul, ho]
      _ = _ := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hφ : (d.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd).ne'
  change (∑ u ∈ zmodUnitsFinset d, ‖Δ u‖ ^ 2) = _
  rw [mul_parseval_units hd, Finset.sum_congr rfl (fun ψ _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) (hv ψ))]
  simp_rw [norm_mul, Complex.norm_natCast, mul_pow, ← Finset.mul_sum]
  field_simp

/-- Equation (8), retaining only reduced numerators after complete additive orthogonality. -/
theorem numerator_projection_sq_le {r q b : ℕ} (hr : 0 < r) (hq : 0 < q) (hb : b < r)
    [NeZero (r * q)] (v : DirichletCharacter ℂ (r * q) → ℂ) :
    (∑ a ∈ coprimeClasses q,
      ‖∑ χ : DirichletCharacter ℂ (r * q), shiftedCharCoeff r q a b χ * v χ‖ ^ 2) ≤
      ((q : ℝ) / ((r * q).totient : ℝ)) *
        ∑ χ : DirichletCharacter ℂ (r * q), ‖v χ‖ ^ 2 := by
  classical
  let d := r * q
  let Δ (u : ZMod (r * q)) := ∑ χ : DirichletCharacter ℂ (r * q), star (χ u) * v χ
  let W (a : ℕ) :=
    ∑ u ∈ charSupp r q b, e ((a : ℝ) * (u.val / r : ℕ) / (q : ℝ)) * Δ u
  have hφ : (d.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.mul_pos hr hq)).ne'
  have hrep (a : ℕ) : (∑ χ : DirichletCharacter ℂ (r * q), shiftedCharCoeff r q a b χ * v χ) =
      (1 / (d.totient : ℂ)) * W a := by
    simp_rw [shiftedCharCoeff, mul_assoc, Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.mul_sum]
    congr 2
    have hrem : u.val % r = b := (Finset.mem_filter.mp hu).2.2.trans (Nat.mod_eq_of_lt hb)
    have hval : (u.val : ℝ) = b + (r : ℝ) * (u.val / r : ℕ) := by
      exact_mod_cast (by rw [← hrem]; exact (Nat.mod_add_div u.val r).symm :
        u.val = b + r * (u.val / r))
    rw [hval, Nat.cast_mul]
    field_simp [show (r : ℝ) ≠ 0 by exact_mod_cast hr.ne', show (q : ℝ) ≠ 0 by exact_mod_cast hq.ne']
    ring
  have hU : charSupp r q b ⊆ zmodUnitsFinset (r * q) := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩
  have hA : coprimeClasses q ⊆ Finset.range q := Finset.filter_subset _ _
  have hscale (a : ℕ) :
      ‖∑ χ : DirichletCharacter ℂ (r * q), shiftedCharCoeff r q a b χ * v χ‖ ^ 2 =
        (1 / (d.totient : ℝ)) ^ 2 * ‖W a‖ ^ 2 := by
    rw [hrep, norm_mul, norm_div, norm_one, Complex.norm_natCast, mul_pow]
  simp_rw [hscale, ← Finset.mul_sum]
  calc
    _ ≤ (1 / (d.totient : ℝ)) ^ 2 * ∑ a ∈ Finset.range q, ‖W a‖ ^ 2 :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => sq_nonneg _) (sq_nonneg _)
    _ = (1 / (d.totient : ℝ)) ^ 2 *
        ((q : ℝ) * ∑ u ∈ charSupp r q b, ‖Δ u‖ ^ 2) := by
      rw [show (∑ a ∈ Finset.range q, ‖W a‖ ^ 2) =
        (q : ℝ) * ∑ u ∈ charSupp r q b, ‖Δ u‖ ^ 2 from fixed_fiber_additive_parseval hr hq hb Δ]
    _ ≤ (1 / (d.totient : ℝ)) ^ 2 *
        ((q : ℝ) * ∑ u ∈ zmodUnitsFinset (r * q), ‖Δ u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hU fun _ _ _ => sq_nonneg _) (by positivity))
        (sq_nonneg _)
    _ = _ := by
      rw [show (∑ u ∈ zmodUnitsFinset (r * q), ‖Δ u‖ ^ 2) =
          (d.totient : ℝ) * ∑ χ : DirichletCharacter ℂ (r * q), ‖v χ‖ ^ 2 from
          star_character_column_parseval (Nat.mul_pos hr hq) v]
      change _ = (q : ℝ) / (d.totient : ℝ) * _
      field_simp

end FareyGoldbach.APAsymmetricGoldbach

/-! ## Singular series and absolute-tail moments -/

namespace FareyGoldbach.APAsymmetricGoldbach

open Filter
open scoped Topology BigOperators

noncomputable section

/-- The coefficient is supported on positive denominators coprime to the progression modulus. -/
def singularCoefficient (r N q : ℕ) : ℂ :=
  if 0 < q ∧ q.Coprime r then
    (ArithmeticFunction.moebius q : ℂ) ^ 2 * ramanujanSum q N / (q.totient : ℂ) ^ 2
  else 0

/-- The AP singular series, viewed as a real number. -/
def series (r N : ℕ) : ℝ :=
  (∑' q, singularCoefficient r N q).re

/-- The sum of absolute coefficients past the inclusive cutoff. -/
def absTail (r N Q : ℕ) : ℝ :=
  ∑' q : ℕ, if Q < q then ‖singularCoefficient r N q‖ else 0

/-- A full Euler factor, including the constant term. -/
def seriesLocalFactor (r N p : ℕ) : ℝ :=
  1 + localFactor r N p

@[simp] private lemma singularCoefficient_zero (r N : ℕ) :
    singularCoefficient r N 0 = 0 := by
  simp [singularCoefficient]

@[simp] private lemma singularCoefficient_one (r N : ℕ) :
    singularCoefficient r N 1 = 1 := by
  simp [singularCoefficient, ramanujanSum_one]

private lemma singularCoefficient_mul {r N u v : ℕ} (h : u.Coprime v) :
    singularCoefficient r N (u * v) =
      singularCoefficient r N u * singularCoefficient r N v := by
  by_cases hu : 0 < u
  · by_cases hv : 0 < v
    · have hcop : (u * v).Coprime r ↔ u.Coprime r ∧ v.Coprime r :=
        ⟨fun hh => ⟨hh.coprime_dvd_left (dvd_mul_right u v),
          hh.coprime_dvd_left (dvd_mul_left v u)⟩, fun hh => hh.1.mul_left hh.2⟩
      simp only [singularCoefficient, hu, hv, mul_pos hu hv, true_and, hcop]
      split_ifs with huv hur hvr
      · rw [ramanujanSum_mul_of_coprime hu hv h N,
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h,
          Nat.totient_mul h]
        push_cast
        ring
      all_goals first | (simp; done) | exact (by tauto : False).elim
    · have hv0 : v = 0 := Nat.eq_zero_of_not_pos hv
      simp [hv0]
  · have hu0 : u = 0 := Nat.eq_zero_of_not_pos hu
    simp [hu0]

private lemma singularCoefficient_prime (r N : ℕ) {p : ℕ} (hp : p.Prime) :
    singularCoefficient r N p = (localFactor r N p : ℂ) := by
  rw [localFactor_eq_complex hp]
  simp only [singularCoefficient, hp.pos, true_and]

private lemma singularCoefficient_pow_ge_two (r N : ℕ) {p j : ℕ}
    (hp : p.Prime) (hj : 2 ≤ j) :
    singularCoefficient r N (p ^ j) = 0 := by
  have hns : ¬ Squarefree (p ^ j) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    exact fun h => h p hp (by simpa [pow_two] using pow_dvd_pow p hj)
  simp [singularCoefficient, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]

/-- Absolute convergence for a positive target. -/
theorem series_summable (r N : ℕ) (hN : 0 < N) :
    Summable (fun q => ‖singularCoefficient r N q‖) := by
  classical
  apply summable_of_sum_range_le (c := 1 + Real.exp 8 *
      Real.exp (6 * Real.sqrt (Real.log (2 * (N : ℝ))))) (fun _ => norm_nonneg _)
  intro U
  let S := (Finset.range U).filter fun q => 2 ≤ q
  have hsplit : ∑ q ∈ Finset.range U, ‖singularCoefficient r N q‖ =
      (∑ q ∈ S, ‖singularCoefficient r N q‖) +
        ∑ q ∈ (Finset.range U).filter (fun q => ¬ 2 ≤ q), ‖singularCoefficient r N q‖ := by
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hs : ∑ q ∈ S, ‖singularCoefficient r N q‖ ≤
      Real.exp 8 * Real.exp (6 * Real.sqrt (Real.log (2 * (N : ℝ)))) := by
    have hS : S ⊆ Finset.Icc (1 + 1) U := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq1, hq2⟩
      exact Finset.mem_Icc.mpr ⟨hq2, (Finset.mem_range.mp hq1).le⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hS
      (fun q _ _ => norm_nonneg (singularCoefficient r N q))).trans ?_
    have hrewrite : ∑ q ∈ Finset.Icc (1 + 1) U, ‖singularCoefficient r N q‖ =
        ∑ q ∈ (Finset.Icc (1 + 1) U).filter (fun q => Nat.Coprime q r),
          ‖(ArithmeticFunction.moebius q : ℂ) ^ 2 * ramanujanSum q N /
            (q.totient : ℂ) ^ 2‖ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun q hq => ?_)
      have hqpos : 0 < q := by have := (Finset.mem_Icc.mp hq).1; omega
      simp only [singularCoefficient, hqpos, true_and]
      split_ifs <;> simp
    rw [hrewrite]
    simpa using (rankin_tail_bound (r := r) (n := N) (P := 1) (M := U) hN (by decide))
  have hsmall : ∑ q ∈ (Finset.range U).filter (fun q => ¬ 2 ≤ q),
      ‖singularCoefficient r N q‖ ≤ 1 := by
    calc
      _ ≤ ∑ q ∈ Finset.range 2, ‖singularCoefficient r N q‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun q hq => Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp hq).2))
          (fun q _ _ => norm_nonneg _)
      _ = 1 := by
        rw [show Finset.range 2 = {0, 1} by decide]
        simp
  rw [hsplit]
  linarith

private lemma singularCoefficient_prime_tsum (r N : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑' j : ℕ, singularCoefficient r N (p ^ j)) =
       (seriesLocalFactor r N p : ℂ) := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · rw [show Finset.range 2 = {0, 1} by decide]
    simp [seriesLocalFactor, singularCoefficient_prime r N hp]
  · intro j hj
    exact singularCoefficient_pow_ge_two r N hp
      (le_of_not_gt (fun h => hj (Finset.mem_range.mpr h)))

/-- The singular series is the genuine infinite product of the real local factors. -/
theorem series_eulerFactor (r N : ℕ) (hN : 0 < N) :
    HasProd (fun p : Nat.Primes => seriesLocalFactor r N p) (series r N) := by
  have h := EulerProduct.eulerProduct_hasProd (f := singularCoefficient r N)
    (singularCoefficient_one r N) (fun hcop => singularCoefficient_mul hcop)
    (series_summable r N hN) (singularCoefficient_zero r N)
  have h' : HasProd (fun p : Nat.Primes => (seriesLocalFactor r N p : ℂ))
      (∑' q, singularCoefficient r N q) := by
    convert h using 2 with p
    exact (singularCoefficient_prime_tsum r N p.property).symm
  have hre := Complex.continuous_re.continuousAt.tendsto.comp h'
  unfold HasProd
  simpa only [Function.comp_def, ← Complex.ofReal_prod, Complex.ofReal_re, series] using hre

theorem series_local_two_evenModulus (r N : ℕ) (hr : Even r) :
    seriesLocalFactor r N 2 = 1 := by
  simp [seriesLocalFactor, localFactor, hr.two_dvd]

theorem series_local_two_oddModulus (r N : ℕ) (hr : Odd r) (hN : Even N) :
    seriesLocalFactor r N 2 = 2 := by
  norm_num [seriesLocalFactor, localFactor, hr.not_two_dvd_nat, hN.two_dvd]

private lemma series_tendsto_partialProducts (r N : ℕ) (hN : 0 < N) :
    Tendsto (fun U : ℕ => ∏ p ∈ (Finset.Icc 1 U).filter Nat.Prime,
      seriesLocalFactor r N p) atTop (𝓝 (series r N)) := by
  have hinput : HasProd (seriesLocalFactor r N ∘ Subtype.val
      : {p : ℕ | p.Prime} → ℝ) (series r N) := series_eulerFactor r N hN
  have h := (hasProd_subtype_iff_mulIndicator.mp hinput).tendsto_prod_nat
  have hadd : Tendsto (fun U : ℕ => U + 1) atTop atTop := by
    exact tendsto_add_atTop_nat 1
  convert h.comp hadd using 1
  funext U
  change (∏ p ∈ (Finset.Icc 1 U).filter Nat.Prime, seriesLocalFactor r N p) =
    ∏ p ∈ Finset.range (U + 1), Set.mulIndicator {p : ℕ | p.Prime}
      (seriesLocalFactor r N) p
  have hprod := Finset.prod_mulIndicator_eq_prod_filter (Finset.range (U + 1))
    (fun _ : ℕ => seriesLocalFactor r N) (fun _ => {p : ℕ | p.Prime}) (fun p => p)
  rw [hprod]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨⟨h.2.pos, by omega⟩, h.2⟩⟩

private lemma localFactor_two_mul_of_odd_prime (r N : ℕ) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    seriesLocalFactor (2 * r) N p = seriesLocalFactor r N p := by
  have hnd : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  simp [seriesLocalFactor, localFactor, hp.dvd_mul, hnd]

/-- Uniform positivity on even targets and the stronger bound for odd moduli. -/
theorem series_even_lower (r N : ℕ) (hN : 0 < N) (hNe : Even N) :
    (1 : ℝ) / 2 ≤ series r N ∧ (Odd r → 1 ≤ series r N) := by
  have h := series_tendsto_partialProducts r N hN
  have he : ∀ᶠ U : ℕ in atTop, 2 ≤ U := eventually_ge_atTop 2
  constructor
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds h
    filter_upwards [he] with U hU
    exact finiteEulerProd_ge_half r N U hNe hU
  · intro hr
    apply le_of_tendsto_of_tendsto tendsto_const_nhds h
    filter_upwards [he] with U hU
    let S := (Finset.Icc 1 U).filter Nat.Prime
    have h2 : 2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, hU⟩, Nat.prime_two⟩
    have heven : Even (2 * r) := even_iff_two_dvd.mpr (dvd_mul_right _ _)
    have hcmp : ∏ p ∈ S.erase 2, seriesLocalFactor r N p =
        ∏ p ∈ S.erase 2, seriesLocalFactor (2 * r) N p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
      exact (localFactor_two_mul_of_odd_prime r N (Finset.mem_filter.mp hpm).2 hp2).symm
    have hhalf : (1 : ℝ) / 2 ≤ ∏ p ∈ S, seriesLocalFactor (2 * r) N p :=
      finiteEulerProd_ge_half (2 * r) N U hNe hU
    change 1 ≤ ∏ p ∈ S, seriesLocalFactor r N p
    rw [← Finset.mul_prod_erase S _ h2, series_local_two_oddModulus r N hr hNe, hcmp]
    rw [← Finset.mul_prod_erase S _ h2, series_local_two_evenModulus _ N heven, one_mul] at hhalf
    linarith

private theorem absTail_summable (r N Q : ℕ) (hN : 0 < N) :
    Summable (fun q : ℕ => if Q < q then ‖singularCoefficient r N q‖ else 0) := by
  refine .of_nonneg_of_le (fun q => ?_) (fun q => ?_) (series_summable r N hN)
  · split_ifs <;> positivity
  · split_ifs <;> first | exact le_rfl | exact norm_nonneg _

private theorem absTail_nonneg (r N Q : ℕ) : 0 ≤ absTail r N Q := by
  apply tsum_nonneg
  intro q
  split_ifs <;> positivity

/-- An increasing denominator cutoff can only reduce the absolute tail. -/
theorem absTail_antitone (r N : ℕ) (hN : 0 < N) :
    Antitone (absTail r N) := by
  intro Q Q' hQQ'
  apply Summable.tsum_le_tsum _ (absTail_summable r N Q' hN) (absTail_summable r N Q hN)
  intro q
  split_ifs <;> first | positivity | exact le_rfl | omega

private theorem singularCoefficient_sum_eq_trunc (r N Q : ℕ) :
    ∑ q ∈ Finset.range (Q + 1), singularCoefficient r N q = singularTrunc r N Q := by
  unfold singularTrunc
  rw [Finset.sum_filter]
  have hsub : Finset.Icc 1 Q ⊆ Finset.range (Q + 1) := by
    intro q hq
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hq).2)
  rw [show ∑ q ∈ Finset.range (Q + 1), singularCoefficient r N q =
      ∑ q ∈ Finset.Icc 1 Q, singularCoefficient r N q from
    (Finset.sum_subset hsub (fun q hq hnot => by
      have : q = 0 := by
        have := Finset.mem_range.mp hq
        simp only [Finset.mem_Icc, not_and] at hnot
        omega
      simp [this])).symm]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqpos : 0 < q := (Finset.mem_Icc.mp hq).1
  simp only [singularCoefficient, hqpos, true_and]

/-- The absolute tail also controls the signed truncation error. -/
theorem series_sub_trunc_le_absTail (r N Q : ℕ) (hN : 0 < N) :
    |series r N - (singularTrunc r N Q).re| ≤ absTail r N Q := by
  let f : ℕ → ℂ := fun q => if Q < q then singularCoefficient r N q else 0
  have hfn : Summable (fun q => ‖f q‖) := by
    simpa only [f, apply_ite, norm_zero] using absTail_summable r N Q hN
  have hfirst : Summable (fun q : ℕ => if q ≤ Q then singularCoefficient r N q else 0) := by
    refine summable_of_ne_finset_zero (s := Finset.range (Q + 1)) (fun q hq => ?_)
    have : ¬ q ≤ Q := by simpa using hq
    simp [this]
  have hprefix : (∑' q : ℕ, if q ≤ Q then singularCoefficient r N q else 0) =
      singularTrunc r N Q := by
    rw [tsum_eq_sum (s := Finset.range (Q + 1))]
    · rw [← singularCoefficient_sum_eq_trunc r N Q]
      refine Finset.sum_congr rfl fun q hq => ?_
      simp [Nat.le_of_lt_succ (Finset.mem_range.mp hq)]
    · intro q hq
      have : ¬ q ≤ Q := by simpa using hq
      simp [this]
  have heq : (∑' q, singularCoefficient r N q) = singularTrunc r N Q + ∑' q, f q := by
    rw [← hprefix, ← hfirst.tsum_add hfn.of_norm]
    congr 1
    funext q
    by_cases hq : q ≤ Q <;> simp [f, hq, Nat.lt_of_not_ge]
  rw [series, heq, Complex.add_re, add_sub_cancel_left]
  have hnorm := norm_tsum_le_tsum_norm hfn
  exact (Complex.abs_re_le_norm _).trans (by
    simpa only [absTail, f, apply_ite, norm_zero] using hnorm)

private lemma sum_singularCoefficient_norm_eq (r N a b : ℕ) (ha : 1 ≤ a) :
    (∑ q ∈ Finset.Icc a b, ‖singularCoefficient r N q‖) =
      ∑ q ∈ (Finset.Icc a b).filter (fun q => q.Coprime r),
        ‖(ArithmeticFunction.moebius q : ℂ) ^ 2 * ramanujanSum q N /
          (q.totient : ℂ) ^ 2‖ := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq0 : 0 < q := ha.trans (Finset.mem_Icc.mp hq).1
  simp only [singularCoefficient, hq0, true_and]
  split_ifs <;> simp

private theorem absTail_le_rankin (r N Q : ℕ) (hN : 0 < N) (hQ : 1 ≤ Q) :
    absTail r N Q ≤ (Real.exp 8 / Real.sqrt (Q : ℝ)) *
        Real.exp (6 * Real.sqrt (Real.log (2 * (N : ℝ)))) := by
  unfold absTail
  apply Real.tsum_le_of_sum_range_le (fun q => by split_ifs <;> positivity)
  intro U
  rw [← Finset.sum_filter]
  have hS : (Finset.range U).filter (fun q => Q < q) ⊆ Finset.Icc (Q + 1) U := by
    intro q hq
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hq).2,
      (Finset.mem_range.mp (Finset.mem_filter.mp hq).1).le⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => norm_nonneg _)).trans
    ((sum_singularCoefficient_norm_eq r N (Q + 1) U (by omega)).symm ▸
      rankin_tail_bound (r := r) (n := N) (P := Q) (M := U) hN hQ)

private noncomputable def invTotientSquarefreeSq (q : ℕ) : ℝ :=
  if Squarefree q then 1 / (q.totient : ℝ) ^ 2 else 0

private lemma invTotientSquarefreeSq_eq (q : ℕ) :
    invTotientSquarefreeSq q = ‖singularCoefficient 1 1 q‖ := by
  by_cases hq : Squarefree q
  · have hq0 := Nat.pos_of_ne_zero hq.ne_zero
    rw [invTotientSquarefreeSq, ite_eq_left hq, singularCoefficient,
      ite_eq_left (show 0 < q ∧ q.Coprime 1 from ⟨hq0, Nat.coprime_one_right q⟩)]
    symm
    simpa only [Nat.gcd_one_right, Nat.div_one, Nat.totient_one, Nat.cast_one, div_one] using
      MidscaleLocalizedParity.singular_tail_summand (N := 1) hq0 hq
  · simp [invTotientSquarefreeSq, singularCoefficient, hq,
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]

private noncomputable def tailArithmeticConstant : ℝ :=
  2 * (1 + Real.exp 8 * Real.exp (6 * Real.sqrt (Real.log 2)))

private theorem tailArithmeticConstant_pos : 0 < tailArithmeticConstant := by
  unfold tailArithmeticConstant
  positivity

private theorem one_absTail_majorant {d Q : ℕ} (hd : 0 < d) (hQ : 0 < Q) :
    absTail 1 1 (Q / d) ≤ tailArithmeticConstant * min 1 (Real.sqrt ((d : ℝ) / Q)) := by
  have hqR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let B := Real.exp 8 * Real.exp (6 * Real.sqrt (Real.log 2))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  by_cases hdQ : d ≤ Q
  · have ht : 1 ≤ Q / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hdQ)
    have hcap : Real.sqrt ((d : ℝ) / Q) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (show (d : ℝ) / Q ≤ 1 from
        (div_le_one hqR).mpr (by exact_mod_cast hdQ))
    rw [min_eq_right hcap]
    have hqr : Q < (Q / d + 1) * d :=
      (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    have hmul : Q ≤ 2 * (Q / d) * d := by
      exact hqr.le.trans (Nat.mul_le_mul_right d (by omega))
    have hl : (Q : ℝ) ≤ 2 * ((Q / d : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hmul
    have htR : (0 : ℝ) < ((Q / d : ℕ) : ℝ) := by exact_mod_cast (show 0 < Q / d by omega)
    have hpow : 1 / ((Q / d : ℕ) : ℝ) ≤ 4 * ((d : ℝ) / Q) := by
      field_simp [htR.ne', hqR.ne']
      nlinarith
    have hrp : 1 / Real.sqrt ((Q / d : ℕ) : ℝ) ≤ 2 * Real.sqrt ((d : ℝ) / Q) := by
      have hsq : (1 / Real.sqrt ((Q / d : ℕ) : ℝ)) ^ 2 = 1 / ((Q / d : ℕ) : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt htR.le]
      have hsq' := Real.sq_sqrt (show (0 : ℝ) ≤ (d : ℝ) / Q by positivity)
      have hn : 0 ≤ 1 / Real.sqrt ((Q / d : ℕ) : ℝ) := by positivity
      nlinarith [Real.sqrt_nonneg ((d : ℝ) / Q)]
    calc
      _ ≤ B * (1 / Real.sqrt ((Q / d : ℕ) : ℝ)) := by
        have h := absTail_le_rankin 1 1 (Q / d) (by decide) ht
        norm_num at h
        exact h.trans (by dsimp [B]; ring_nf; rfl)
      _ ≤ B * (2 * Real.sqrt ((d : ℝ) / Q)) := mul_le_mul_of_nonneg_left hrp hB
      _ ≤ tailArithmeticConstant * Real.sqrt ((d : ℝ) / Q) := by
        dsimp [tailArithmeticConstant, B]
        nlinarith [Real.sqrt_nonneg ((d : ℝ) / Q)]
  · have hz : Q / d = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hdQ)
    have hcap : 1 ≤ Real.sqrt ((d : ℝ) / Q) := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (d : ℝ) / Q from
        (le_div_iff₀ hqR).mpr (by
          rw [one_mul]
          exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hdQ))))
    rw [hz, min_eq_left hcap, mul_one]
    have h := absTail_le_rankin 1 1 1 (by decide) (by decide)
    have hadd : absTail 1 1 0 = 1 + absTail 1 1 1 := by
      unfold absTail
      simp_rw [show (fun q : ℕ => if 0 < q then ‖singularCoefficient 1 1 q‖ else 0) =
          fun q => (if q = 1 then (1 : ℝ) else 0) +
            (if 1 < q then ‖singularCoefficient 1 1 q‖ else 0) by
        funext q
        rcases eq_or_ne q 1 with rfl | hn
        · norm_num
        · by_cases hh : 1 < q
          · have hh0 : 0 < q := by omega
            simp [hn, hh, hh0]
          · have hzq : q = 0 := by omega
            subst q
            norm_num]
      rw [Summable.tsum_add]
      · simp
      · exact summable_of_ne_finset_zero (s := {1}) (fun q hq => by simpa using hq)
      · exact absTail_summable 1 1 1 (by decide)
    rw [hadd]
    have h' : absTail 1 1 1 ≤ B := by simpa [B] using h
    dsimp [tailArithmeticConstant, B] at *
    linarith

private def eligibleDivisors (r N : ℕ) : Finset ℕ :=
  N.divisors.filter (fun d => Squarefree d ∧ d.Coprime r)

private noncomputable def tailMajorant (Q d : ℕ) : ℝ :=
  min 1 (Real.sqrt ((d : ℝ) / Q)) / (d.totient : ℝ)

private theorem tailMajorant_nonneg (Q d : ℕ) : 0 ≤ tailMajorant Q d := by
  unfold tailMajorant
  exact div_nonneg (le_min zero_le_one (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)

private theorem absTail_le_divisorMajorant {r N Q : ℕ} (hN : 0 < N) (hQ : 0 < Q) :
    absTail r N Q ≤ tailArithmeticConstant *
      ∑ d ∈ eligibleDivisors r N, tailMajorant Q d := by
  unfold absTail
  apply Real.tsum_le_of_sum_range_le (fun q => by split_ifs <;> positivity)
  intro U
  rw [← Finset.sum_filter]
  let S := ((Finset.range U).filter (fun q => Q < q)).filter
    (fun q => Squarefree q ∧ q.Coprime r)
  have hs : (∑ q ∈ (Finset.range U).filter (fun q => Q < q),
      ‖singularCoefficient r N q‖) = ∑ q ∈ S, ‖singularCoefficient r N q‖ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => ?_
    by_cases hsf : Squarefree q
    · have hnc : ¬ q.Coprime r := fun hc => hnot (Finset.mem_filter.mpr ⟨hq, hsf, hc⟩)
      simp [singularCoefficient, hnc]
    · simp [singularCoefficient, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
  rw [hs]
  let emb : ℕ → ℕ × ℕ := fun q => (q.gcd N, q / q.gcd N)
  let g : ℕ × ℕ → ℝ := fun p =>
    if Q / p.1 < p.2 then invTotientSquarefreeSq p.2 / (p.1.totient : ℝ) else 0
  have hg0 : ∀ p : ℕ × ℕ, 0 ≤ g p := by
    intro ⟨d,k⟩
    unfold g invTotientSquarefreeSq
    split_ifs <;> positivity
  have hS_info : ∀ q ∈ S, 0 < q ∧ Q < q ∧ q < U ∧ Squarefree q ∧ q.Coprime r := by
    intro q hq
    obtain ⟨hq', hsf, hcop⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqU, hQq⟩ := Finset.mem_filter.mp hq'
    exact ⟨hQ.trans hQq, hQq, Finset.mem_range.mp hqU, hsf, hcop⟩
  have hinj : Set.InjOn emb (S : Set ℕ) := by
    intro q _ q' _ hh
    have hm : ∀ x : ℕ, (emb x).1 * (emb x).2 = x :=
      fun x => Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    rw [← hm q, ← hm q', hh]
  have hmem : (S.image emb) ⊆ (eligibleDivisors r N).product (Finset.range U) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hqpos, _, hqU, hsf, hcop⟩ := hS_info q hq
    obtain ⟨_, hdN, _, hsd, _, _⟩ :=
      MidscaleLocalizedParity.ramanujan_squarefree_factorization (N := N) hqpos hsf
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨?_, hsd,
      hcop.coprime_dvd_left (Nat.gcd_dvd_left _ _)⟩, ?_⟩
    · exact Nat.mem_divisors.mpr ⟨hdN, hN.ne'⟩
    · exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self _ _) hqU)
  have hterm : ∀ q ∈ S, ‖singularCoefficient r N q‖ ≤ g (emb q) := by
    intro q hq
    obtain ⟨hqpos, hQq, _, hsf, hcop⟩ := hS_info q hq
    obtain ⟨hdk, _, _, _, hsk, _⟩ :=
      MidscaleLocalizedParity.ramanujan_squarefree_factorization (N := N) hqpos hsf
    have hd := Nat.gcd_pos_of_pos_left N hqpos
    have hQk : Q / q.gcd N < q / q.gcd N := by
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      rwa [mul_comm, hdk]
    simp only [g, emb, ite_eq_left hQk, invTotientSquarefreeSq, ite_eq_left hsk]
    have heq : singularCoefficient r N q =
        (ArithmeticFunction.moebius q : ℂ) ^ 2 * ramanujanSum q N /
          (q.totient : ℂ) ^ 2 := ite_eq_left ⟨hqpos, hcop⟩
    rw [heq, MidscaleLocalizedParity.singular_tail_summand hqpos hsf, div_div, div_div]
    rw [mul_comm]
  calc
    _ ≤ ∑ p ∈ (eligibleDivisors r N).product (Finset.range U), g p :=
      Finset.sum_le_sum_of_injOn emb hinj hmem hterm (fun p _ _ => hg0 p)
    _ = ∑ d ∈ eligibleDivisors r N, (1 / (d.totient : ℝ)) *
        ∑ k ∈ Finset.range U, if Q / d < k then ‖singularCoefficient 1 1 k‖ else 0 := by
      refine (Finset.sum_product (eligibleDivisors r N) (Finset.range U) g).trans ?_
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [g, invTotientSquarefreeSq_eq]
      split_ifs <;> ring
    _ ≤ tailArithmeticConstant * ∑ d ∈ eligibleDivisors r N, tailMajorant Q d := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hN
      have hsumm := absTail_summable 1 1 (Q / d) (by decide)
      have hsum := hsumm.sum_le_tsum (Finset.range U)
        (fun k _ => by split_ifs <;> positivity)
      have hu := hsum.trans (one_absTail_majorant hdpos hQ)
      calc
        _ ≤ (1 / (d.totient : ℝ)) *
            (tailArithmeticConstant * min 1 (Real.sqrt ((d : ℝ) / Q))) :=
          mul_le_mul_of_nonneg_left hu (by positivity)
        _ = tailArithmeticConstant * tailMajorant Q d := by
          unfold tailMajorant
          ring

private noncomputable def invSqrtTotient (a : ℕ) : ℝ :=
  1 / (Real.sqrt (a : ℝ) * (a.totient : ℝ))

private lemma invSqrtTotient_summable : Summable invSqrtTotient := by
  refine .of_nonneg_of_le (fun a => by unfold invSqrtTotient; positivity) ?_
    (((Real.summable_nat_rpow (p := -(23 / 16 : ℝ))).mpr (by norm_num)).mul_left ((2 : ℝ) ^ 16))
  intro a
  by_cases ha : 0 < a
  · have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have hadiv : (a : ℝ) / ↑a.totient ≤ (2 : ℝ) ^ 16 * (a : ℝ) ^ (1 / 16 : ℝ) :=
      div_totient_le_rpow_sixteenth a ha
    have hφ : (0 : ℝ) < a.totient := by exact_mod_cast Nat.totient_pos.mpr ha
    calc
      _ = ((a : ℝ) / (a.totient : ℝ)) * (a : ℝ) ^ (-(3 / 2) : ℝ) := by
        rw [invSqrtTotient, Real.sqrt_eq_rpow,
          show (-(3 / 2) : ℝ) = -((1 / 2 : ℝ) + 1) by norm_num,
          Real.rpow_neg haR.le, Real.rpow_add haR, Real.rpow_one]
        field_simp [haR.ne', hφ.ne']
      _ ≤ ((2 : ℝ) ^ 16 * (a : ℝ) ^ (1 / 16 : ℝ)) *
            (a : ℝ) ^ (-(3 / 2) : ℝ) := by
        exact mul_le_mul_of_nonneg_right hadiv (Real.rpow_nonneg haR.le _)
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add haR]
        norm_num
  · have h : a = 0 := Nat.eq_zero_of_not_pos ha
    subst a
    simp [invSqrtTotient]

private lemma tailKernel_le {Q d v : ℕ} (hQ : 0 < Q) (hd : Squarefree d)
    (hv : Squarefree v) :
    tailMajorant Q d * tailMajorant Q v / (d.lcm v : ℝ) ≤
      (1 / (Q : ℝ)) * invTotientSquarefreeSq (d.gcd v) *
        invSqrtTotient (d / d.gcd v) * invSqrtTotient (v / d.gcd v) := by
  let g := d.gcd v
  let a := d / g
  let b := v / g
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have hvpos : 0 < v := Nat.pos_of_ne_zero hv.ne_zero
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left v hdpos
  have hga : g * a = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgb : g * b = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hapos : 0 < a := Nat.pos_of_mul_pos_left (hga ▸ hdpos)
  have hbpos : 0 < b := Nat.pos_of_mul_pos_left (hgb ▸ hvpos)
  have hgsf : Squarefree g := hd.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
  have hL : d.lcm v = g * a * b := by
    apply Nat.eq_of_mul_eq_mul_left hgpos
    calc
      _ = d * v := Nat.gcd_mul_lcm _ _
      _ = _ := by rw [← hga, ← hgb]; ring
  have hqR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hgR : (0 : ℝ) < g := by exact_mod_cast hgpos
  have haR : (0 : ℝ) < a := by exact_mod_cast hapos
  have hbR : (0 : ℝ) < b := by exact_mod_cast hbpos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hvR : (0 : ℝ) < v := by exact_mod_cast hvpos
  have hφd : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hdpos
  have hφv : (0 : ℝ) < v.totient := by exact_mod_cast Nat.totient_pos.mpr hvpos
  have hφg : (0 : ℝ) < g.totient := by exact_mod_cast Nat.totient_pos.mpr hgpos
  have hφa : (0 : ℝ) < a.totient := by exact_mod_cast Nat.totient_pos.mpr hapos
  have hφb : (0 : ℝ) < b.totient := by exact_mod_cast Nat.totient_pos.mpr hbpos
  have hsd : Real.sqrt (d : ℝ) = Real.sqrt (g : ℝ) * Real.sqrt (a : ℝ) := by
    rw [← hga, Nat.cast_mul, Real.sqrt_mul hgR.le]
  have hsv : Real.sqrt (v : ℝ) = Real.sqrt (g : ℝ) * Real.sqrt (b : ℝ) := by
    rw [← hgb, Nat.cast_mul, Real.sqrt_mul hgR.le]
  have hsa := Real.sqrt_pos.mpr haR
  have hsb := Real.sqrt_pos.mpr hbR
  have hsQ := Real.sqrt_pos.mpr hqR
  have hnumer : Real.sqrt (d : ℝ) * Real.sqrt (v : ℝ) =
      (g : ℝ) * (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) := by
    rw [hsd, hsv]
    calc
      _ = (Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ)) *
          (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hgR.le]
  have hdenom : (d.lcm v : ℝ) = (g : ℝ) *
      (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) ^ 2 := by
    rw [hL, Nat.cast_mul, Nat.cast_mul, mul_pow, Real.sq_sqrt haR.le, Real.sq_sqrt hbR.le]
    ring
  have hratio : Real.sqrt ((d : ℝ) / Q) * Real.sqrt ((v : ℝ) / Q) / (d.lcm v : ℝ) =
      (1 / (Q : ℝ)) / (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) := by
    rw [Real.sqrt_div hdR.le, Real.sqrt_div hvR.le, div_mul_div_comm, hnumer,
      Real.mul_self_sqrt hqR.le, hdenom]
    field_simp [hqR.ne', hgR.ne', hsa.ne', hsb.ne']
  have hdφ : 1 / (d.totient : ℝ) ≤
      (1 / (g.totient : ℝ)) * (1 / (a.totient : ℝ)) := by
    rw [div_mul_div_comm, one_mul]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hga ▸ Nat.totient_super_multiplicative g a
  have hvφ : 1 / (v.totient : ℝ) ≤
      (1 / (g.totient : ℝ)) * (1 / (b.totient : ℝ)) := by
    rw [div_mul_div_comm, one_mul]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hgb ▸ Nat.totient_super_multiplicative g b
  change _ ≤ (1 / (Q : ℝ)) * invTotientSquarefreeSq g *
    invSqrtTotient a * invSqrtTotient b
  calc
    _ ≤ (Real.sqrt ((d : ℝ) / Q) / (d.totient : ℝ)) *
          (Real.sqrt ((v : ℝ) / Q) / (v.totient : ℝ)) / (d.lcm v : ℝ) := by
      refine div_le_div_of_nonneg_right (mul_le_mul ?_ ?_ (tailMajorant_nonneg _ _) (by positivity))
        (Nat.cast_nonneg _)
      · exact div_le_div_of_nonneg_right (min_le_right _ _) hφd.le
      · exact div_le_div_of_nonneg_right (min_le_right _ _) hφv.le
    _ = ((1 / (Q : ℝ)) / (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ))) *
          ((1 / (d.totient : ℝ)) * (1 / (v.totient : ℝ))) := by
      rw [← hratio]
      ring
    _ ≤ ((1 / (Q : ℝ)) / (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ))) *
          (((1 / (g.totient : ℝ)) * (1 / (a.totient : ℝ))) *
           ((1 / (g.totient : ℝ)) * (1 / (b.totient : ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hdφ hvφ (by positivity) (by positivity)
    _ = _ := by
      rw [invTotientSquarefreeSq, ite_eq_left hgsf, invSqrtTotient, invSqrtTotient]
      ring

private theorem card_residue_window_le {S : Finset ℕ} {X : ℝ} {m : ℕ}
    (hX : 0 ≤ X) (hm : 0 < m)
    (hbound : ∀ N ∈ S, X ≤ (N : ℝ) ∧ (N : ℝ) ≤ 2 * X)
    (hres : ∀ a ∈ S, ∀ b ∈ S, a ≡ b [MOD m]) :
    (S.card : ℝ) ≤ X / (m : ℝ) + 1 := by
  classical
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    have ha : a ∈ S := S.min'_mem hS
    let f : ℕ → ℕ := fun n => (n - a) / m
    have hmin : ∀ n ∈ S, a ≤ n := fun n hn => S.min'_le n hn
    have hmul : ∀ n ∈ S, m * f n = n - a := by
      intro n hn
      exact Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' (hmin n hn)).mp (hres a ha n hn))
    have hinj : Set.InjOn f (S : Set ℕ) := by
      intro n hn n' hn' h
      have hsub : n - a = n' - a := by rw [← hmul n hn, ← hmul n' hn', h]
      have hh := hmin n hn
      have hh' := hmin n' hn'
      omega
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hdiv : 0 ≤ X / (m : ℝ) := div_nonneg hX hmR.le
    have hsub : S.image f ⊆ Finset.range (⌊X / (m : ℝ)⌋₊ + 1) := by
      intro q hq
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
      apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      apply (le_div_iff₀ hmR).mpr
      rw [← Nat.cast_mul, mul_comm (f n) m, hmul n hn, Nat.cast_sub (hmin n hn)]
      linarith [(hbound n hn).2, (hbound a ha).1]
    have hc : S.card ≤ ⌊X / (m : ℝ)⌋₊ + 1 := by
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans (by simp)
    have hcR : (S.card : ℝ) ≤ (⌊X / (m : ℝ)⌋₊ : ℝ) + 1 := by exact_mod_cast hc
    linarith [Nat.floor_le hdiv]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp
    positivity

private theorem sum_tailKernel_le {D : Finset ℕ} {U Q : ℕ}
    (hD : ∀ d ∈ D, 1 ≤ d ∧ d ≤ U ∧ Squarefree d) (hQ : 0 < Q) :
    (∑ d ∈ D, ∑ v ∈ D, tailMajorant Q d * tailMajorant Q v / (d.lcm v : ℝ))
      ≤ (4 * (∑' a : ℕ, invSqrtTotient a) ^ 2) / (Q : ℝ) := by
  classical
  let J := Finset.Icc 1 U
  let G := J.filter Squarefree
  let e : ℕ × ℕ → ℕ × (ℕ × ℕ) := fun p =>
    (p.1.gcd p.2, p.1 / p.1.gcd p.2, p.2 / p.1.gcd p.2)
  let H : ℕ × (ℕ × ℕ) → ℝ := fun t => invTotientSquarefreeSq t.1 *
    invSqrtTotient t.2.1 * invSqrtTotient t.2.2
  have hproj : ∀ p : ℕ × ℕ, (e p).1 * (e p).2.1 = p.1 ∧
      (e p).1 * (e p).2.2 = p.2 := by
    intro ⟨d,v⟩
    exact ⟨Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)⟩
  have hinj : Set.InjOn e ((D.product D) : Set (ℕ × ℕ)) := by
    intro p _ p' _ hh
    apply Prod.ext
    · rw [← (hproj p).1, ← (hproj p').1, hh]
    · rw [← (hproj p).2, ← (hproj p').2, hh]
  have hm : (D.product D).image e ⊆ G.product (J.product J) := by
    intro t ht
    obtain ⟨⟨d,v⟩, hp, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hd,hv⟩ := Finset.mem_product.mp hp
    obtain ⟨hd1, hdU, hds⟩ := hD d hd
    obtain ⟨hv1, hvU, _⟩ := hD v hv
    have hg1 : 0 < d.gcd v := Nat.gcd_pos_of_pos_left v hd1
    have hgU : d.gcd v ≤ U := (Nat.gcd_le_left v hd1).trans hdU
    have ha1 : 0 < d / d.gcd v := by
      have heq : d.gcd v * (d / d.gcd v) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      exact Nat.pos_of_mul_pos_left (heq ▸ hd1)
    have hb1 : 0 < v / d.gcd v := by
      have heq : d.gcd v * (v / d.gcd v) = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      exact Nat.pos_of_mul_pos_left (heq ▸ hv1)
    exact Finset.mem_product.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg1, hgU⟩,
        hds.squarefree_of_dvd (Nat.gcd_dvd_left _ _)⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, (Nat.div_le_self _ _).trans hdU⟩,
        Finset.mem_Icc.mpr ⟨hb1, (Nat.div_le_self _ _).trans hvU⟩⟩⟩
  have hH0 : ∀ t, 0 ≤ H t := by
    intro t
    unfold H invSqrtTotient invTotientSquarefreeSq
    split_ifs <;> positivity
  have hG : ∑ g ∈ G, invTotientSquarefreeSq g ≤ 4 := by
    refine le_trans ?_ (sum_sqfree_inv_totient_sq_le_four U)
    apply le_of_eq
    refine Finset.sum_congr rfl fun p hp => ?_
    exact ite_eq_left (Finset.mem_filter.mp hp).2
  have hJ : ∑ g ∈ J, invSqrtTotient g ≤ ∑' a : ℕ, invSqrtTotient a :=
    invSqrtTotient_summable.sum_le_tsum J (fun a _ => by unfold invSqrtTotient; positivity)
  have hJ0 : 0 ≤ ∑ g ∈ J, invSqrtTotient g :=
    Finset.sum_nonneg fun _ _ => by unfold invSqrtTotient; positivity
  have hsum :
      (∑ p ∈ D.product D, tailMajorant Q p.1 * tailMajorant Q p.2 / (p.1.lcm p.2 : ℝ))
        ≤ ∑ t ∈ G.product (J.product J), (1 / (Q : ℝ)) * H t := by
    apply Finset.sum_le_sum_of_injOn e hinj hm
    · intro ⟨d,v⟩ hp
      obtain ⟨hd,hv⟩ := Finset.mem_product.mp hp
      exact (tailKernel_le hQ (hD d hd).2.2 (hD v hv).2.2).trans_eq (by
        dsimp only [e, H]
        ring)
    · intro t _ _
      exact mul_nonneg (by positivity) (hH0 t)
  rw [← Finset.sum_product' D D
    (fun d v => tailMajorant Q d * tailMajorant Q v / (d.lcm v : ℝ))]
  refine hsum.trans ?_
  calc
    _ = (1 / (Q : ℝ)) * ((∑ g ∈ G, invTotientSquarefreeSq g) *
        (∑ a ∈ J, invSqrtTotient a) ^ 2) := by
      rw [← Finset.mul_sum]
      congr 1
      refine (Finset.sum_product G (J.product J) H).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      refine (Finset.sum_product J J (fun t => H (g,t))).trans ?_
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by dsimp [H]; ring
    _ ≤ (4 * (∑' a : ℕ, invSqrtTotient a) ^ 2) / (Q : ℝ) := by
      rw [one_div, div_eq_mul_inv, mul_comm _ ((Q : ℝ)⁻¹)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hG (pow_le_pow_left₀ hJ0 hJ 2) (by positivity) (by norm_num)

private theorem sum_squarefree_invTotient_window :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      (∑ d ∈ (Finset.Icc 1 ⌊2 * X⌋₊).filter Squarefree, 1 / (d.totient : ℝ))
        ≤ C * Real.log X := by
  let W : ℕ := 2 ^ 72
  let Z : ℝ := 2 * ((W : ℝ) + 2)
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have hZ : 1 ≤ Z := by dsimp only [Z]; linarith
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨18 * (Real.log Z / Real.log 2 + 1), by positivity, ?_⟩
  intro X hX
  let U := ⌊2 * X⌋₊
  let Y := W + U
  have hY : 2 ^ 72 ≤ Y := Nat.le_add_right W U
  have hYu : U ≤ Y := Nat.le_add_left U W
  have hY1 : 1 ≤ Y := (by decide : 1 ≤ (2 : ℕ) ^ 72).trans hY
  have hp : (∑ d ∈ (Finset.Icc 1 U).filter Squarefree, 1 / (d.totient : ℝ)) ≤
      18 * Real.log (2 * (Y : ℝ)) := by
    simpa using sum_coprime_inv_totient_le (r := 1) (Q₀ := U) (Y := Y)
      (by decide) hY1 hYu hY
  refine hp.trans ?_
  have hle : 2 * (Y : ℝ) ≤ Z * X := by
    have hu : (U : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
    have hWX : (W : ℝ) ≤ (W : ℝ) * X := le_mul_of_one_le_right hW (by linarith)
    change 2 * ((W + U : ℕ) : ℝ) ≤ 2 * ((W : ℝ) + 2) * X
    rw [Nat.cast_add]
    nlinarith only [hu, hWX]
  have hypos : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 * (Y : ℝ)) hle
  rw [Real.log_mul (by linarith : Z ≠ 0) (by linarith : X ≠ 0)] at hlog
  have hlog₂ := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX
  have hL : Real.log Z ≤ Real.log Z / Real.log 2 * Real.log X := by
    calc
      _ = (Real.log Z / Real.log 2) * Real.log 2 := by field_simp [hl₂.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog₂ (div_nonneg (Real.log_nonneg hZ) hl₂.le)
  calc
    18 * Real.log (2 * (Y : ℝ)) ≤ 18 * (Real.log Z + Real.log X) :=
      mul_le_mul_of_nonneg_left hlog (by norm_num)
    _ ≤ 18 * ((Real.log Z / Real.log 2 * Real.log X) + Real.log X) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hL _) (by norm_num)
    _ = _ := by ring

private theorem commonDivisible_card_le {S : Finset ℕ} {r d v : ℕ} {X : ℝ}
    (hX : 0 ≤ X) (hr : 0 < r) (hd : 0 < d) (hv : 0 < v)
    (hdc : d.Coprime r) (hvc : v.Coprime r)
    (hbound : ∀ N ∈ S, X ≤ (N : ℝ) ∧ (N : ℝ) ≤ 2 * X)
    (hres : ∀ a ∈ S, ∀ b ∈ S, a ≡ b [MOD r]) :
    (((S.filter fun N => d ∣ N ∧ v ∣ N).card : ℕ) : ℝ) ≤
      X / ((r : ℝ) * (d.lcm v : ℝ)) + 1 := by
  have hℓ : 0 < d.lcm v := Nat.lcm_pos hd hv
  have hℓr : (d.lcm v).Coprime r :=
    (hdc.mul_left hvc).coprime_dvd_left (Nat.lcm_dvd_mul d v)
  rw [← Nat.cast_mul]
  apply card_residue_window_le hX (Nat.mul_pos hr hℓ)
  · exact fun N hN => hbound N (Finset.mem_filter.mp hN).1
  · intro a ha b hb
    obtain ⟨ha, had, hav⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hbd, hbv⟩ := Finset.mem_filter.mp hb
    have ham : a ≡ 0 [MOD d.lcm v] :=
      Nat.modEq_zero_iff_dvd.mpr (Nat.lcm_dvd had hav)
    have hbm : b ≡ 0 [MOD d.lcm v] :=
      Nat.modEq_zero_iff_dvd.mpr (Nat.lcm_dvd hbd hbv)
    exact (Nat.modEq_and_modEq_iff_modEq_mul hℓr.symm).mp
      ⟨hres a ha b hb, ham.trans hbm.symm⟩

/-- Absolute tail mean square on any subset of the dyadic progression. -/
theorem absTail_sq_sum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (r Q : ℕ) (X : ℝ) (S : Finset ℕ),
      0 < r → 1 ≤ Q → 2 ≤ X →
      (∀ N ∈ S, X ≤ (N : ℝ) ∧ (N : ℝ) ≤ 2 * X) →
      (∀ a ∈ S, ∀ b ∈ S, a ≡ b [MOD r]) →
      (∑ N ∈ S, absTail r N Q ^ 2) ≤
        C * ((X / (r : ℝ)) / (Q : ℝ) + Real.log X ^ 2) := by
  classical
  obtain ⟨C₀, hC₀, hC₀bound⟩ := sum_squarefree_invTotient_window
  let A := 4 * (∑' a : ℕ, invSqrtTotient a) ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let C := tailArithmeticConstant ^ 2 * (A + C₀ ^ 2 + 1)
  refine ⟨C, by dsimp [C]; positivity [tailArithmeticConstant_pos], ?_⟩
  introv hr hQ hX hS hres
  let U := ⌊2 * X⌋₊
  let D := (Finset.Icc 1 U).filter fun d => Squarefree d ∧ d.Coprime r
  let u : ℕ → ℕ → ℝ := fun N d => if d ∣ N then tailMajorant Q d else 0
  let w : ℕ → ℝ := tailMajorant Q
  have hD : ∀ d ∈ D, 1 ≤ d ∧ d ≤ U ∧ Squarefree d ∧ d.Coprime r := by
    intro d hd
    obtain ⟨hd, hsf, hcop⟩ := Finset.mem_filter.mp hd
    obtain ⟨h1,hU⟩ := Finset.mem_Icc.mp hd
    exact ⟨h1, hU, hsf, hcop⟩
  have hNpos : ∀ N ∈ S, 0 < N := by
    intro N hN
    have h : (0 : ℝ) < N := by linarith [(hS N hN).1]
    exact_mod_cast h
  have hD_eq : ∀ N ∈ S, eligibleDivisors r N = D.filter (fun d => d ∣ N) := by
    intro N hN
    have hn := hNpos N hN
    have hnU : N ≤ U := Nat.le_floor (hS N hN).2
    ext d
    simp only [eligibleDivisors, D, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hnD, _⟩, hsf, hcop⟩
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hnD hn, (Nat.le_of_dvd hn hnD).trans hnU⟩, hsf, hcop⟩, hnD⟩
    · rintro ⟨⟨_, hsf, hcop⟩, hnD⟩
      exact ⟨⟨hnD, hn.ne'⟩,hsf,hcop⟩
  have hw0 : ∀ d, 0 ≤ w d := tailMajorant_nonneg Q
  have hpoint : ∀ N ∈ S, absTail r N Q ≤ tailArithmeticConstant * ∑ d ∈ D, u N d := by
    intro N hN
    have h := absTail_le_divisorMajorant (r := r) (hNpos N hN) hQ
    rw [hD_eq N hN, Finset.sum_filter] at h
    exact h
  have hexpand : (∑ N ∈ S, (∑ d ∈ D, u N d) ^ 2) =
      ∑ d ∈ D, ∑ v ∈ D, (w d * w v) *
        ((S.filter fun N => d ∣ N ∧ v ∣ N).card : ℝ) := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have heq : ∀ N : ℕ, u N d * u N v =
        if d ∣ N ∧ v ∣ N then w d * w v else 0 := by
      intro N
      by_cases hnd : d ∣ N <;> by_cases hnv : v ∣ N <;> simp [u, w, hnd, hnv]
    simp_rw [heq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcount : ∀ d ∈ D, ∀ v ∈ D,
      ((S.filter fun N => d ∣ N ∧ v ∣ N).card : ℝ)
        ≤ X / ((r : ℝ) * (d.lcm v : ℝ)) + 1 := by
    intro d hd v hv
    have hd' := hD d hd
    have hv' := hD v hv
    exact commonDivisible_card_le (by linarith) hr hd'.1 hv'.1 hd'.2.2.2 hv'.2.2.2 hS hres
  have hsum_w : (∑ d ∈ D, w d) ≤ C₀ * Real.log X := by
    refine le_trans ?_ (hC₀bound X hX)
    let D' := (Finset.Icc 1 U).filter Squarefree
    have hsub : D ⊆ D' := fun d hd => by
      obtain ⟨hd1, hdU, hs, _⟩ := hD d hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdU⟩, hs⟩
    calc
      _ ≤ ∑ d ∈ D, 1 / (d.totient : ℝ) := Finset.sum_le_sum fun d _ =>
        div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hkernel := sum_tailKernel_le
    (fun d hd => ⟨(hD d hd).1, (hD d hd).2.1,(hD d hd).2.2.1⟩) hQ
  have hkernel' : (∑ d ∈ D, ∑ v ∈ D, w d * w v / (d.lcm v : ℝ))
      ≤ A / (Q : ℝ) := hkernel
  have hXr : 0 ≤ X / (r : ℝ) := by positivity
  have hL : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hsum_sq : (∑ N ∈ S, (∑ d ∈ D, u N d) ^ 2) ≤
      A * ((X / (r : ℝ)) / (Q : ℝ)) + C₀ ^ 2 * Real.log X ^ 2 := by
    rw [hexpand]
    calc
      _ ≤ ∑ d ∈ D, ∑ v ∈ D, (w d * w v) *
          (X / ((r : ℝ) * (d.lcm v : ℝ)) + 1) :=
        Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun v hv =>
          mul_le_mul_of_nonneg_left (hcount d hd v hv) (mul_nonneg (hw0 _) (hw0 _))
      _ = (X / (r : ℝ)) * (∑ d ∈ D, ∑ v ∈ D, w d * w v / (d.lcm v : ℝ)) +
          (∑ d ∈ D, w d) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        ring
      _ ≤ _ := by
        have h1 := mul_le_mul_of_nonneg_left hkernel' hXr
        have h2 := pow_le_pow_left₀ (Finset.sum_nonneg fun d _ => hw0 d) hsum_w 2
        calc
          _ ≤ (X / (r : ℝ)) * (A / (Q : ℝ)) + (C₀ * Real.log X) ^ 2 := add_le_add h1 h2
          _ = _ := by ring
  calc
    _ ≤ tailArithmeticConstant ^ 2 * ∑ N ∈ S, (∑ d ∈ D, u N d) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun N hN => ?_
      exact (pow_le_pow_left₀ (absTail_nonneg r N Q) (hpoint N hN) 2).trans_eq (mul_pow ..)
    _ ≤ tailArithmeticConstant ^ 2 *
          (A * (X / (r : ℝ) / (Q : ℝ)) + C₀ ^ 2 * Real.log X ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_sq (by positivity)
    _ ≤ _ := by
      dsimp only [C]
      rw [mul_assoc (tailArithmeticConstant ^ 2) (A + C₀ ^ 2 + 1)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hq : 0 ≤ X / (r : ℝ) / (Q : ℝ) := by positivity
      nlinarith [mul_nonneg (sq_nonneg C₀) hq, mul_nonneg hA (sq_nonneg (Real.log X))]

/-- The full AP singular series has a uniform bounded second moment on a dyadic progression. -/
theorem series_sq_sum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (X : ℝ) (S : Finset ℕ),
      0 < r → (r : ℝ) ≤ X → 2 ≤ X →
      (∀ N ∈ S, X ≤ (N : ℝ) ∧ (N : ℝ) ≤ 2 * X) →
      (∀ a ∈ S, ∀ b ∈ S, a ≡ b [MOD r]) →
      (∑ N ∈ S, series r N ^ 2) ≤
        C * (X / (r : ℝ) + Real.log X ^ 2) := by
  classical
  obtain ⟨C, hC, htail⟩ := absTail_sq_sum_le
  refine ⟨4 + 2 * C, by positivity, ?_⟩
  introv hr hrX hX hS hres
  have hc := card_residue_window_le (by linarith) hr hS hres
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hx : (1 : ℝ) ≤ X / (r : ℝ) := (le_div_iff₀ hrR).mpr (by simpa)
  have htc : (∑ N ∈ S, absTail r N 1 ^ 2) ≤ C * (X / (r : ℝ) + Real.log X ^ 2) := by
    simpa using (htail r 1 X S hr (by decide) hX hS hres)
  have hpt : ∀ N ∈ S, series r N ^ 2 ≤ 2 + 2 * absTail r N 1 ^ 2 := by
    intro N hN
    have hp : 0 < N := by
      have hp' : (0 : ℝ) < N := by linarith [(hS N hN).1]
      exact_mod_cast hp'
    have h := series_sub_trunc_le_absTail r N 1 hp
    have h1 : (singularTrunc r N 1).re = 1 := by
      rw [← singularCoefficient_sum_eq_trunc r N 1]
      norm_num [Finset.sum_range_succ]
    rw [h1] at h
    have ha : |series r N| ≤ 1 + absTail r N 1 := by
      rw [show series r N = (series r N - 1) + 1 by ring]
      exact (abs_add_le _ _).trans (by
        simp only [abs_one]
        linarith)
    have hp2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at hp2
    nlinarith [sq_nonneg (1 - absTail r N 1)]
  calc
    _ ≤ ∑ N ∈ S, (2 + 2 * absTail r N 1 ^ 2) := Finset.sum_le_sum hpt
    _ = 2 * (S.card : ℝ) + 2 * ∑ N ∈ S, absTail r N 1 ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp [mul_comm]
    _ ≤ _ := by
      nlinarith [mul_nonneg hC.le (sq_nonneg (Real.log X))]

end

end FareyGoldbach.APAsymmetricGoldbach

/-! ## Singular-series moments on the compatible target set -/

open scoped BigOperators

namespace FareyGoldbach.APAsymmetricGoldbach

/-- Specialization of the absolute-tail second moment to the compatible even targets. -/
theorem absTail_sq_sum_le_targets :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ReducedPair) (X : ℝ) (Q : ℕ),
      2 ≤ X → 1 ≤ Q →
      (∑ N ∈ targets P X, absTail P.r N Q ^ 2) ≤
        C * ((X / (P.r : ℝ)) / (Q : ℝ) + Real.log X ^ 2) := by
  obtain ⟨C, hC, h⟩ := absTail_sq_sum_le
  refine ⟨C, hC, ?_⟩
  intro P X Q hX hQ
  have hX0 : 0 ≤ X := by linarith
  apply h P.r Q X (targets P X) P.hr hQ hX
  · intro N hN
    obtain ⟨lo, hi, _, _⟩ := (mem_targets hX0).mp hN
    exact ⟨lo, hi⟩
  · intro a ha b hb
    exact ((mem_targets hX0).mp ha).2.2.2.trans (((mem_targets hX0).mp hb).2.2.2).symm

/-- Specialization of the full-series second moment to the compatible even targets. -/
theorem series_sq_sum_le_targets :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ReducedPair) (X : ℝ),
      (P.r : ℝ) ≤ X → 2 ≤ X →
      (∑ N ∈ targets P X, series P.r N ^ 2) ≤
        C * (X / (P.r : ℝ) + Real.log X ^ 2) := by
  obtain ⟨C, hC, h⟩ := series_sq_sum_le
  refine ⟨C, hC, ?_⟩
  intro P X hr hX
  have hX0 : 0 ≤ X := by linarith
  apply h P.r X (targets P X) P.hr hr hX
  · intro N hN
    obtain ⟨lo, hi, _, _⟩ := (mem_targets hX0).mp hN
    exact ⟨lo, hi⟩
  · intro a ha b hb
    exact ((mem_targets hX0).mp ha).2.2.2.trans (((mem_targets hX0).mp hb).2.2.2).symm

end FareyGoldbach.APAsymmetricGoldbach

/-! ## Character-level analytic interfaces -/

open MeasureTheory

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

/-- A fixed transition defining the upper and lower short-end weights. -/
structure SmoothCutoffStep where
  weight : ℝ → ℝ
  smooth : ContDiff ℝ ⊤ weight
  mono : Monotone weight
  range : ∀ u, 0 ≤ weight u ∧ weight u ≤ 1
  zero : ∀ u ≤ 0, weight u = 0
  one : ∀ u ≥ 1, weight u = 1

def lowerBracket (step : SmoothCutoffStep) (δ : ℝ) (u : ℝ) : ℝ :=
  step.weight ((1 - u) / δ)

def upperBracket (step : SmoothCutoffStep) (δ : ℝ) (u : ℝ) : ℝ :=
  step.weight ((1 + δ - u) / δ)

structure SmoothInteriorBump where
  weight : ℝ → ℝ
  smooth : ContDiff ℝ ⊤ weight
  range : ∀ u, 0 ≤ weight u ∧ weight u ≤ 1
  support : Function.support weight ⊆ Set.Icc (1 / 4 : ℝ) (3 / 4)
  mass_pos : 0 < ∫ u in (0 : ℝ)..1, weight u

def characterTerm {d : ℕ} (χ : DirichletCharacter ℂ d) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * χ n

def shortCharacterSum {d : ℕ} (χ : DirichletCharacter ℂ d)
    (w : ℝ → ℝ) (X M v : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊(5 / 4 : ℝ) * M⌋₊,
    characterTerm χ n * (w ((n : ℝ) / M) : ℂ) *
      (Real.exp (-(n : ℝ) / X) : ℂ) * e (v * n)

def shortCharacterPole {d : ℕ} (χ : DirichletCharacter ℂ d)
    (w : ℝ → ℝ) (X M v : ℝ) : ℂ := by
  classical
  exact if χ = 1 then
    ∫ x in (0 : ℝ)..(5 / 4 : ℝ) * M, (w (x / M) : ℂ) *
      (Real.exp (-x / X) : ℂ) * e (v * x)
  else 0

def longCharacterSum {d : ℕ} (χ : DirichletCharacter ℂ d)
    (X v : ℝ) : ℂ :=
  ∑' n : ℕ, characterTerm χ n * (Real.exp (-(n : ℝ) / X) : ℂ) * e (v * n)

def longCharacterPole {d : ℕ} (χ : DirichletCharacter ℂ d) (X v : ℝ) : ℂ := by
  classical
  exact if χ = 1 then
    (1 : ℂ) / ((X : ℂ)⁻¹ - 2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))
  else 0

def shortCharacterMajorant (C : ℝ) (d : ℕ) (M δ v : ℝ) : ℝ :=
  C * Real.sqrt M * Real.log (2 * d * M * (1 + M * |v|)) *
    (Real.sqrt (1 + M * |v|) + (1 + Real.log (1 / δ)))

/-- Only the two analytic estimates for a single character. The quantifiers
include imprimitive characters and conductor one. Progression projections,
Fourier products, exceptional sets, and limit estimates are separate statements. -/
structure ShortLongAnalyticInputs (step : SmoothCutoffStep)
    (bump : SmoothInteriorBump) where
  shortConstant : ℝ
  longConstant : ℝ
  shortConstant_pos : 0 < shortConstant
  longConstant_pos : 0 < longConstant
  lower :
    DirichletGRH → ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d)
      (X M δ v : ℝ), 4 ≤ M → M ≤ X → (d : ℝ) ≤ M →
      1 / M ≤ δ → δ ≤ 1 / 4 → |v| ≤ 1 / 2 →
      ‖shortCharacterSum χ (lowerBracket step δ) X M v -
        shortCharacterPole χ (lowerBracket step δ) X M v‖ ≤
        shortCharacterMajorant shortConstant d M δ v
  upper :
    DirichletGRH → ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d)
      (X M δ v : ℝ), 4 ≤ M → M ≤ X → (d : ℝ) ≤ M →
      1 / M ≤ δ → δ ≤ 1 / 4 → |v| ≤ 1 / 2 →
      ‖shortCharacterSum χ (upperBracket step δ) X M v -
        shortCharacterPole χ (upperBracket step δ) X M v‖ ≤
        shortCharacterMajorant shortConstant d M δ v
  interior :
    DirichletGRH → ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d)
      (X M v : ℝ), 4 ≤ M → M ≤ X → (d : ℝ) ≤ M → |v| ≤ 1 / 2 →
      ‖shortCharacterSum χ bump.weight X M v - shortCharacterPole χ bump.weight X M v‖ ≤
        shortCharacterMajorant shortConstant d M (1 / 4) v
  dampedLong :
    DirichletGRH → ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d)
      (X ξ : ℝ), 2 ≤ X → (d : ℝ) ≤ X → 1 / (2 * X) ≤ ξ → ξ ≤ 1 / 2 →
      (∫ v in (-ξ)..ξ, ‖longCharacterSum χ X v - longCharacterPole χ X v‖ ^ 2) ≤
        longConstant * X * ξ * (Real.log X) ^ 2

end

end FareyGoldbach.APAsymmetricGoldbach

/-! ## Product moments and Fourier coefficient assembly -/

open scoped BigOperators Interval
open Set MeasureTheory

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

/-- A half-open Farey cell in the local coordinate, with the two adjacent denominators. -/
def mediantCell (q qLeft qRight : ℕ) : Set ℝ :=
  Ioc (-(1 / ((q : ℝ) * ((q : ℝ) + qLeft))))
    (1 / ((q : ℝ) * ((q : ℝ) + qRight)))

/-- The same cell on the real line, using the circle representative for the displacement. -/
def wrappedMediantCell (center : ℝ) (q qLeft qRight : ℕ) : Set ℝ :=
  (fun α => wrap (α - center)) ⁻¹' mediantCell q qLeft qRight

private theorem mediantRadius_bounds {K q d : ℕ}
    (hq : 0 < q) (hK : 0 < K) (hqK : q ≤ K) (hdK : d ≤ K) (hsum : K < q + d) :
    1 / (2 * (q : ℝ) * (K : ℝ)) ≤ 1 / ((q : ℝ) * ((q : ℝ) + (d : ℝ))) ∧
      1 / ((q : ℝ) * ((q : ℝ) + (d : ℝ))) ≤ 1 / ((q : ℝ) * (K : ℝ)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hqK' : (q : ℝ) ≤ K := by exact_mod_cast hqK
  have hdK' : (d : ℝ) ≤ K := by exact_mod_cast hdK
  have hs : (K : ℝ) ≤ (q : ℝ) + d := by exact_mod_cast hsum.le
  constructor
  · apply one_div_le_one_div_of_le (mul_pos hq' (lt_of_lt_of_le hK' hs))
    calc
      (q : ℝ) * ((q : ℝ) + d) ≤ (q : ℝ) * (2 * (K : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hq'.le
      _ = 2 * (q : ℝ) * K := by ring
  · exact one_div_le_one_div_of_le (mul_pos hq' hK')
      (mul_le_mul_of_nonneg_left hs hq'.le)

/-- The inner and outer Farey radii from the adjacent-denominator inequalities. -/
theorem fareyMediantCell_bounds {K q qLeft qRight : ℕ}
    (hq : 0 < q) (hqK : q ≤ K) (hleft : qLeft ≤ K) (hright : qRight ≤ K)
    (hl : K < q + qLeft) (hr : K < q + qRight) :
    Ioo (-(1 / (2 * (q : ℝ) * (K : ℝ)))) (1 / (2 * (q : ℝ) * (K : ℝ))) ⊆
        mediantCell q qLeft qRight ∧
      mediantCell q qLeft qRight ⊆
        Icc (-(1 / ((q : ℝ) * (K : ℝ)))) (1 / ((q : ℝ) * (K : ℝ))) := by
  have left := mediantRadius_bounds hq (hq.trans_le hqK) hqK hleft hl
  have right := mediantRadius_bounds hq (hq.trans_le hqK) hqK hright hr
  constructor
  · intro β hβ
    exact ⟨lt_of_le_of_lt (neg_le_neg left.1) hβ.1, hβ.2.le.trans right.1⟩
  · intro β hβ
    exact ⟨(neg_le_neg left.2).trans hβ.1.le, hβ.2.trans right.2⟩

/-- The definition applies across the circle boundary and gives measurable cells. -/
theorem wrappedMediantCell_measurable (center : ℝ) (q qLeft qRight : ℕ) :
    MeasurableSet (wrappedMediantCell center q qLeft qRight) := by
  exact (measurable_wrap.comp (measurable_id.sub measurable_const)) measurableSet_Ioc

/-- Integer translations preserve the wrapped cell, including at center zero. -/
theorem wrappedMediantCell_add_int (center α : ℝ) (j : ℤ) (q qLeft qRight : ℕ) :
    α + (j : ℝ) ∈ wrappedMediantCell center q qLeft qRight ↔
      α ∈ wrappedMediantCell center q qLeft qRight := by
  have h : α + (j : ℝ) - center = (α - center) + (j : ℝ) := by ring
  change wrap (α + (j : ℝ) - center) ∈ mediantCell q qLeft qRight ↔
    wrap (α - center) ∈ mediantCell q qLeft qRight
  rw [h, wrap_add_int]

/-- The completed numerator sum in the original target variable. -/
theorem completedArc_phase_sum {r b₁ b₂ N q : ℕ} {k : ℤ}
    (hr : 0 < r) (hq : 0 < q) (hqr : Nat.Coprime q r) (hN : b₁ + b₂ ≤ N)
    (hcoord : (r : ℤ) * k + (b₁ : ℤ) + (b₂ : ℤ) = N) :
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      e (-((a : ℝ) * (rInv r q : ℝ) * (b₁ : ℝ) / (q : ℝ))) *
      e (-((a : ℝ) * (rInv r q : ℝ) * (b₂ : ℝ) / (q : ℝ))) *
      e (-((k : ℝ) * ((a : ℝ) / (q : ℝ)))) =
        ramanujanSum q N := by
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have hN' : (b₁ : ℤ) + (b₂ : ℤ) ≤ N := by exact_mod_cast hN
  have hk : 0 ≤ k := by
    by_contra! h
    have := mul_neg_of_pos_of_neg hr' h
    linarith
  lift k to ℕ using hk
  have heq : r * k + b₁ + b₂ = N := by exact_mod_cast hcoord
  rw [← heq]
  simpa using (sum_modelCoeff_mul_e_eq_ramanujan (r := r)
    (b₁ := b₁) (b₂ := b₂) (k := k) hq hqr)

/-- Monotone endpoint interpolation for a nonnegative linear main term.
The lower endpoint and upper endpoint use the same error tolerance. -/
theorem geometricGrid_interpolate {M₁ M M₂ τ ε s a R₁ R R₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hlo : M₁ ≤ M) (hhi : M ≤ M₂)
    (hstep : M₂ ≤ (1 + τ) * M₁)
    (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (hs : 0 ≤ s) (ha : 0 ≤ a)
    (hR₁ : R₁ ≤ R) (hR₂ : R ≤ R₂)
    (h₁ : |R₁ - M₁ * a * s| ≤ ε * (M₁ * a))
    (h₂ : |R₂ - M₂ * a * s| ≤ ε * (M₂ * a)) :
    |R - M * a * s| ≤ (ε * (1 + τ) + τ * s) * (M * a) := by
  have h1τ : 0 ≤ 1 + τ := by positivity
  have hM : 0 ≤ M := hM₁.trans hlo
  have upper : M₂ ≤ (1 + τ) * M :=
    hstep.trans (mul_le_mul_of_nonneg_left hlo h1τ)
  have width : M₂ - M₁ ≤ τ * M := by
    have := mul_le_mul_of_nonneg_left hlo hτ
    nlinarith
  have hMl : (M - M₁) * a * s ≤ τ * M * a * s :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) ha) hs
  have hMu : (M₂ - M) * a * s ≤ τ * M * a * s :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) ha) hs
  have hElo : ε * (M₁ * a) ≤ ε * (((1 + τ) * M) * a) := by
    apply mul_le_mul_of_nonneg_left _ hε
    apply mul_le_mul_of_nonneg_right _ ha
    have := mul_nonneg hτ hM
    nlinarith
  have hEhi : ε * (M₂ * a) ≤ ε * (((1 + τ) * M) * a) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right upper ha) hε
  obtain ⟨hlower, _⟩ := abs_le.mp h₁
  obtain ⟨_, hupper⟩ := abs_le.mp h₂
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- The four factors on the unit interval in the AP Fourier argument. -/
structure ProductArcData where
  retained : Set ℝ
  short : ℝ → ℂ
  long : ℝ → ℂ
  shortPole : ℝ → ℂ
  longPole : ℝ → ℂ

def ProductArcData.shortError (d : ProductArcData) (α : ℝ) : ℂ :=
  d.short α - d.shortPole α

def ProductArcData.majorLong (d : ProductArcData) : ℝ → ℂ :=
  d.retained.indicator fun α => d.shortPole α * (d.long α - d.longPole α)

def ProductArcData.omittedPole (d : ProductArcData) : ℝ → ℂ :=
  d.retainedᶜ.indicator d.shortPole

def ProductArcData.residual (d : ProductArcData) (α : ℝ) : ℂ :=
  d.short α * d.long α -
    d.retained.indicator (fun β => d.shortPole β * d.longPole β) α

private theorem product_decomposition (d : ProductArcData) (α : ℝ) :
    d.residual α = d.majorLong α + d.shortError α * d.long α +
      d.omittedPole α * d.long α := by
  classical
  by_cases h : α ∈ d.retained
  · have hc : α ∉ d.retainedᶜ := by simpa
    simp [ProductArcData.residual, ProductArcData.majorLong, ProductArcData.shortError,
      ProductArcData.omittedPole, h, hc]
    ring
  · have hc : α ∈ d.retainedᶜ := h
    simp [ProductArcData.residual, ProductArcData.majorLong, ProductArcData.shortError,
      ProductArcData.omittedPole, h, hc]
    ring

private theorem norm_sum_three_sq_le (x y z : ℂ) :
    ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ - ‖z‖),
    sq_nonneg (‖y‖ - ‖z‖)]

private def unitMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

/-- Inputs to the product assembly before division by the progression normalizer.
The main arc moment is the pole--long residual contribution, with the finite
totient sum still present. The other inputs are one-factor estimates. -/
structure ProductMomentBounds (d : ProductArcData)
    (r Q : ℕ) (X M D C₁ C₂ C₃ C₄ C₅ : ℝ) : Prop where
  integrableResidual : Integrable (fun α => ‖d.residual α‖ ^ 2) unitMeasure
  integrableMajor : Integrable (fun α => ‖d.majorLong α‖ ^ 2) unitMeasure
  integrableLong : Integrable (fun α => ‖d.long α‖ ^ 2) unitMeasure
  majorMoment :
    ∫ α, ‖d.majorLong α‖ ^ 2 ∂unitMeasure ≤
      C₁ * ((r : ℝ) / r.totient) ^ 2 * X * (Real.log X) ^ 2 * (M / r) *
        ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q r),
          (q : ℝ) * (ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2
  harmonicMoment :
    (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q r),
          (q : ℝ) * (ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2)
      ≤ C₂ * Real.log (2 * Q)
  longMoment :
    ∫ α, ‖d.long α‖ ^ 2 ∂unitMeasure ≤ C₃ * (X * Real.log X / r.totient)
  shortPointwise : ∀ α, ‖d.shortError α‖ ^ 2 ≤
      C₄ * (D ^ 2 * M * Real.sqrt (M / r) * (Real.log (2 * r * M)) ^ 2)
  omittedPointwise : ∀ α, ‖d.omittedPole α‖ ^ 2 ≤
      C₅ * ((M / r.totient) ^ 2 * (Real.log (Real.log (3 * Q))) ^ 2 / (Q : ℝ) ^ 2)

/-- Three unnormalized contributions, obtained by the pointwise product identity and
one application of integral monotonicity. -/
private theorem productMoment_split (d : ProductArcData) {U V : ℝ}
    (hI : Integrable (fun α => ‖d.residual α‖ ^ 2) unitMeasure)
    (hA : Integrable (fun α => ‖d.majorLong α‖ ^ 2) unitMeasure)
    (hB : Integrable (fun α => ‖d.long α‖ ^ 2) unitMeasure)
    (hU : ∀ α, ‖d.shortError α‖ ^ 2 ≤ U)
    (hV : ∀ α, ‖d.omittedPole α‖ ^ 2 ≤ V) :
    ∫ α, ‖d.residual α‖ ^ 2 ∂unitMeasure ≤
      3 * ((∫ α, ‖d.majorLong α‖ ^ 2 ∂unitMeasure) +
        U * (∫ α, ‖d.long α‖ ^ 2 ∂unitMeasure) +
        V * (∫ α, ‖d.long α‖ ^ 2 ∂unitMeasure)) := by
  have hUb := hB.const_mul U
  have hVb := hB.const_mul V
  have hR := ((hA.add hUb).add hVb).const_mul 3
  have hp (α : ℝ) : ‖d.residual α‖ ^ 2 ≤
      3 * (‖d.majorLong α‖ ^ 2 + U * ‖d.long α‖ ^ 2 + V * ‖d.long α‖ ^ 2) := by
    rw [product_decomposition]
    apply (norm_sum_three_sq_le _ _ _).trans
    simp only [norm_mul, mul_pow]
    gcongr
    · exact hU α
    · exact hV α
  calc
    (∫ α, ‖d.residual α‖ ^ 2 ∂unitMeasure) ≤
        ∫ α, (3 * (‖d.majorLong α‖ ^ 2 + U * ‖d.long α‖ ^ 2 +
          V * ‖d.long α‖ ^ 2)) ∂unitMeasure := integral_mono hI hR hp
    _ = _ := by
      have h₁ := integral_add (hA.add hUb) hVb
      have h₂ := integral_add hA hUb
      simp only [Pi.add_apply, integral_const_mul] at h₁ h₂
      rw [integral_const_mul, h₁, h₂]

private theorem shortRow_normalize {r φ X M L T D : ℝ}
    (hr : 0 < r) (hφ : 0 < φ) (hM : 0 < M) :
    (D ^ 2 * M * Real.sqrt (M / r) * T ^ 2) * (X * L / φ) =
      ((X / r) * (M * r / φ ^ 2) ^ 2) *
        (D ^ 2 * ((φ / r) ^ 3 * (r * Real.sqrt r) * L * T ^ 2 / Real.sqrt M)) := by
  rw [Real.sqrt_div hM.le]
  have hm' : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM).ne'
  have hr' : Real.sqrt r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  have hms := Real.sq_sqrt hM.le
  have hrs := Real.sq_sqrt hr.le
  field_simp
  linear_combination (D ^ 2 * T ^ 2 * X * L * r) * hms -
    (D ^ 2 * T ^ 2 * X * L * M) * hrs

/-- The progression main-term mass, with the singular series removed. -/
def scaleCore (r : ℕ) (M : ℝ) : ℝ := M * r / (r.totient : ℝ) ^ 2

/-- The normalizing denominator for the squared Fourier residual. -/
def budgetNormalizer (r : ℕ) (X M : ℝ) : ℝ := (X / (r : ℝ)) * scaleCore r M ^ 2

def majorRow (r Q : ℕ) (X M : ℝ) : ℝ :=
  (r.totient : ℝ) ^ 2 * (Real.log X) ^ 2 * Real.log (2 * Q) / M

def mixedRow (r : ℕ) (X M : ℝ) : ℝ :=
  ((r.totient : ℝ) / r) ^ 3 * ((r : ℝ) * Real.sqrt r) *
    Real.log X * (Real.log (2 * r * M)) ^ 2 / Real.sqrt M

def omittedRow (r Q : ℕ) (X : ℝ) : ℝ :=
  ((r.totient : ℝ) / r) * Real.log X * (Real.log (Real.log (3 * Q))) ^ 2 /
    (Q : ℝ) ^ 2

/-- The cutoffs on the progression and the retained Farey denominators. -/
structure ProductRange (r K Q : ℕ) (X M : ℝ) : Prop where
  Xlarge : 2 ≤ X
  rpos : 0 < r
  rBound : (r : ℝ) ≤ X ^ (2 / 5 : ℝ)
  Mpos : 1 ≤ M
  Mbound : M ≤ X
  centerOrder : K = ⌊Real.sqrt (M / r)⌋₊
  Qpos : 2 ≤ Q
  Qbound : Q ≤ K

/-- The three progression-normalized Fourier rows. The constants record
the underlying character, energy, and kernel estimates. -/
theorem productBudget_three_rows (d : ProductArcData) {r K Q : ℕ}
    {X M D C₁ C₂ C₃ C₄ C₅ : ℝ}
    (range : ProductRange r K Q X M)
    (h₁ : 0 ≤ C₁) (h₄ : 0 ≤ C₄) (h₅ : 0 ≤ C₅)
    (moments : ProductMomentBounds d r Q X M D C₁ C₂ C₃ C₄ C₅) :
    (∫ α in (0 : ℝ)..1, ‖d.residual α‖ ^ 2) / budgetNormalizer r X M ≤
      3 * (C₁ * C₂ * majorRow r Q X M + C₃ * C₄ * (D ^ 2 * mixedRow r X M) +
        C₃ * C₅ * omittedRow r Q X) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hX : 0 < X := by linarith [range.Xlarge]
  have hr : (0 : ℝ) < r := by exact_mod_cast range.rpos
  have hφ : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr range.rpos
  have hM : 0 < M := by linarith [range.Mpos]
  have hL : 0 ≤ Real.log X := Real.log_nonneg (by linarith [range.Xlarge])
  have hQ : (0 : ℝ) < Q := by
    exact_mod_cast (show 0 < Q from (by decide : 0 < 2).trans_le range.Qpos)
  have hnorm : 0 < budgetNormalizer r X M := by
    unfold budgetNormalizer scaleCore
    positivity
  apply (div_le_iff₀ hnorm).2
  apply (productMoment_split d moments.integrableResidual moments.integrableMajor
    moments.integrableLong moments.shortPointwise moments.omittedPointwise).trans
  have hMajor := moments.majorMoment.trans
    (mul_le_mul_of_nonneg_left moments.harmonicMoment (by positivity))
  have hMixed := mul_le_mul_of_nonneg_left moments.longMoment
    (show 0 ≤ C₄ * (D ^ 2 * M * Real.sqrt (M / r) * (Real.log (2 * r * M)) ^ 2) by positivity)
  have hOmit := mul_le_mul_of_nonneg_left moments.longMoment
    (show 0 ≤ C₅ * ((M / r.totient) ^ 2 * (Real.log (Real.log (3 * Q))) ^ 2 / (Q : ℝ) ^ 2)
      by positivity)
  have step := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hMajor hMixed) hOmit)
    (show (0 : ℝ) ≤ 3 by norm_num)
  refine step.trans_eq ?_
  have majorNormalize :
      C₁ * ((r : ℝ) / r.totient) ^ 2 * X * (Real.log X) ^ 2 * (M / r) *
        (C₂ * Real.log (2 * Q)) =
      budgetNormalizer r X M * (C₁ * C₂ * majorRow r Q X M) := by
    unfold budgetNormalizer scaleCore majorRow
    field_simp
  have mixedNormalize :
      C₄ * (D ^ 2 * M * Real.sqrt (M / r) * (Real.log (2 * r * M)) ^ 2) *
        (C₃ * (X * Real.log X / r.totient)) =
      budgetNormalizer r X M * (C₃ * C₄ * (D ^ 2 * mixedRow r X M)) := by
    have h := shortRow_normalize (X := X) (L := Real.log X)
      (T := Real.log (2 * r * M)) (D := D) hr hφ hM
    unfold budgetNormalizer scaleCore mixedRow
    linear_combination (C₃ * C₄) * h
  have omittedNormalize :
      C₅ * ((M / r.totient) ^ 2 * (Real.log (Real.log (3 * Q))) ^ 2 / (Q : ℝ) ^ 2) *
        (C₃ * (X * Real.log X / r.totient)) =
      budgetNormalizer r X M * (C₃ * C₅ * omittedRow r Q X) := by
    unfold budgetNormalizer scaleCore omittedRow
    field_simp
  rw [majorNormalize, mixedNormalize, omittedNormalize]
  ring

private def unitCoeff (F : ℝ → ℂ) (k : ℕ) : ℂ :=
  ∫ α in (0 : ℝ)..1, F α * e (-((k : ℝ) * α))

/-- Bessel assembly for completed coefficients and removal of the common damping.
The two Fourier coefficients in the assumptions are the uncompleted short-long product
and the retained-arc pole product. The assumption on the latter is a pointwise
estimate for extending the pole integral. -/
theorem completedProduct_error
    {s : Finset ℕ} {J : ℕ} (hsub : s ⊆ Finset.range J)
    {X B C : ℝ} (hX : 0 < X)
    {N : ℕ → ℕ} {count main : ℕ → ℝ}
    {damped truncated : ℕ → ℂ} {F : ℝ → ℂ}
    (hN : ∀ k ∈ s, (N k : ℝ) ≤ 2 * X)
    (hF : Measurable F) (hB : ∀ α, ‖F α‖ ≤ B)
    (hDamped : ∀ k ∈ s, (damped k).re = Real.exp (-(N k : ℝ) / X) * count k)
    (hResidual : ∀ k ∈ s, unitCoeff F k = damped k - truncated k)
    (hCompletion : ∀ k ∈ s,
      |(truncated k).re - Real.exp (-(N k : ℝ) / X) * main k| ≤ C) :
    ∃ err : ℕ → ℝ,
      (∀ k ∈ s, |count k - main k - err k| ≤ Real.exp 2 * C) ∧
      (∑ k ∈ s, (err k) ^ 2) ≤
        Real.exp 4 * (∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2) := by
  let err (k : ℕ) : ℝ := Real.exp ((N k : ℝ) / X) * (unitCoeff F k).re
  have hexp (k : ℕ) (hk : k ∈ s) : Real.exp ((N k : ℝ) / X) ≤ Real.exp 2 :=
    Real.exp_le_exp.mpr ((div_le_iff₀ hX).2 (hN k hk))
  refine ⟨err, ?_, ?_⟩
  · intro k hk
    have hCanc : Real.exp ((N k : ℝ) / X) * Real.exp (-(N k : ℝ) / X) = 1 := by
      rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
    have hEq : count k - main k - err k =
        Real.exp ((N k : ℝ) / X) *
          ((truncated k).re - Real.exp (-(N k : ℝ) / X) * main k) := by
      dsimp [err]
      rw [hResidual k hk, Complex.sub_re, hDamped k hk]
      linear_combination (main k - count k) * hCanc
    rw [hEq, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hexp k hk) (hCompletion k hk) (abs_nonneg _) (by positivity)
  · have hSquare (k : ℕ) (hk : k ∈ s) :
        (err k) ^ 2 ≤ Real.exp 4 * ‖unitCoeff F k‖ ^ 2 := by
      have he : Real.exp ((N k : ℝ) / X) ^ 2 ≤ Real.exp 4 := by
        have hFour : Real.exp (2 : ℝ) ^ 2 = Real.exp 4 := by
          rw [sq, ← Real.exp_add]
          norm_num
        rw [← hFour]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (hexp k hk) _
      have hr : (unitCoeff F k).re ^ 2 ≤ ‖unitCoeff F k‖ ^ 2 := by
        simpa only [sq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (unitCoeff F k)) 2
      dsimp [err]
      rw [mul_pow]
      exact mul_le_mul he hr (sq_nonneg _) (by positivity)
    calc
      (∑ k ∈ s, (err k) ^ 2) ≤ ∑ k ∈ s, Real.exp 4 * ‖unitCoeff F k‖ ^ 2 :=
        Finset.sum_le_sum hSquare
      _ = Real.exp 4 * (∑ k ∈ s, ‖unitCoeff F k‖ ^ 2) := by rw [Finset.mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => sq_nonneg _)).trans
          (bessel_intervalIntegral hF hB J)

/-- Insert the Fourier product budget into the Bessel completion inequality. -/
theorem completedProduct_error_threeRows (d : ProductArcData)
    {r K Q J : ℕ} {s : Finset ℕ} (hsub : s ⊆ Finset.range J)
    {X M D C₁ C₂ C₃ C₄ C₅ B C : ℝ} (range : ProductRange r K Q X M)
    (h₁ : 0 ≤ C₁) (h₄ : 0 ≤ C₄) (h₅ : 0 ≤ C₅)
    (moments : ProductMomentBounds d r Q X M D C₁ C₂ C₃ C₄ C₅)
    {N : ℕ → ℕ} {count main : ℕ → ℝ} {damped truncated : ℕ → ℂ}
    (hN : ∀ k ∈ s, (N k : ℝ) ≤ 2 * X)
    (hF : Measurable d.residual) (hB : ∀ α, ‖d.residual α‖ ≤ B)
    (hDamped : ∀ k ∈ s, (damped k).re = Real.exp (-(N k : ℝ) / X) * count k)
    (hResidual : ∀ k ∈ s, unitCoeff d.residual k = damped k - truncated k)
    (hCompletion : ∀ k ∈ s,
      |(truncated k).re - Real.exp (-(N k : ℝ) / X) * main k| ≤ C) :
    ∃ err : ℕ → ℝ,
      (∀ k ∈ s, |count k - main k - err k| ≤ Real.exp 2 * C) ∧
      (∑ k ∈ s, (err k) ^ 2) ≤ Real.exp 4 *
        (3 * (C₁ * C₂ * majorRow r Q X M + C₃ * C₄ * (D ^ 2 * mixedRow r X M) +
          C₃ * C₅ * omittedRow r Q X)) * budgetNormalizer r X M := by
  have hX : 0 < X := by linarith [range.Xlarge]
  have hr : (0 : ℝ) < r := by exact_mod_cast range.rpos
  have hφ : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr range.rpos
  have hM : 0 < M := by linarith [range.Mpos]
  have hn : 0 < budgetNormalizer r X M := by
    unfold budgetNormalizer scaleCore
    positivity
  obtain ⟨err, hErr, hSum⟩ := completedProduct_error hsub hX hN hF hB
    hDamped hResidual hCompletion
  have hBudget := (div_le_iff₀ hn).1 (productBudget_three_rows d range h₁ h₄ h₅ moments)
  refine ⟨err, hErr, hSum.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hBudget (Real.exp_pos _).le

/-- The contribution of one omitted local interval in completing a Farey arc. -/
theorem completedArc_tail_bound {f : ℝ → ℂ} {t C : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1 / 2) (hC : 0 ≤ C)
    (hf : IntervalIntegrable f volume t (1 / 2))
    (hdecay : ∀ x ∈ Icc t (1 / 2), ‖f x‖ ≤ C * x ^ (-2 : ℝ)) :
    ‖∫ x in t..(1 / 2 : ℝ), f x‖ ≤ C / t := by
  have hz : (0 : ℝ) ∉ [[t, (1 / 2 : ℝ)]] := by
    rw [uIcc_of_le ht₁]
    intro h
    exact (not_le_of_gt ht) h.1
  have hg : IntervalIntegrable (fun x : ℝ => C * x ^ (-2 : ℝ)) volume t (1 / 2) :=
    (intervalIntegral.intervalIntegrable_rpow (r := -2) (Or.inr hz)).const_mul C
  have hint :
      (∫ x in t..(1 / 2 : ℝ), C * x ^ (-2 : ℝ)) = C * (t⁻¹ - 2) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (r := -2) (Or.inr ⟨by norm_num, hz⟩)]
    congr 1
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
    ring_nf
  calc
    ‖∫ x in t..(1 / 2 : ℝ), f x‖ ≤ ∫ x in t..(1 / 2 : ℝ), ‖f x‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht₁
    _ ≤ ∫ x in t..(1 / 2 : ℝ), C * x ^ (-2 : ℝ) :=
      intervalIntegral.integral_mono_on ht₁ hf.norm hg hdecay
    _ = C * (t⁻¹ - 2) := hint
    _ ≤ C / t := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num)) hC
end

end FareyGoldbach.APAsymmetricGoldbach

/-! ## Clipped progression bracket mass -/

open scoped BigOperators

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

/-- Progression indices with positive lattice value at most U and strictly less than N. -/
def clippedIndices (r : ℕ) (b U N : ℝ) : Finset ℤ :=
  Finset.Ioc ⌊-b / r⌋ (min ⌊(U - b) / r⌋ (⌈(N - b) / r⌉ - 1))

private theorem mem_clippedIndices {r : ℕ} {b U N : ℝ} {k : ℤ} (hr : 0 < r) :
    k ∈ clippedIndices r b U N ↔
      0 < b + r * (k : ℝ) ∧ b + r * (k : ℝ) ≤ U ∧ b + r * (k : ℝ) < N := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  simp only [clippedIndices, Finset.mem_Ioc, le_min_iff, Int.floor_lt, Int.le_floor]
  have hceil : k ≤ ⌈(N - b) / (r : ℝ)⌉ - 1 ↔
      (k : ℝ) < (N - b) / r := by
    rw [← Int.lt_ceil]
    omega
  rw [hceil, div_lt_iff₀ hr', le_div_iff₀ hr', lt_div_iff₀ hr']
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by linarith [mul_comm (k : ℝ) (r : ℝ)],
      by linarith [mul_comm (k : ℝ) (r : ℝ)],
      by linarith [mul_comm (k : ℝ) (r : ℝ)]⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by linarith [mul_comm (k : ℝ) (r : ℝ)],
      by linarith [mul_comm (k : ℝ) (r : ℝ)],
      by linarith [mul_comm (k : ℝ) (r : ℝ)]⟩

private theorem card_clippedIndices (r : ℕ) (b U N : ℝ) :
    ((clippedIndices r b U N).card : ℝ) =
      max (((min ⌊(U - b) / (r : ℝ)⌋ (⌈(N - b) / (r : ℝ)⌉ - 1) : ℤ) : ℝ) -
        (⌊-b / (r : ℝ)⌋ : ℝ)) 0 := by
  unfold clippedIndices
  rw [Int.card_Ioc]
  norm_cast
  exact Int.toNat_eq_max _

private theorem clippedCount_upper {r : ℕ} {b U N : ℝ} (hr : 0 < r) (hU : 0 ≤ U) :
    ((clippedIndices r b U N).card : ℝ) ≤ U / r + 1 := by
  have hrf : (0 : ℝ) < r := by exact_mod_cast hr
  have hfloor := Int.floor_le ((U - b) / (r : ℝ))
  have hlo := Int.lt_floor_add_one (-b / (r : ℝ))
  have hc : ((min ⌊(U - b) / (r : ℝ)⌋ (⌈(N - b) / (r : ℝ)⌉ - 1) : ℤ) : ℝ)
      ≤ (⌊(U - b) / (r : ℝ)⌋ : ℝ) := by exact_mod_cast min_le_left _ _
  rw [card_clippedIndices, max_le_iff]
  have hf : (⌊(U - b) / (r : ℝ)⌋ : ℝ) ≤ U / r - b / r :=
    hfloor.trans_eq (sub_div U b (r : ℝ))
  have hn : -(b / (r : ℝ)) = -b / (r : ℝ) := by ring
  have hlo' : -(b / (r : ℝ)) < (⌊-b / (r : ℝ)⌋ : ℝ) + 1 := hn.trans_lt hlo
  constructor
  · linarith
  · positivity

private theorem clippedCount_lower {r : ℕ} {b U N : ℝ} (hr : 0 < r) (hUN : U ≤ N) :
    U / r - 1 ≤ ((clippedIndices r b U N).card : ℝ) := by
  have hrf : (0 : ℝ) < r := by exact_mod_cast hr
  have hhi := Int.lt_floor_add_one ((U - b) / (r : ℝ))
  have hlo := Int.floor_le (-b / (r : ℝ))
  have hceil := Int.le_ceil ((N - b) / (r : ℝ))
  have hdiv : (U - b) / (r : ℝ) ≤ (N - b) / (r : ℝ) :=
    div_le_div_of_nonneg_right (sub_le_sub_right hUN _) hrf.le
  rw [card_clippedIndices]
  apply le_trans _ (le_max_left _ _)
  push_cast
  rw [le_sub_iff_add_le, le_min_iff]
  simp only [sub_div, neg_div] at hhi hlo hdiv hceil ⊢
  constructor <;> linarith

/-- The discrete, paired main-term mass in the internal progression coordinate. -/
def pairedLatticeMass (r : ℕ) (b M N δ : ℝ) (w : ℝ → ℝ) : ℝ :=
  ∑ k ∈ clippedIndices r b ((1 + δ) * M) N, w ((b + r * (k : ℝ)) / M)

/-- Bracket mass including the endpoint where the second summand would be zero.
The error remains valid when the short endpoint contains at most one lattice site. -/
theorem pairedLatticeMass_bracket {r : ℕ} {b M N δ : ℝ} {w : ℝ → ℝ}
    (hr : 0 < r) (hM : 0 < M) (hMN : M ≤ N)
    (hδ : 0 ≤ δ) (_hδ' : δ ≤ 1)
    (hw₀ : ∀ u, 0 ≤ w u) (hw₁ : ∀ u, w u ≤ 1)
    (hflat : ∀ u, 0 ≤ u → u ≤ 1 - δ → w u = 1) :
    |pairedLatticeMass r b M N δ w - M / r| ≤ δ * (M / r) + 1 := by
  have hUp : 0 ≤ (1 + δ) * M := by positivity
  have hLow : (1 - δ) * M ≤ N := by
    exact (mul_le_of_le_one_left hM.le (by linarith)).trans hMN
  have hsub : clippedIndices r b ((1 - δ) * M) N ⊆
      clippedIndices r b ((1 + δ) * M) N := by
    intro k hk
    obtain ⟨h₁, h₂, h₃⟩ := (mem_clippedIndices hr).1 hk
    exact (mem_clippedIndices hr).2
      ⟨h₁, h₂.trans (mul_le_mul_of_nonneg_right (by linarith) hM.le), h₃⟩
  have h₀ : ((clippedIndices r b ((1 - δ) * M) N).card : ℝ) ≤
      pairedLatticeMass r b M N δ w := by
    unfold pairedLatticeMass
    calc
      ((clippedIndices r b ((1 - δ) * M) N).card : ℝ) =
          ∑ k ∈ clippedIndices r b ((1 - δ) * M) N, w ((b + r * (k : ℝ)) / M) := by
        trans ∑ _ ∈ clippedIndices r b ((1 - δ) * M) N, (1 : ℝ)
        · simp
        · apply Finset.sum_congr rfl
          intro i hi
          obtain ⟨h₁, h₂, _⟩ := (mem_clippedIndices hr).1 hi
          rw [hflat _ (div_nonneg h₁.le hM.le) (by rwa [div_le_iff₀ hM])]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hw₀ _)
  have h₁ : pairedLatticeMass r b M N δ w ≤
      ((clippedIndices r b ((1 + δ) * M) N).card : ℝ) := by
    unfold pairedLatticeMass
    calc
      _ ≤ ∑ _ ∈ clippedIndices r b ((1 + δ) * M) N, (1 : ℝ) :=
        Finset.sum_le_sum (fun _ _ => hw₁ _)
      _ = _ := by simp
  have hu := h₁.trans (clippedCount_upper hr hUp)
  have hl := (clippedCount_lower hr hLow).trans h₀
  rw [mul_div_assoc, add_mul] at hu
  rw [mul_div_assoc, sub_mul] at hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end FareyGoldbach.APAsymmetricGoldbach

/-! ## Positive interior bump -/

open scoped BigOperators

namespace FareyGoldbach.APAsymmetricGoldbach

/-- A positive plateau inside the unit interval gives uniform positive paired lattice mass.
The last guard says the plateau contains at least two progression spacings. -/
theorem pairedLatticeMass_interior_lower {r : ℕ} {b M N δ s t c : ℝ} {w : ℝ → ℝ}
    (hr : 0 < r) (hM : 0 < M) (hMN : M ≤ N) (hδ : 0 ≤ δ)
    (hs : 0 < s) (_hst : s < t) (ht : t < 1) (hc : 0 < c)
    (hw₀ : ∀ u, 0 ≤ w u) (hw : ∀ u, s ≤ u → u ≤ t → c ≤ w u)
    (hwidth : 2 ≤ (t - s) * (M / r)) :
    (c * (t - s) / 2) * (M / r) ≤ pairedLatticeMass r b M N δ w := by
  let a := (s * M - b) / (r : ℝ)
  let z := (t * M - b) / (r : ℝ)
  let S : Finset ℤ := Finset.Icc ⌈a⌉ ⌊z⌋
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hlen : z - a = (t - s) * (M / r) := by
    dsimp [a, z]
    ring
  have hceil := Int.ceil_lt_add_one a
  have hfloor := Int.lt_floor_add_one z
  have hfit : ⌈a⌉ ≤ ⌊z⌋ + 1 := by
    have hfitR : (⌈a⌉ : ℝ) ≤ (⌊z⌋ : ℝ) + 1 := by linarith
    exact_mod_cast hfitR
  have hcard : (S.card : ℝ) = (⌊z⌋ : ℝ) + 1 - (⌈a⌉ : ℝ) := by
    exact_mod_cast Int.card_Icc_of_le ⌈a⌉ ⌊z⌋ hfit
  have hcount : (t - s) * (M / r) - 1 ≤ (S.card : ℝ) := by
    rw [hcard]
    linarith
  have hlocation (k : ℤ) (hk : k ∈ S) :
      s * M ≤ b + r * (k : ℝ) ∧ b + r * (k : ℝ) ≤ t * M := by
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    have hleft := (div_le_iff₀ hrR).mp (Int.ceil_le.mp hk₁)
    have hright := (le_div_iff₀ hrR).mp (Int.le_floor.mp hk₂)
    exact ⟨by linarith [mul_comm (k : ℝ) (r : ℝ)],
      by linarith [mul_comm (k : ℝ) (r : ℝ)]⟩
  have hsub : S ⊆ clippedIndices r b ((1 + δ) * M) N := by
    intro k hk
    obtain ⟨hk₁, hk₂⟩ := hlocation k hk
    have hstart : 0 < s * M := mul_pos hs hM
    have hstop : t * M < M := mul_lt_of_lt_one_left hM ht
    have hcap : M ≤ (1 + δ) * M := le_mul_of_one_le_left hM.le (by linarith)
    exact (mem_clippedIndices hr).2
      ⟨hstart.trans_le hk₁, hk₂.trans (hstop.le.trans hcap),
        hk₂.trans_lt (hstop.trans_le hMN)⟩
  have hm : c * (S.card : ℝ) ≤ pairedLatticeMass r b M N δ w := by
    unfold pairedLatticeMass
    calc
      c * (S.card : ℝ) = ∑ _k ∈ S, c := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ ∑ k ∈ S, w ((b + r * (k : ℝ)) / M) := by
        refine Finset.sum_le_sum fun k hk => ?_
        obtain ⟨hk₁, hk₂⟩ := hlocation k hk
        exact hw _ ((le_div_iff₀ hM).mpr hk₁) ((div_le_iff₀ hM).mpr hk₂)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hw₀ _)
  calc
    (c * (t - s) / 2) * (M / r) = c * ((t - s) * (M / r) / 2) := by ring
    _ ≤ c * ((t - s) * (M / r) - 1) := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      linarith
    _ ≤ c * (S.card : ℝ) := mul_le_mul_of_nonneg_left hcount hc.le
    _ ≤ _ := hm

end FareyGoldbach.APAsymmetricGoldbach

/-! ## Comparison of the budget rows -/

open scoped BigOperators

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

def budgetTotientConstant : ℝ := (2 : ℝ) ^ 16

private theorem totientRatio_pow_le (r j : ℕ) (hr : 0 < r) {z : ℝ}
    (hj : (j : ℝ) / 16 ≤ z) :
    ((r : ℝ) / r.totient) ^ j ≤ budgetTotientConstant ^ j * (r : ℝ) ^ z := by
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast (Nat.succ_le_of_lt hr)
  calc
    ((r : ℝ) / r.totient) ^ j ≤ (budgetTotientConstant * (r : ℝ) ^ (1 / 16 : ℝ)) ^ j := by
      apply pow_le_pow_left₀ (by positivity) _ _
      exact div_totient_le_rpow_sixteenth r hr
    _ = budgetTotientConstant ^ j * (r : ℝ) ^ ((j : ℝ) / 16) := by
      rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ (r : ℝ))]
      congr 2
      ring
    _ ≤ budgetTotientConstant ^ j * (r : ℝ) ^ z :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁ hj)
        (by unfold budgetTotientConstant; positivity)

private theorem mixedRow_in_progression (r : ℕ) (hr : 0 < r) (X M : ℝ) (hM : 0 < M) :
    mixedRow r X M =
      (r : ℝ) * Real.log X * (Real.log (2 * r * M)) ^ 2 /
        (((r : ℝ) / r.totient) ^ 3 * Real.sqrt (M / r)) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hp : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hr
  rw [Real.sqrt_div hM.le]
  unfold mixedRow
  field_simp [ne_of_gt (Real.sqrt_pos.2 hr'), ne_of_gt (Real.sqrt_pos.2 hM)]

private theorem fareyFloor_comparable {m c : ℝ} {K Q : ℕ}
    (hc : 0 < c) (hc₁ : c ≤ 1) (hK : K = ⌊Real.sqrt m⌋₊)
    (hQ : Q = ⌊c * K⌋₊) (hQ₂ : 2 ≤ Q) :
    c * Real.sqrt m / 4 ≤ (Q : ℝ) ∧ (Q : ℝ) ≤ Real.sqrt m := by
  have hKs : (K : ℝ) ≤ Real.sqrt m := hK ▸ Nat.floor_le (by positivity)
  have hKs' : Real.sqrt m < (K : ℝ) + 1 := hK ▸ Nat.lt_floor_add_one _
  have hQs : (Q : ℝ) ≤ c * K := hQ ▸ Nat.floor_le (by positivity)
  have hQs' : c * (K : ℝ) < (Q : ℝ) + 1 := hQ ▸ Nat.lt_floor_add_one _
  have hQ₂' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ₂
  have hk₀ : (0 : ℝ) ≤ K := by positivity
  have hcK : c * (K : ℝ) ≤ K := mul_le_of_le_one_left hk₀ hc₁
  have h := mul_le_mul_of_nonneg_left hKs'.le hc.le
  constructor
  · linarith
  · exact hQs.trans (hcK.trans hKs)

set_option maxHeartbeats 800000 in
/-- The four comparisons in (21). The constant \(2^{16}\) comes from
the existing elementary totient bound and can be replaced by any sharper one. -/
theorem budget_comparison_dominantRow {r K Q : ℕ} {X M c : ℝ}
    (hr : 0 < r) (hM : 1 ≤ M) (hMX : M ≤ X) (hX : Real.exp 1 ≤ X)
    (ht : 1 ≤ Real.log (2 * r * M))
    (hc : 0 < c) (hc₁ : c ≤ 1) (hK : K = ⌊Real.sqrt (M / r)⌋₊)
    (hQ : Q = ⌊c * K⌋₊) (hQ₂ : 2 ≤ Q) :
    majorRow r Q X M ≤ budgetTotientConstant ^ 4 * mixedRow r X M ^ 2 ∧
    omittedRow r Q X ≤ 64 * budgetTotientConstant ^ 5 / c ^ 2 * mixedRow r X M ^ 2 ∧
    (1 : ℝ) / Q ≤ 4 * budgetTotientConstant ^ 3 / c * mixedRow r X M ∧
    (r : ℝ) * (Real.log X) ^ 2 / X ≤
      budgetTotientConstant ^ 3 * mixedRow r X M * (Real.log X / Real.sqrt X) := by
  let L := Real.log X
  let T := Real.log (2 * (r : ℝ) * M)
  let m := M / (r : ℝ)
  let s := (r : ℝ) / r.totient
  let P := mixedRow r X M
  let J := Real.log (Real.log (3 * (Q : ℝ)))
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have hC : 0 < budgetTotientConstant := by norm_num [budgetTotientConstant]
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast (Nat.succ_le_of_lt hr)
  have hp : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hr
  have hq₂ : (2 : ℝ) ≤ Q := by exact_mod_cast hQ₂
  have hq : (0 : ℝ) < Q := by linarith
  have hM₀ : 0 < M := by linarith
  have hX₀ : 0 < X := hM₀.trans_le hMX
  have hm : 0 < m := div_pos hM₀ hr₀
  have hs : 0 < s := div_pos hr₀ hp
  have hL : 1 ≤ L := Real.le_log_iff_exp_le hX₀ |>.2 hX
  have hT : 1 ≤ T := ht
  have hL₀ : 0 < L := by linarith
  have hT₀ : 0 < T := by linarith
  have hmS : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hTSq : 1 ≤ T ^ 2 := by nlinarith
  have hf := fareyFloor_comparable hc hc₁ hK hQ hQ₂
  have hPM : P = (r : ℝ) * L * T ^ 2 / (s ^ 3 * Real.sqrt m) :=
    mixedRow_in_progression r hr X M hM₀
  have hP : 0 < P := by rw [hPM]; positivity
  have hQm : (Q : ℝ) ≤ M := hf.2.trans ((Real.sqrt_le_iff).2
    ⟨by linarith, (div_le_self hM₀.le hr₁).trans (by nlinarith)⟩)
  have hlogQ : Real.log (2 * (Q : ℝ)) ≤ T := by
    apply Real.log_le_log (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hr₁ hM₀.le]
  have hJ : J ≤ 2 * T := by
    have h3 : (0 : ℝ) < 3 * Q := by positivity
    have hlogPos : 0 < Real.log (3 * (Q : ℝ)) := Real.log_pos (by linarith)
    have hLe : Real.log (3 * (Q : ℝ)) ≤ Real.log ((2 * (r : ℝ) * M)^2) := by
      apply Real.log_le_log h3
      have hBase : M ≤ 2 * (r : ℝ) * M := by nlinarith [mul_le_mul_of_nonneg_right hr₁ hM₀.le]
      have hBase2 : 2 * M ≤ 2 * (r : ℝ) * M := by nlinarith [mul_le_mul_of_nonneg_right hr₁ hM₀.le]
      have hPow := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * M) hBase2 2
      nlinarith
    calc
      J ≤ Real.log (3 * (Q : ℝ)) := (Real.log_le_sub_one_of_pos hlogPos).trans (by linarith)
      _ ≤ Real.log ((2 * (r : ℝ) * M)^2) := hLe
      _ = 2 * T := by rw [Real.log_pow]; norm_num [T]
  have hJ₂ : J ^ 2 ≤ 4 * T ^ 2 := by
    have hJ₀ : 0 ≤ J := by
      apply Real.log_nonneg
      apply (Real.le_log_iff_exp_le (by positivity)).2
      linarith [Real.exp_one_lt_three]
    nlinarith [mul_nonneg (sub_nonneg.mpr hJ) (show 0 ≤ 2 * T + J by positivity)]
  have hs₃ : s ^ 3 ≤ budgetTotientConstant ^ 3 * (r : ℝ) := by
    simpa using (totientRatio_pow_le r 3 hr (z := 1) (by norm_num))
  have hs₃' : s ^ 3 ≤ budgetTotientConstant ^ 3 * Real.sqrt r := by
    rw [Real.sqrt_eq_rpow]
    exact totientRatio_pow_le r 3 hr (by norm_num)
  have hs₄ : s ^ 4 ≤ budgetTotientConstant ^ 4 * (r : ℝ) := by
    simpa using (totientRatio_pow_le r 4 hr (z := 1) (by norm_num))
  have hs₅ : s ^ 5 ≤ budgetTotientConstant ^ 5 * (r : ℝ) ^ 2 := by
    simpa [Real.rpow_two] using (totientRatio_pow_le r 5 hr (z := 2) (by norm_num))
  have hms := Real.sq_sqrt hm.le
  have hNorm₁ : majorRow r Q X M =
      P^2 * (s^4 / r) * (Real.log (2 * Q) / T^4) := by
    unfold majorRow
    rw [hPM]
    field_simp
    rw [hms]
    dsimp [s, m, L]
    field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hNorm₁]
    have hlog₄ : Real.log (2 * Q) / T^4 ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).2
      have h₄ : T ≤ T ^ 4 := by
        simpa using (pow_le_pow_right₀ hT (show 1 ≤ (4 : ℕ) by decide))
      linarith
    have hs₄' : s ^ 4 / r ≤ budgetTotientConstant ^ 4 :=
      (div_le_iff₀ hr₀).2 hs₄
    apply le_trans (mul_le_of_le_one_right (by positivity) hlog₄)
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hs₄' (sq_nonneg P)
  · have hsQ : (c * Real.sqrt m) ^ 2 ≤ 16 * (Q : ℝ) ^ 2 := by
      have h' : c * Real.sqrt m ≤ 4 * (Q : ℝ) := by linarith [hf.1]
      have h2 := pow_le_pow_left₀ (mul_nonneg hc.le hmS.le) h' 2
      nlinarith
    have hInverse : (1 : ℝ) / (Q : ℝ) ^ 2 ≤ 16 / (c ^ 2 * m) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      simpa [mul_pow, hms] using hsQ
    have hO : omittedRow r Q X = (L * J^2 / s) * (1 / (Q : ℝ)^2) := by
      unfold omittedRow
      dsimp [L, J, s]
      field_simp
    have hRow :
        (L * J^2 / s) * (16 / (c^2 * m)) =
          (16 / c^2) * P^2 * (s^5 / (r : ℝ)^2) * (J^2/(L*T^4)) := by
      rw [hPM]
      field_simp
      rw [hms]
    rw [hO]
    apply (mul_le_mul_of_nonneg_left hInverse (by positivity)).trans
    rw [hRow]
    have hs₅' : s^5 / (r : ℝ)^2 ≤ budgetTotientConstant^5 := (div_le_iff₀ (by positivity)).2 hs₅
    have hJ₄ : J^2 / (L*T^4) ≤ 4 := by
      apply (div_le_iff₀ (by positivity)).2
      have hh : T^2 ≤ T^4 := pow_le_pow_right₀ hT (by norm_num)
      have hll : T^4 ≤ L*T^4 := le_mul_of_one_le_left (by positivity) hL
      linarith
    have hStep := mul_le_mul hs₅' hJ₄ (by positivity) (by positivity)
    calc
      (16 / c^2) * P^2 * (s^5 / (r : ℝ)^2) * (J^2/(L*T^4)) =
          (16 / c^2) * P^2 * ((s^5 / (r : ℝ)^2) * (J^2/(L*T^4))) := by ring
      _ ≤ (16 / c^2) * P^2 * (budgetTotientConstant^5 * 4) :=
        mul_le_mul_of_nonneg_left hStep (by positivity)
      _ = _ := by ring
  · have stage : 1 / Real.sqrt m ≤ budgetTotientConstant^3 * P := by
      rw [hPM]
      apply (div_le_iff₀ hmS).2
      have hLt : (r : ℝ) ≤ (r : ℝ) * L * T^2 := by
        exact (le_mul_of_one_le_right hr₀.le hL).trans
          (le_mul_of_one_le_right (by positivity) hTSq)
      have h := (hs₃.trans (mul_le_mul_of_nonneg_left hLt (by positivity)))
      field_simp
      nlinarith
    have hqBound : (1 : ℝ) / Q ≤ 4 / (c * Real.sqrt m) := by
      rw [div_le_div_iff₀ hq (by positivity)]
      linarith [hf.1]
    apply hqBound.trans
    calc
      4 / (c * Real.sqrt m) = (4 / c) * (1 / Real.sqrt m) := by ring
      _ ≤ (4 / c) * (budgetTotientConstant^3 * P) :=
        mul_le_mul_of_nonneg_left stage (by positivity)
      _ = _ := by ring
  · have hrS : 0 < Real.sqrt r := Real.sqrt_pos.2 hr₀
    have hratio : (r : ℝ) * L^2 / X =
      (P * (L / Real.sqrt X)) *
        (s^3 / Real.sqrt r) * (Real.sqrt M / Real.sqrt X) * (1 / T^2) := by
      rw [hPM]
      dsimp [m]
      rw [Real.sqrt_div hM₀.le]
      field_simp [ne_of_gt hrS, ne_of_gt (Real.sqrt_pos.2 hX₀)]
      exact Real.sq_sqrt hX₀.le
    rw [hratio]
    have hsqrtM : Real.sqrt M / Real.sqrt X ≤ 1 := by
      exact (div_le_one (Real.sqrt_pos.2 hX₀)).2 (Real.sqrt_le_sqrt hMX)
    have hinT : 1 / T^2 ≤ 1 := (div_le_one (by positivity)).2 hTSq
    have hsig : s^3 / Real.sqrt r ≤ budgetTotientConstant^3 := (div_le_iff₀ hrS).2 hs₃'
    calc
      _ ≤ (P * (L / Real.sqrt X)) * (s^3 / Real.sqrt r) * (Real.sqrt M / Real.sqrt X) :=
        mul_le_of_le_one_right (by positivity) hinT
      _ ≤ (P * (L / Real.sqrt X)) * (s^3 / Real.sqrt r) :=
        mul_le_of_le_one_right (by positivity) hsqrtM
      _ ≤ (P * (L / Real.sqrt X)) * budgetTotientConstant^3 :=
        mul_le_mul_of_nonneg_left hsig (by positivity)
      _ = _ := by ring

end

end FareyGoldbach.APAsymmetricGoldbach

/-! ## Geometric grids and the three asymptotic margin comparisons -/

namespace FareyGoldbach.APAsymmetricGoldbach

open Filter
open scoped BigOperators Topology

noncomputable def totientRatio (r : ℕ) : ℝ :=
  (r.totient : ℝ) / (r : ℝ)

noncomputable def dominantRowCore (r : ℕ) (X M : ℝ) : ℝ :=
  totientRatio r ^ 3 * (r : ℝ) ^ (3 / 2 : ℝ) *
    Real.log X * Real.log (2 * (r : ℝ) * M) ^ 2 / Real.sqrt M

private theorem totientRatio_nonneg (r : ℕ) : 0 ≤ totientRatio r := by
  unfold totientRatio
  positivity

private theorem totientRatio_le_one {r : ℕ} (hr : 0 < r) : totientRatio r ≤ 1 := by
  unfold totientRatio
  exact (div_le_one (by exact_mod_cast hr)).mpr (by exact_mod_cast Nat.totient_le r)

private theorem dominantRowCore_nonneg (r : ℕ) {X M : ℝ} (hX : 1 ≤ X) :
    0 ≤ dominantRowCore r X M := by
  unfold dominantRowCore
  have := totientRatio_nonneg r
  have := Real.log_nonneg hX
  positivity

private theorem rpow_three_halves (x : ℝ) (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = Real.sqrt (x ^ 3) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast x 3, ← Real.rpow_mul hx]
  norm_num

private theorem dominantRowCore_le_sqrt {r : ℕ} {X M C V : ℝ}
    (hr : 0 < r) (hX : 1 ≤ X) (hV : 0 ≤ V)
    (hlog : Real.log X * Real.log (2 * (r : ℝ) * M) ^ 2 ≤ C * V) :
    dominantRowCore r X M ≤ C * Real.sqrt ((r : ℝ) ^ 3 * V ^ 2 / M) := by
  have hrpow : 0 ≤ (r : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hρ3 : totientRatio r ^ 3 ≤ 1 :=
    (pow_le_pow_left₀ (totientRatio_nonneg r) (totientRatio_le_one hr) 3).trans_eq (by simp)
  have hL := Real.log_nonneg hX
  have hremove :
      totientRatio r ^ 3 * ((r : ℝ) ^ (3 / 2 : ℝ) *
          (Real.log X * Real.log (2 * (r : ℝ) * M) ^ 2)) ≤
      1 * ((r : ℝ) ^ (3 / 2 : ℝ) *
          (Real.log X * Real.log (2 * (r : ℝ) * M) ^ 2)) :=
    mul_le_mul_of_nonneg_right hρ3 (by positivity)
  calc
    dominantRowCore r X M
        ≤ (r : ℝ) ^ (3 / 2 : ℝ) *
            (Real.log X * Real.log (2 * (r : ℝ) * M) ^ 2) / Real.sqrt M := by
          unfold dominantRowCore
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          simpa only [one_mul, mul_assoc] using hremove
    _ ≤ (r : ℝ) ^ (3 / 2 : ℝ) * (C * V) / Real.sqrt M :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hrpow) (Real.sqrt_nonneg _)
    _ = C * Real.sqrt ((r : ℝ) ^ 3 * V ^ 2 / M) := by
      rw [Real.sqrt_div (by positivity : 0 ≤ (r : ℝ) ^ 3 * V ^ 2),
        Real.sqrt_mul (by positivity : 0 ≤ (r : ℝ) ^ 3), Real.sqrt_sq hV,
        rpow_three_halves _ (by positivity)]
      ring

private theorem longLog_upper {r : ℕ} {X M : ℝ}
    (hr : 0 < r) (hX : 2 ≤ X) (hrX : (r : ℝ) ≤ X) (hM : 0 < M) (hMX : M ≤ X) :
    Real.log (2 * (r : ℝ) * M) ≤ 3 * Real.log X := by
  have hX₀ : 0 < X := by linarith
  have hr₀ : 0 < (r : ℝ) := by exact_mod_cast hr
  have hnum : 2 * (r : ℝ) * M ≤ X ^ 3 := by
    calc
      2 * (r : ℝ) * M ≤ X * X * X := by
        gcongr
      _ = X ^ 3 := by ring
  simpa [Real.log_pow] using Real.log_le_log (by positivity) hnum

private theorem power_le_long_scale {r : ℕ → ℕ} {X : ℕ → ℝ} {θ b : ℝ}
    (hX : Tendsto X atTop atTop) (hθ : θ < 1)
    (hupper : ∀ᶠ j in atTop, (r j : ℝ) ≤ b * X j ^ θ) :
    ∀ᶠ j in atTop, (r j : ℝ) ≤ X j := by
  have ht := (tendsto_rpow_atTop (show 0 < 1 - θ by linarith)).comp hX
  filter_upwards [hupper, hX.eventually_gt_atTop 0, ht.eventually_ge_atTop b] with j hh hx hj
  change b ≤ X j ^ (1 - θ) at hj
  calc
    (r j : ℝ) ≤ b * X j ^ θ := hh
    _ ≤ X j ^ (1 - θ) * X j ^ θ :=
      mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg hx.le _)
    _ = X j := by
      rw [← Real.rpow_add hx, show 1 - θ + θ = 1 by ring, Real.rpow_one]

/-- The power-sized modulus regime of Corollary 2. The lower comparison
records the stated two-sided modulus scale. -/
theorem power_margin_tendsto_zero {r : ℕ → ℕ} {X M : ℕ → ℝ} {θ : ℝ}
    (hX : Tendsto X atTop atTop) (hθ : 0 < θ ∧ θ < 1 / 3)
    (hrsize : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ᶠ j in atTop, a * X j ^ θ ≤ (r j : ℝ) ∧ (r j : ℝ) ≤ b * X j ^ θ)
    (hr : ∀ᶠ j in atTop, 0 < r j)
    (hM : ∀ᶠ j in atTop, 1 ≤ M j ∧ M j ≤ X j)
    (hMargin : Tendsto (fun j => (r j : ℝ) ^ 3 * Real.log (X j) ^ 6 / M j)
      atTop (𝓝 0)) :
    Tendsto (fun j => dominantRowCore (r j) (X j) (M j)) atTop (𝓝 0) := by
  obtain ⟨a, b, ha, hb, hsize⟩ := hrsize
  have hrX := power_le_long_scale hX (show θ < 1 by linarith [hθ.2])
    (hsize.mono fun _ hj => hj.2)
  have hlim : Tendsto (fun j => 9 * Real.sqrt ((r j : ℝ) ^ 3 * Real.log (X j) ^ 6 / M j))
      atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hMargin).const_mul (9 : ℝ)
  refine squeeze_zero' ?_ ?_ hlim
  · exact (hX.eventually_ge_atTop 2).mono fun j hj =>
      dominantRowCore_nonneg (r j) (show 1 ≤ X j by linarith)
  · filter_upwards [hX.eventually_ge_atTop 2, hrX, hr, hM] with j hj hrj hr₀ hMj
    have hXj : 1 ≤ X j := by linarith
    have hM₀ : 0 < M j := by linarith [hMj.1]
    have hr₁ : 1 ≤ (r j : ℝ) := by exact_mod_cast hr₀
    have hL := Real.log_nonneg hXj
    have hT := Real.log_nonneg (show 1 ≤ 2 * (r j : ℝ) * M j by
      calc
        (1 : ℝ) ≤ 2 * 1 * 1 := by norm_num
        _ ≤ _ := by gcongr; exact hMj.1)
    have hT' := longLog_upper hr₀ hj hrj hM₀ hMj.2
    have hLT : Real.log (X j) * Real.log (2 * (r j : ℝ) * M j) ^ 2 ≤
        9 * Real.log (X j) ^ 3 := by
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT hT' 2) hL
      nlinarith only [hh]
    calc
      dominantRowCore (r j) (X j) (M j)
          ≤ 9 * Real.sqrt ((r j : ℝ) ^ 3 * (Real.log (X j) ^ 3) ^ 2 / M j) :=
        dominantRowCore_le_sqrt hr₀ hXj (by positivity) hLT
      _ = _ := by congr 2; ring

private theorem dominantRowCore_decay {r : ℕ} {X M₁ M₂ : ℝ}
    (hr : 0 < r) (hX : 1 ≤ X) (hM₁ : 0 < M₁) (hM₁₂ : M₁ ≤ M₂)
    (hT₁ : 8 ≤ Real.log (2 * (r : ℝ) * M₁)) :
    dominantRowCore r X M₂ ≤
      dominantRowCore r X M₁ * Real.exp (-(Real.log (M₂ / M₁)) / 4) := by
  let s := Real.log (M₂ / M₁)
  let T₁ := Real.log (2 * (r : ℝ) * M₁)
  let T₂ := Real.log (2 * (r : ℝ) * M₂)
  let C := totientRatio r ^ 3 * (r : ℝ) ^ (3 / 2 : ℝ) * Real.log X
  have hM₂ := hM₁.trans_le hM₁₂
  have hr₀ : 0 < (r : ℝ) := by exact_mod_cast hr
  have hs : 0 ≤ s := Real.log_nonneg ((one_le_div hM₁).mpr hM₁₂)
  have hC : 0 ≤ C := by
    have := totientRatio_nonneg r
    have := Real.log_nonneg hX
    dsimp [C]
    positivity
  have hsum : T₂ = T₁ + s := by
    dsimp [T₂, T₁, s]
    rw [← Real.log_mul (by positivity : 2 * (r : ℝ) * M₁ ≠ 0)
      (by positivity : M₂ / M₁ ≠ 0)]
    congr 1
    field_simp
  change 8 ≤ T₁ at hT₁
  have hT₂ : 0 ≤ T₂ := by rw [hsum]; linarith
  have ht : T₂ ≤ T₁ * Real.exp (s / 8) := by
    have hlinear := Real.add_one_le_exp (s / 8)
    calc
      T₂ = T₁ + s := hsum
      _ ≤ T₁ * (s / 8 + 1) := by nlinarith only [mul_nonneg hs (sub_nonneg.mpr hT₁)]
      _ ≤ T₁ * Real.exp (s / 8) := mul_le_mul_of_nonneg_left hlinear (by linarith)
  have hsq : T₂ ^ 2 ≤ T₁ ^ 2 * Real.exp (s / 4) := by
    calc
      T₂ ^ 2 ≤ (T₁ * Real.exp (s / 8)) ^ 2 := pow_le_pow_left₀ hT₂ ht 2
      _ = T₁ ^ 2 * Real.exp (s / 4) := by
        rw [mul_pow, show Real.exp (s / 8) ^ 2 = Real.exp (s / 4) by
          rw [pow_two, ← Real.exp_add]
          congr 1
          ring]
  have hsqrt : Real.sqrt M₂ = Real.sqrt M₁ * Real.exp (s / 2) := by
    calc
      Real.sqrt M₂ = Real.sqrt (M₁ * (M₂ / M₁)) := by congr 1; field_simp
      _ = Real.sqrt M₁ * Real.sqrt (M₂ / M₁) := Real.sqrt_mul hM₁.le _
      _ = _ := by
        rw [Real.sqrt_eq_rpow (M₂ / M₁), Real.rpow_def_of_pos (by positivity)]
        simp only [s, div_eq_mul_inv, one_mul]
  have hsplit : Real.exp (s / 4) = Real.exp (s / 2) * Real.exp (-s / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change C * T₂ ^ 2 / Real.sqrt M₂ ≤ C * T₁ ^ 2 / Real.sqrt M₁ * Real.exp (-s / 4)
  rw [hsqrt]
  calc
    _ ≤ C * (T₁ ^ 2 * Real.exp (s / 4)) / (Real.sqrt M₁ * Real.exp (s / 2)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC) (by positivity)
    _ = _ := by rw [hsplit]; field_simp

private theorem dominantRowCore_antitone {r : ℕ} {X M₁ M₂ : ℝ}
    (hr : 0 < r) (hX : 1 ≤ X) (hM₁ : 0 < M₁) (hM₁₂ : M₁ ≤ M₂)
    (hT₁ : 8 ≤ Real.log (2 * (r : ℝ) * M₁)) :
    dominantRowCore r X M₂ ≤ dominantRowCore r X M₁ := by
  refine (dominantRowCore_decay hr hX hM₁ hM₁₂ hT₁).trans ?_
  have hlog : 0 ≤ Real.log (M₂ / M₁) :=
    Real.log_nonneg ((one_le_div hM₁).mpr hM₁₂)
  calc
    _ ≤ dominantRowCore r X M₁ * 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith))
        (dominantRowCore_nonneg r hX)
    _ = _ := mul_one _

private theorem clipLog_upper {r : ℕ} {X M b B : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hb : 0 < b) (_hB : 0 < B)
    (hL : 1 ≤ Real.log X) (hℓ : 1 ≤ Real.log (Real.log X))
    (hrB : (r : ℝ) ≤ b * (Real.log X) ^ B)
    (hclip : M ≤ (r : ℝ) ^ 3 * Real.log X ^ 3) :
    Real.log (2 * (r : ℝ) * M) ≤
      (|Real.log 2| + 4 * |Real.log b| + 4 * B + 3) * Real.log (Real.log X) := by
  have hr₀ : 0 < (r : ℝ) := by exact_mod_cast hr
  have hL₀ : 0 < Real.log X := by linarith
  have hscale : Real.log (r : ℝ) ≤ Real.log b + B * Real.log (Real.log X) := by
    have h := Real.log_le_log hr₀ hrB
    rw [Real.log_mul hb.ne' (by positivity), Real.log_rpow hL₀] at h
    exact h
  have hbound : 2 * (r : ℝ) * M ≤ 2 * (r : ℝ) ^ 4 * Real.log X ^ 3 := calc
    _ ≤ 2 * (r : ℝ) * ((r : ℝ) ^ 3 * Real.log X ^ 3) :=
      mul_le_mul_of_nonneg_left hclip (by positivity)
    _ = _ := by ring
  have hh := Real.log_le_log (by positivity : 0 < 2 * (r : ℝ) * M) hbound
  rw [Real.log_mul (by positivity : 2 * (r : ℝ) ^ 4 ≠ 0) (by positivity),
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity),
      Real.log_pow, Real.log_pow] at hh
  have hbabs := le_abs_self (Real.log b)
  have h2abs := le_abs_self (Real.log 2)
  have hbmul : |Real.log b| ≤ |Real.log b| * Real.log (Real.log X) :=
    le_mul_of_one_le_right (abs_nonneg _) hℓ
  have h2mul : |Real.log 2| ≤ |Real.log 2| * Real.log (Real.log X) :=
    le_mul_of_one_le_right (abs_nonneg _) hℓ
  norm_num at hh
  nlinarith only [hh, hscale, hbabs, h2abs, hbmul, h2mul]

/-- The polylogarithmic modulus regime, with a reciprocal diverging margin. -/
theorem polylog_margin_tendsto_zero {r : ℕ → ℕ} {X M : ℕ → ℝ} {B : ℝ}
    (hX : Tendsto X atTop atTop) (hB : 0 < B)
    (hrsize : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ᶠ j in atTop, a * (Real.log (X j)) ^ B ≤ (r j : ℝ) ∧
        (r j : ℝ) ≤ b * (Real.log (X j)) ^ B)
    (hr : ∀ᶠ j in atTop, 0 < r j)
    (hM : ∀ᶠ j in atTop, 1 ≤ M j ∧ M j ≤ X j)
    (hMargin : Tendsto
      (fun j => (r j : ℝ) ^ 3 * Real.log (X j) ^ 2 * Real.log (Real.log (X j)) ^ 4 / M j)
      atTop (𝓝 0)) :
    Tendsto (fun j => dominantRowCore (r j) (X j) (M j)) atTop (𝓝 0) := by
  obtain ⟨a, b, ha, hb, hsize⟩ := hrsize
  let L := fun j => Real.log (X j)
  let ell := fun j => Real.log (L j)
  let A := fun j => (r j : ℝ) ^ 3 * (L j) ^ 2 * (ell j) ^ 4
  let H := fun j => min (M j) ((r j : ℝ) ^ 3 * (L j) ^ 3)
  let C := |Real.log 2| + 4 * |Real.log b| + 4 * B + 3
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hX
  have hEll : Tendsto ell atTop atTop := Real.tendsto_log_atTop.comp hL
  have hinit : Tendsto (fun j => A j / M j) atTop (𝓝 0) := hMargin
  have he : Tendsto (fun j => (ell j) ^ 4 / L j) atTop (𝓝 0) := by
    simpa [ell, Function.comp_def] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp hL)
  have hq : Tendsto (fun j => A j / H j) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (show Tendsto (fun j => A j / M j + (ell j)^4 / L j)
      atTop (𝓝 0) by simpa using hinit.add he)
    · filter_upwards [hL.eventually_ge_atTop 1, hM] with j hLj hMj
      have hH : 0 ≤ H j := by
        dsimp [H]
        exact le_min (by linarith [hMj.1]) (by positivity)
      exact div_nonneg (by dsimp [A]; positivity) hH
    · filter_upwards [hr, hL.eventually_ge_atTop 1, hM] with j hrj hLj hMj
      have hr₀ : 0 < (r j : ℝ) := by exact_mod_cast hrj
      have hL₀ : 0 < L j := by linarith
      have hM₀ : 0 < M j := by linarith [hMj.1]
      have halg : A j / ((r j : ℝ)^3 * (L j)^3) = (ell j)^4 / L j := by
        dsimp [A]
        field_simp
      dsimp only [H]
      rcases le_total (M j) ((r j : ℝ)^3 * (L j)^3) with hle | hle
      · rw [min_eq_left hle]
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right hle, halg]
        exact le_add_of_nonneg_left (by dsimp [A]; positivity)
  have hlim : Tendsto (fun j => C ^ 2 * Real.sqrt (A j / H j)) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hq).const_mul (C ^ 2)
  refine squeeze_zero' ?_ ?_ hlim
  · exact (hX.eventually_ge_atTop 1).mono fun j hj => dominantRowCore_nonneg (r j) hj
  · filter_upwards [hX.eventually_ge_atTop 2, hL.eventually_ge_atTop (Real.exp 8),
      hEll.eventually_ge_atTop 1, hM, hr, hsize,
      hinit.eventually_lt_const (show 0 < 1 / Real.exp 8 by positivity)] with
      j hXj hLj hEllj hMj hrj hsj hrati
    have hX₁ : 1 ≤ X j := by linarith
    have hExp₁ : (1 : ℝ) ≤ Real.exp 8 := Real.one_le_exp (by norm_num)
    have hLj₁ : 1 ≤ L j := hExp₁.trans hLj
    have hM₀ : 0 < M j := by linarith [hMj.1]
    have hr₁ : 1 ≤ (r j : ℝ) := by exact_mod_cast hrj
    have heA : 1 ≤ A j := by
      dsimp [A]
      calc
        (1 : ℝ) = (1 : ℝ)^3 * (1 : ℝ)^2 * (1 : ℝ)^4 := by norm_num
        _ ≤ _ := by gcongr
    have hMbig : Real.exp 8 ≤ M j := by
      have hh := (div_lt_div_iff₀ hM₀ (Real.exp_pos 8)).mp hrati
      exact (le_mul_of_one_le_left (Real.exp_pos 8).le heA).trans
        (by simpa only [one_mul] using hh.le)
    have hHbig : Real.exp 8 ≤ H j := by
      apply le_min hMbig
      calc
        Real.exp 8 ≤ L j := hLj
        _ ≤ L j * (L j) ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hLj₁)
        _ = (L j) ^ 3 := by ring
        _ ≤ (r j : ℝ)^3 * (L j)^3 :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr₁)
    have hH₀ := (Real.exp_pos 8).trans_le hHbig
    have h8 : 8 ≤ Real.log (2 * (r j : ℝ) * H j) := by
      rw [← Real.log_exp (8 : ℝ)]
      apply Real.log_le_log (Real.exp_pos _)
      calc
        Real.exp 8 ≤ H j := hHbig
        _ ≤ _ := le_mul_of_one_le_left hH₀.le (by linarith)
    have hT : Real.log (2 * (r j : ℝ) * H j) ≤ C * ell j :=
      clipLog_upper hrj hH₀ hb hB hLj₁ hEllj hsj.2 (min_le_right ..)
    have hLT : L j * Real.log (2 * (r j : ℝ) * H j) ^ 2 ≤
        C ^ 2 * (L j * (ell j) ^ 2) := by
      have hp := pow_le_pow_left₀ (show 0 ≤ Real.log (2 * (r j : ℝ) * H j) by linarith) hT 2
      have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ L j by linarith)
      nlinarith only [hh]
    calc
      dominantRowCore (r j) (X j) (M j) ≤ dominantRowCore (r j) (X j) (H j) :=
        dominantRowCore_antitone hrj hX₁ hH₀ (min_le_left ..) h8
      _ ≤ C^2 * Real.sqrt ((r j : ℝ)^3 * (L j * (ell j)^2)^2 / H j) :=
        dominantRowCore_le_sqrt hrj hX₁ (by positivity) hLT
      _ = C^2 * Real.sqrt (A j / H j) := by congr 2; dsimp [A]; ring

noncomputable def fullMargin (r : ℕ) (X : ℝ) : ℝ :=
  (r : ℝ) * totientRatio r ^ 2 * Real.log X ^ 2 / X ^ (1 / 3 : ℝ)

private theorem fullMargin_nonneg (r : ℕ) (X : ℝ) (hX : 0 ≤ X) : 0 ≤ fullMargin r X := by
  unfold fullMargin
  positivity

private theorem square_rpow_three_halves (x : ℝ) (hx : 0 ≤ x) :
    (x ^ 2) ^ (3 / 2 : ℝ) = x ^ 3 := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
  norm_num

private theorem dominantRowCore_eq_fullMargin {r : ℕ} {X M : ℝ}
    (hX : 1 < X) :
    dominantRowCore r X M =
      (fullMargin r X) ^ (3 / 2 : ℝ) *
        (Real.log (2 * (r : ℝ) * M) / Real.log X) ^ 2 *
          (Real.sqrt X / Real.sqrt M) := by
  have hX₀ : 0 < X := by linarith
  have hL := Real.log_pos hX
  unfold fullMargin dominantRowCore
  rw [Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    square_rpow_three_halves _ (totientRatio_nonneg r),
    square_rpow_three_halves _ hL.le,
    ← Real.rpow_mul hX₀.le (1 / 3) (3 / 2),
    show (1 / 3 : ℝ) * (3 / 2) = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow]
  have hroot := Real.sqrt_pos.mpr hX₀
  field_simp

private theorem fullMargin_comparison {r : ℕ} {X M a : ℝ}
    (hr : 0 < r) (hX : 2 ≤ X) (hrX : (r : ℝ) ≤ X)
    (ha : 0 < a) (hMall : a * X ≤ M ∧ M ≤ X)
    (hlogX : 2 * |Real.log a| ≤ Real.log X) :
    (fullMargin r X) ^ (3 / 2 : ℝ) ≤ 4 * dominantRowCore r X M ∧
      dominantRowCore r X M ≤ (9 / Real.sqrt a) * (fullMargin r X) ^ (3 / 2 : ℝ) := by
  have hX₀ : 0 < X := by linarith
  have hX₁ : 1 < X := by linarith
  have hM : 0 < M := (mul_pos ha hX₀).trans_le hMall.1
  have hr₁ : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hL := Real.log_pos hX₁
  let Q := Real.log (2 * (r : ℝ) * M) / Real.log X
  let C := (fullMargin r X) ^ (3 / 2 : ℝ)
  let W := Real.sqrt X / Real.sqrt M
  have hC : 0 ≤ C := Real.rpow_nonneg (fullMargin_nonneg r X hX₀.le) _
  have hlogM : Real.log a + Real.log X ≤ Real.log M := by
    have h := Real.log_le_log (mul_pos ha hX₀) hMall.1
    rwa [Real.log_mul ha.ne' hX₀.ne'] at h
  have hlogT : Real.log M ≤ Real.log (2 * (r : ℝ) * M) :=
    Real.log_le_log hM (le_mul_of_one_le_left hM.le (by linarith))
  have hQlo : 1 / 2 ≤ Q := by
    apply (le_div_iff₀ hL).mpr
    linarith only [hlogM, hlogT, hlogX, neg_abs_le (Real.log a)]
  have hQhi : Q ≤ 3 := (div_le_iff₀ hL).mpr (longLog_upper hr hX hrX hM hMall.2)
  have hWlo : 1 ≤ W := (one_le_div (Real.sqrt_pos.mpr hM)).mpr (Real.sqrt_le_sqrt hMall.2)
  have hWhi : W ≤ 1 / Real.sqrt a := by
    have hs := Real.sqrt_le_sqrt hMall.1
    rw [Real.sqrt_mul ha.le] at hs
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hM) (Real.sqrt_pos.mpr ha)).mpr
    simpa [mul_comm] using hs
  have hprodlo : C * ((1 / 2 : ℝ) ^ 2) * 1 ≤ C * Q^2 * W :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hQlo 2) hC)
      hWlo zero_le_one (by positivity)
  have hprodhi : C * 3 ^ 2 * (1 / Real.sqrt a) ≥ C * Q^2 * W :=
    mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show 0 ≤ Q by linarith) hQhi 2) hC) hWhi (by positivity) (by positivity)
  rw [dominantRowCore_eq_fullMargin hX₁]
  change C ≤ 4 * (C * Q ^ 2 * W) ∧ C * Q ^ 2 * W ≤ 9 / Real.sqrt a * C
  constructor
  · nlinarith only [hprodlo]
  · convert hprodhi using 1
    ring

/-- At full length the refined totient ratio criterion is equivalent to
vanishing of the dominant row. A fixed lower multiple and the cutoff ceiling
express the comparability of the cutoff with the target scale. -/
theorem full_margin_tendsto_zero {r : ℕ → ℕ} {X M : ℕ → ℝ}
    (hX : Tendsto X atTop atTop)
    (hr : ∀ᶠ j in atTop, 0 < r j ∧ (r j : ℝ) ≤ X j)
    (hM : ∃ a : ℝ, 0 < a ∧ ∀ᶠ j in atTop, a * X j ≤ M j ∧ M j ≤ X j) :
    Tendsto (fun j => fullMargin (r j) (X j)) atTop (𝓝 0) ↔
      Tendsto (fun j => dominantRowCore (r j) (X j) (M j)) atTop (𝓝 0) := by
  obtain ⟨a, ha, hMj⟩ := hM
  let C := fun j => (fullMargin (r j) (X j)) ^ (3 / 2 : ℝ)
  let F := fun j => dominantRowCore (r j) (X j) (M j)
  have hlog := Real.tendsto_log_atTop.comp hX
  have hbounds : ∀ᶠ j in atTop, C j ≤ 4 * F j ∧ F j ≤ (9 / Real.sqrt a) * C j := by
    filter_upwards [hX.eventually_ge_atTop 2, hr, hMj,
      hlog.eventually_ge_atTop (2 * |Real.log a|)] with j hXj hrj hMj' hLj
    exact fullMargin_comparison hrj.1 hXj hrj.2 ha hMj' hLj
  constructor
  · intro h
    have hC : Tendsto C atTop (𝓝 0) := by
      simpa [C, Function.comp_def, Real.zero_rpow (show (3 / 2 : ℝ) ≠ 0 by norm_num)] using
        (Real.continuousAt_rpow_const 0 (3 / 2) (Or.inr (by norm_num))).tendsto.comp h
    refine squeeze_zero' ?_ (hbounds.mono fun _ hh => hh.2) ?_
    · exact (hX.eventually_ge_atTop 1).mono fun j hXj => dominantRowCore_nonneg (r j) hXj
    · simpa using hC.const_mul (9 / Real.sqrt a)
  · intro h
    have hC : Tendsto C atTop (𝓝 0) := by
      refine squeeze_zero' ((hX.eventually_ge_atTop 0).mono fun j hx =>
        Real.rpow_nonneg (fullMargin_nonneg (r j) (X j) hx) _)
        (hbounds.mono fun _ hh => hh.1) ?_
      simpa [F] using h.const_mul (4 : ℝ)
    have hroot : Tendsto (fun j => (C j) ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow (show (2 / 3 : ℝ) ≠ 0 by norm_num)] using
        (Real.continuousAt_rpow_const 0 (2 / 3) (Or.inr (by norm_num))).tendsto.comp hC
    refine hroot.congr' ((hX.eventually_ge_atTop 0).mono fun j hx => ?_)
    dsimp [C]
    rw [← Real.rpow_mul (fullMargin_nonneg (r j) (X j) hx),
      show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one]

private theorem grid_inverse_gap {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    τ / 9 ≤ 1 - Real.exp (-(Real.log (1 + τ)) / 4) := by
  have h1 : 0 < 1 + τ := by linarith
  have hlog : τ / (1 + τ) ≤ Real.log (1 + τ) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
    rw [Real.log_inv] at h
    calc
      τ / (1 + τ) = 1 - (1 + τ)⁻¹ := by field_simp; ring
      _ ≤ _ := by linarith
  have hτ₂ : τ / 2 ≤ τ / (1 + τ) :=
    div_le_div_of_nonneg_left hτ.le h1 (by linarith)
  have hs : τ / 8 ≤ Real.log (1 + τ) / 4 := by linarith
  have hexp : 1 + τ / 8 ≤ Real.exp (Real.log (1 + τ) / 4) :=
    (by linarith : 1 + τ / 8 ≤ Real.log (1 + τ) / 4 + 1).trans (Real.add_one_le_exp _)
  have hq : Real.exp (-(Real.log (1 + τ)) / 4) ≤ 1 / (1 + τ / 8) := by
    rw [show -(Real.log (1 + τ)) / 4 = -(Real.log (1 + τ) / 4) by ring, Real.exp_neg,
      ← one_div]
    exact one_div_le_one_div_of_le (by linarith) hexp
  calc
    τ / 9 ≤ τ / (8 + τ) := div_le_div_of_nonneg_left hτ.le (by linarith) (by linarith)
    _ = 1 - 1 / (1 + τ / 8) := by field_simp; ring
    _ ≤ _ := sub_le_sub_left hq 1

/-- Sum the dominant row on a geometric prefix below the cutoff cap and at
the appended endpoint. The bound is independent of the length of the prefix. -/
theorem geometricGrid_decreasing_sum {r n : ℕ} {X M₀ τ : ℝ}
    (hr : 0 < r) (hX : 1 ≤ X) (hM₀ : 0 < M₀) (hMX : M₀ ≤ X)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hT : 8 ≤ Real.log (2 * (r : ℝ) * M₀)) :
    (∑ j ∈ (Finset.range n).filter (fun j => M₀ * (1 + τ) ^ j < X),
        dominantRowCore r X (M₀ * (1 + τ) ^ j)) +
        dominantRowCore r X X ≤ (10 / τ) * dominantRowCore r X M₀ := by
  let s := Real.log (1 + τ)
  let q := Real.exp (-s / 4)
  let F := dominantRowCore r X M₀
  have hF : 0 ≤ F := dominantRowCore_nonneg r hX
  have hq : 0 ≤ q := Real.exp_nonneg _
  have hgap : τ / 9 ≤ 1 - q := grid_inverse_gap hτ hτ₁
  have hgap₀ : 0 < 1 - q := (show 0 < τ / 9 by positivity).trans_le hgap
  have hterm (j : ℕ) : dominantRowCore r X (M₀ * (1 + τ) ^ j) ≤ F * q ^ j := by
    have hone : 1 ≤ (1 + τ) ^ j := one_le_pow₀ (by linarith)
    have hM : M₀ ≤ M₀ * (1 + τ) ^ j := le_mul_of_one_le_right hM₀.le hone
    have hlog : Real.log ((M₀ * (1 + τ) ^ j) / M₀) = (j : ℝ) * s := by
      rw [show M₀ * (1 + τ)^j / M₀ = (1 + τ)^j by field_simp, Real.log_pow]
    have hpow : Real.exp (-(Real.log ((M₀ * (1 + τ) ^ j) / M₀)) / 4) = q ^ j := by
      rw [hlog, show -((j : ℝ) * s) / 4 = (j : ℝ) * (-s / 4) by ring]
      exact Real.exp_nat_mul _ _
    simpa only [hpow] using dominantRowCore_decay hr hX hM₀ hM hT
  have hsum : (∑ j ∈ Finset.range n, q ^ j) ≤ 9 / τ := by
    rw [geom_sum_eq (show q ≠ 1 by linarith)]
    calc
      (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) := by
        rw [show q ^ n - 1 = -(1 - q ^ n) by ring, show q - 1 = -(1 - q) by ring]
        exact neg_div_neg_eq _ _
      _ ≤ 1 / (1 - q) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hq n]) hgap₀.le
      _ ≤ 1 / (τ / 9) := one_div_le_one_div_of_le (by positivity) hgap
      _ = _ := by ring
  have htail : dominantRowCore r X X ≤ F := dominantRowCore_antitone hr hX hM₀ hMX hT
  have hprefix :
      (∑ j ∈ (Finset.range n).filter (fun j => M₀ * (1 + τ)^j < X),
        dominantRowCore r X (M₀ * (1 + τ)^j)) ≤ F * (9 / τ) := by
    rw [Finset.sum_filter]
    calc
      _ ≤ ∑ j ∈ Finset.range n, F * q ^ j := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs
        · exact hterm j
        · positivity
      _ = F * (∑ j ∈ Finset.range n, q ^ j) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hF
  calc
    _ ≤ F * (9 / τ) + F := add_le_add hprefix htail
    _ = F * (9 / τ + 1) := by ring
    _ ≤ F * (10 / τ) := by
      apply mul_le_mul_of_nonneg_left _ hF
      have h := (one_le_div hτ).mpr hτ₁
      calc
        9 / τ + 1 ≤ 9 / τ + 1 / τ := by linarith only [h]
        _ = 10 / τ := by ring
    _ = _ := mul_comm _ _

private theorem totientRate_lower {r : ℕ} {a : ℝ} (hr : 0 < r) (ha : 3 / 16 ≤ a) :
    1 / (2 : ℝ) ^ 48 ≤ totientRatio r ^ 3 * (r : ℝ) ^ a := by
  have hr₀ : 0 < (r : ℝ) := by exact_mod_cast hr
  have hr₁ : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hρ : 0 < totientRatio r := by
    unfold totientRatio
    exact div_pos (by exact_mod_cast (Nat.totient_pos.mpr hr)) hr₀
  have hdiv : 1 / totientRatio r ≤ (2 : ℝ)^16 * (r : ℝ)^(1 / 16 : ℝ) := by
    simpa [totientRatio, one_div] using FareyGoldbach.div_totient_le_rpow_sixteenth r hr
  have h1 := (div_le_iff₀ hρ).mp hdiv
  have h3 := pow_le_pow_left₀ zero_le_one h1 3
  have hpow : ((r : ℝ) ^ (1 / 16 : ℝ)) ^ 3 = (r : ℝ) ^ (3 / 16 : ℝ) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hr₀.le]
    norm_num
  rw [one_pow, mul_pow, mul_pow, hpow] at h3
  have h3' : 1 ≤ (totientRatio r ^ 3 * (r : ℝ) ^ (3 / 16 : ℝ)) * (2 : ℝ) ^ 48 :=
    h3.trans_eq (by ring)
  exact ((div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ 48)).mpr h3').trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁ ha)
      (pow_nonneg hρ.le _))

private theorem log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by norm_num : (0 : ℝ) < 2))
  rw [Real.log_inv] at h
  norm_num at h ⊢
  linarith

private theorem row_eq_lattice {r : ℕ} {X M : ℝ} (hr : 0 < r) (hM : 0 < M) :
    dominantRowCore r X M =
      (totientRatio r ^ 3 * (r : ℝ)) * Real.log X *
        Real.log (2 * (r : ℝ) * M) ^ 2 / Real.sqrt (M / (r : ℝ)) := by
  have hr₀ : 0 < (r : ℝ) := by exact_mod_cast hr
  have hpow : (r : ℝ) ^ (3 / 2 : ℝ) = (r : ℝ) * Real.sqrt (r : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr₀, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [dominantRowCore, hpow, Real.sqrt_div hM.le]
  have hroot := Real.sqrt_pos.mpr hr₀
  field_simp

/-- The dominant row forces the Farey scale and the modulus guard. The
threshold in X may depend on the fixed multiplier c selecting Q. -/
theorem dominantRowCore_small_guards (c : ℝ) (hc : 0 < c) :
    ∃ Xstar : ℝ, 2 ≤ Xstar ∧
      ∀ {r : ℕ} {X M : ℝ}, Xstar ≤ X → 0 < r → 1 ≤ M → M ≤ X →
        dominantRowCore r X M < 1 →
        Real.log X ^ 2 / (2 : ℝ) ^ 100 < M / (r : ℝ) ∧
          2 ≤ ⌊c * (⌊Real.sqrt (M / (r : ℝ))⌋₊ : ℝ)⌋₊ ∧
          (r : ℝ) ≤ X ^ (2 / 5 : ℝ) ∧ 8 ≤ Real.log (2 * (r : ℝ) * M) := by
  let C : ℝ := (2 : ℝ) ^ 50
  let U : ℝ := max (Real.exp 8) (2 / c + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁ : 1 ≤ C := by dsimp [C]; norm_num
  have hE₁ : 1 ≤ Real.exp 8 := Real.one_le_exp (by norm_num)
  have hU₁ : 1 ≤ U := hE₁.trans (le_max_left ..)
  have hCU : 1 ≤ C * U := hC₁.trans (le_mul_of_one_le_right hC.le hU₁)
  refine ⟨Real.exp (C * U), ?_, ?_⟩
  · linarith [Real.add_one_le_exp (C * U)]
  intro r X M hx hr hM hMX hF
  have hX₀ : 0 < X := (Real.exp_pos _).trans_le hx
  have hr₀ : 0 < (r : ℝ) := by exact_mod_cast hr
  have hr₁ : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hM₀ : 0 < M := by linarith
  have hXroot := Real.sqrt_pos.mpr hX₀
  have hMroot := Real.sqrt_pos.mpr hM₀
  let L := Real.log X
  let T := Real.log (2 * (r : ℝ) * M)
  let m := M / (r : ℝ)
  have hm : 0 < m := div_pos hM₀ hr₀
  have hroot := Real.sqrt_pos.mpr hm
  have hL : C * U ≤ L := by
    have h := Real.log_le_log (Real.exp_pos _) hx
    simpa only [Real.log_exp] using h
  have hL₀ : 0 ≤ L := by linarith
  have hLdiv : U ≤ L / C := (le_div_iff₀ hC).mpr (by linarith only [hL])
  have hT : 1 / 2 ≤ T := log_two_ge_half.trans
    (Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ 2 * (r : ℝ) * M by
      calc
        (2 : ℝ) = 2 * 1 * 1 := by norm_num
        _ ≤ _ := by gcongr))
  have hLconstant : L / C ≤ (1 / (2 : ℝ) ^ 48) * L * T ^ 2 := by
    calc
      L / C = (1 / (2 : ℝ) ^ 48) * L * (1 / 2 : ℝ) ^ 2 := by dsimp [C]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hT 2)
        (by positivity)
  have hrule : 1 / (2 : ℝ) ^ 48 ≤ totientRatio r ^ 3 * (r : ℝ) := by
    simpa using (totientRate_lower hr (show (3 / 16 : ℝ) ≤ 1 by norm_num))
  have hLnum : L / C ≤ (totientRatio r ^ 3 * (r : ℝ)) * L * T ^ 2 :=
    hLconstant.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrule hL₀) (sq_nonneg T))
  have hLroot : L / C / Real.sqrt m ≤ dominantRowCore r X M := by
    rw [row_eq_lattice hr hM₀]
    exact div_le_div_of_nonneg_right hLnum hroot.le
  have hrootlow : L / C < Real.sqrt m := by
    have hh := (div_lt_iff₀ hroot).mp (hLroot.trans_lt hF)
    simpa only [one_mul] using hh
  have hLdiv₀ : 0 ≤ L / C := div_nonneg hL₀ hC.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsq := (Real.sqrt_lt_sqrt_iff (sq_nonneg (L / C))).mp
      (by simpa only [Real.sqrt_sq hLdiv₀] using hrootlow)
    calc
      Real.log X ^ 2 / (2 : ℝ) ^ 100 = (L / C)^2 := by dsimp [L, C]; ring
      _ < m := hsq
  · have hcut : 2 / c + 1 ≤ U := le_max_right ..
    have hfloor := Nat.lt_floor_add_one (Real.sqrt m)
    have hlt : 2 / c < (⌊Real.sqrt m⌋₊ : ℝ) := by linarith only [hcut, hLdiv, hrootlow, hfloor]
    apply (Nat.le_floor_iff (by positivity : 0 ≤ c * (⌊Real.sqrt m⌋₊ : ℝ))).mpr
    norm_cast
    have hh := (div_lt_iff₀ hc).mp hlt
    linarith
  · by_contra! hbad
    have hlarge := Real.rpow_lt_rpow (Real.rpow_nonneg hX₀.le _) hbad
      (show (0 : ℝ) < 5 / 4 by norm_num)
    rw [← Real.rpow_mul hX₀.le, show (2 / 5 : ℝ) * (5 / 4) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow] at hlarge
    have hmagnitude : Real.sqrt M ≤ (r : ℝ) ^ (5 / 4 : ℝ) :=
      (Real.sqrt_le_sqrt hMX).trans hlarge.le
    have hrate := totientRate_lower hr (show (3 / 16 : ℝ) ≤ 1 / 4 by norm_num)
    have hr32 : (r : ℝ) ^ (3 / 2 : ℝ) =
        (r : ℝ) ^ (1 / 4 : ℝ) * (r : ℝ) ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_add hr₀]
      norm_num
    have hrow : L / C ≤ dominantRowCore r X M := by
      unfold dominantRowCore
      apply (le_div_iff₀ hMroot).mpr
      change (L / C) * Real.sqrt M ≤ totientRatio r ^ 3 * (r : ℝ) ^ (3 / 2 : ℝ) * L * T ^ 2
      rw [hr32]
      calc
        _ ≤ (L / C) * (r : ℝ) ^ (5 / 4 : ℝ) := mul_le_mul_of_nonneg_left hmagnitude hLdiv₀
        _ ≤ (1 / (2 : ℝ) ^ 48) * L * T ^ 2 * (r : ℝ) ^ (5 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hLconstant (by positivity)
        _ ≤ (totientRatio r ^ 3 * (r : ℝ) ^ (1 / 4 : ℝ)) * L * T ^ 2 *
              (r : ℝ) ^ (5 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrate hL₀) (sq_nonneg T))
            (by positivity)
        _ = _ := by ring
    exact (not_le_of_gt hF) (hU₁.trans (hLdiv.trans hrow))
  · have hbign : Real.exp 8 ≤ L / C := (le_max_left ..).trans hLdiv
    have hbigroot : Real.exp 8 < Real.sqrt m := hbign.trans_lt hrootlow
    have hbigm : Real.exp 8 ≤ m := by
      have hsq := (Real.sqrt_lt_sqrt_iff (sq_nonneg (Real.exp 8))).mp
        (by simpa only [Real.sqrt_sq (Real.exp_nonneg _)] using hbigroot)
      exact (le_mul_of_one_le_right (Real.exp_nonneg _) hE₁).trans (by
        simpa only [pow_two] using hsq.le)
    rw [← Real.log_exp (8 : ℝ)]
    apply Real.log_le_log (Real.exp_pos _)
    calc
      Real.exp 8 ≤ m := hbigm
      _ ≤ M := div_le_self hM₀.le hr₁
      _ ≤ 2 * (r : ℝ) * M := le_mul_of_one_le_left hM₀.le (by linarith)

end FareyGoldbach.APAsymmetricGoldbach

/-! ## Prime counts and public statement forms -/

open Filter
open scoped BigOperators Topology

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

def expectedScale (P : ReducedPair) (M : ℝ) : ℝ := scaleCore P.r M

def dominantRow (P : ReducedPair) (X M : ℝ) : ℝ := dominantRowCore P.r X M

def budget (P : ReducedPair) (X M : ℝ) (Q : ℕ) : ℝ :=
  majorRow P.r Q X M + dominantRow P X M + omittedRow P.r Q X

def existenceExceptions (P : ReducedPair) (X M : ℝ) : ℕ := by
  classical
  exact ((targets P X).filter (fun N => sharpCount P M N = 0)).card

/-- The true-prime count is monotone in the real cutoff, for a fixed target. -/
theorem sharpCount_mono (P : ReducedPair) (N : ℕ) : Monotone fun M => sharpCount P M N := by
  classical
  intro M M' hM
  unfold sharpCount
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpI, hpc, hb, hb'⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpI, hpc.trans hM, hb, hb'⟩
  · intro p _ _
    exact mul_nonneg (primeWeight_nonneg p) (primeWeight_nonneg (N - p))

/-- Applying endpoint interpolation to the actual prime count. -/
theorem sharpCount_grid_interpolate (P : ReducedPair) (N : ℕ)
    {M₁ M M₂ τ ε : ℝ} (hM₁ : 0 ≤ M₁) (hlo : M₁ ≤ M) (hhi : M ≤ M₂)
    (hstep : M₂ ≤ (1 + τ) * M₁) (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (hs : 0 ≤ series P.r N)
    (h₁ : |sharpCount P M₁ N - expectedScale P M₁ * series P.r N| ≤
      ε * expectedScale P M₁)
    (h₂ : |sharpCount P M₂ N - expectedScale P M₂ * series P.r N| ≤
      ε * expectedScale P M₂) :
    |sharpCount P M N - expectedScale P M * series P.r N| ≤
      (ε * (1 + τ) + τ * series P.r N) * expectedScale P M := by
  simp only [expectedScale, scaleCore, mul_div_assoc] at h₁ h₂ ⊢
  exact geometricGrid_interpolate hM₁ hlo hhi hstep hτ hε hs (by positivity)
    (sharpCount_mono P N hlo) (sharpCount_mono P N hhi) h₁ h₂

/-- Count bad targets controlled by two squared errors. Applied to a completed
positive bump, the first error is the coefficient residual and the second is the
absolute singular-series tail. -/
theorem existenceExceptions_le_of_twoSquares (P : ReducedPair) (X M : ℝ)
    {err tail : ℕ → ℝ} {a b U V : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hpos : ∀ N ∈ targets P X, |err N| ≤ a → |tail N| ≤ b →
      0 < sharpCount P M N)
    (hU : (∑ N ∈ targets P X, (err N) ^ 2) ≤ U)
    (hV : (∑ N ∈ targets P X, (tail N) ^ 2) ≤ V) :
    (existenceExceptions P X M : ℝ) ≤ U / a ^ 2 + V / b ^ 2 := by
  classical
  let T := targets P X
  let S := T.filter fun N => sharpCount P M N = 0
  let A := T.filter fun N => a < |err N|
  let B := T.filter fun N => b < |tail N|
  have hsub : S ⊆ A ∪ B := by
    intro N hN
    obtain ⟨hnt, hnzero⟩ := Finset.mem_filter.mp hN
    by_contra hbad
    have ha' : |err N| ≤ a := by
      apply le_of_not_gt
      intro h
      exact hbad (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnt, h⟩))
    have hb' : |tail N| ≤ b := by
      apply le_of_not_gt
      intro h
      exact hbad (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnt, h⟩))
    exact (ne_of_gt (hpos N hnt ha' hb')) hnzero
  have haCount : (A.card : ℝ) ≤ U / a ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos ha)).2
    have hA (N : ℕ) (hN : N ∈ A) : a ≤ ‖(err N : ℂ)‖ := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using (Finset.mem_filter.mp hN).2.le
    have hat := card_mul_sq_le_sum (Finset.filter_subset _ T) (fun N => (err N : ℂ)) ha.le hA
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hat
    exact hat.trans hU
  have hbCount : (B.card : ℝ) ≤ V / b ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hb)).2
    have hB (N : ℕ) (hN : N ∈ B) : b ≤ ‖(tail N : ℂ)‖ := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using (Finset.mem_filter.mp hN).2.le
    have hbt := card_mul_sq_le_sum (Finset.filter_subset _ T) (fun N => (tail N : ℂ)) hb.le hB
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hbt
    exact hbt.trans hV
  have hcount : S.card ≤ A.card + B.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  change (S.card : ℝ) ≤ _
  exact (by exact_mod_cast hcount : (S.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ)).trans
    (add_le_add haCount hbCount)

/-- Count exceptions from a completed positive bump. The shape already includes
the two progression density factors. This isolates the positivity step before
the analytic and tail energies are inserted. -/
theorem existenceExceptions_le_of_bumpExpansion (P : ReducedPair) (X M : ℝ) (Q : ℕ)
    (hX : 2 ≤ X) {lower : ℝ} (hlower : 0 < lower)
    {weighted shape err : ℕ → ℝ}
    (hweight : ∀ N ∈ targets P X, weighted N ≤ sharpCount P M N)
    (hshape : ∀ N ∈ targets P X, lower ≤ shape N)
    (hcomplete : ∀ N ∈ targets P X,
      |weighted N - shape N * (singularTrunc P.r N Q).re - err N| ≤ lower / 16) :
    (existenceExceptions P X M : ℝ) ≤
      (∑ N ∈ targets P X, (err N)^2) / (lower / 16)^2 +
        (∑ N ∈ targets P X, absTail P.r N Q ^ 2) / (1 / 4 : ℝ)^2 := by
  apply existenceExceptions_le_of_twoSquares P X M (a := lower / 16) (b := 1 / 4)
    (err := err) (tail := fun N => absTail P.r N Q) (by positivity) (by positivity) _ le_rfl le_rfl
  intro N hN he ht
  have hmem := (mem_targets (by linarith : 0 ≤ X)).mp hN
  have hN₀ : 0 < N := by
    have : (0 : ℝ) < N := by linarith [hmem.1]
    exact_mod_cast this
  have hseries := (series_even_lower P.r N hN₀ hmem.2.2.1).1
  have htail := (series_sub_trunc_le_absTail P.r N Q hN₀).trans
    ((le_abs_self _).trans ht)
  have htrunc : (1 / 4 : ℝ) ≤ (singularTrunc P.r N Q).re := by
    linarith [(abs_le.mp htail).2]
  have hml : lower / 4 ≤ shape N * (singularTrunc P.r N Q).re := by
    have := mul_le_mul (hshape N hN) htrunc (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (hlower.le.trans (hshape N hN))
    linarith
  have hc := (abs_le.mp (hcomplete N hN)).1
  have he' := (abs_le.mp he).1
  have hpos : 0 < weighted N := by linarith
  exact hpos.trans_le (hweight N hN)

/-- Paper 8, (3a), as a proposition with its fixed absolute Farey ratio. -/
def FixedExistenceThreeRowsStatement : Prop :=
  FareyGoldbach.DirichletGRH →
  ∃ C Xstar c₀ : ℝ, 0 < C ∧ 2 ≤ Xstar ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧
    ∀ (P : ReducedPair) (X M : ℝ) (K Q : ℕ),
      Xstar ≤ X → 1 ≤ M → M ≤ X → (P.r : ℝ) ≤ X ^ (2 / 5 : ℝ) →
      K = ⌊Real.sqrt (M / P.r)⌋₊ → Q = ⌊c₀ * K⌋₊ → 2 ≤ Q →
      (existenceExceptions P X M : ℝ) ≤ C * (X / P.r) *
        (budget P X M Q + 1 / (Q : ℝ) + (P.r : ℝ) * (Real.log X) ^ 2 / X)

/-- Paper 8, (3b), in the public quantifier order of Appendix A.4. -/
def FixedExistenceStatement : Prop :=
  FareyGoldbach.DirichletGRH →
  ∃ C Xstar : ℝ, 0 < C ∧ 2 ≤ Xstar ∧
    ∀ (P : ReducedPair) (X M : ℝ),
      Xstar ≤ X → 1 ≤ M → M ≤ X → (P.r : ℝ) ≤ X →
      (existenceExceptions P X M : ℝ) ≤
        C * (X / (P.r : ℝ)) * min 1 (dominantRow P X M)

private theorem mixedRow_eq_dominantRow (P : ReducedPair) (X M : ℝ) :
    mixedRow P.r X M = dominantRow P X M := by
  have hr : (0 : ℝ) < P.r := by exact_mod_cast P.hr
  have hpow : (P.r : ℝ) ^ (3 / 2 : ℝ) = (P.r : ℝ) * Real.sqrt P.r := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hr, Real.rpow_one]
  unfold mixedRow dominantRow dominantRowCore totientRatio
  rw [hpow]

private theorem existenceExceptions_le_targets (P : ReducedPair) {X : ℝ}
    (hX : 2 ≤ X) (hrX : (P.r : ℝ) ≤ X) (M : ℝ) :
    (existenceExceptions P X M : ℝ) ≤ 3 * (X / (P.r : ℝ)) := by
  classical
  obtain ⟨_, _, hcard⟩ := targets_card P hX
  have hle : (existenceExceptions P X M : ℝ) ≤ ((targets P X).card : ℝ) := by
    unfold existenceExceptions
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ (targets P X))
  have hr : (0 : ℝ) < P.r := by exact_mod_cast P.hr
  have hX₀ : 0 ≤ X := by linarith
  have hlcm : (P.r : ℝ) ≤ (Nat.lcm 2 P.r : ℝ) := by
    have hnat : 0 < Nat.lcm 2 P.r := Nat.lcm_pos (by decide) P.hr
    exact_mod_cast Nat.le_of_dvd hnat (Nat.dvd_lcm_right 2 P.r)
  have hh : X / (Nat.lcm 2 P.r : ℝ) ≤ X / (P.r : ℝ) :=
    div_le_div_of_nonneg_left hX₀ hr hlcm
  have hh' : 1 ≤ X / (P.r : ℝ) := (one_le_div hr).2 hrX
  have hcount' := (abs_le.mp hcard).2
  linarith

private theorem log_div_sqrt_le_two {X : ℝ} (hX : 0 < X) :
    Real.log X / Real.sqrt X ≤ 2 := by
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.2 hX
  have hlog : Real.log X = 2 * Real.log (Real.sqrt X) := by
    rw [← Real.sq_sqrt hX.le, Real.log_pow]
    norm_num
  apply (div_le_iff₀ hs).2
  linarith [Real.log_le_sub_one_of_pos hs]

set_option maxHeartbeats 800000 in
/-- The reduction of the uniform fixed-cutoff estimate (3b) to (3a).
The small-dominant-row branch derives all Farey guards before using (3a). -/
theorem fixedExistence_of_threeRows (hThreeRows : FixedExistenceThreeRowsStatement) :
    FixedExistenceStatement := by
  intro hGRH
  obtain ⟨C, Xstar, c, hC, hXstar, hc, hc₁, hRun⟩ := hThreeRows hGRH
  obtain ⟨X₁, _, hGuard⟩ := dominantRowCore_small_guards c hc
  let D := budgetTotientConstant
  let rows := D^4 + 1 + 64 * D^5 / c^2 + 4 * D^3 / c + 2 * D^3
  let C' := max 3 (C * rows)
  let X' := max Xstar (max X₁ (Real.exp 1))
  have hC₃ : (3 : ℝ) ≤ C' := le_max_left _ _
  have hC' : 0 < C' := by linarith
  have hXX' : Xstar ≤ X' := le_max_left _ _
  have hX₁' : X₁ ≤ X' := (le_max_left _ _).trans (le_max_right _ _)
  have hExp' : Real.exp 1 ≤ X' := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C', X', hC', hXstar.trans hXX', ?_⟩
  intro P X M hX hM hMX hrX
  have hXbase : 2 ≤ X := hXstar.trans (hXX'.trans hX)
  have hX₀ : 0 < X := by linarith
  have hn : 0 ≤ X / (P.r : ℝ) := by positivity
  by_cases hF : dominantRow P X M < 1
  · let K := ⌊Real.sqrt (M / (P.r : ℝ))⌋₊
    let Q := ⌊c * (K : ℝ)⌋₊
    let f := dominantRow P X M
    obtain ⟨_, hQ, hR, hT⟩ := hGuard (hX₁'.trans hX) P.hr hM hMX hF
    have h0 := hRun P X M K Q (hXX'.trans hX) hM hMX hR rfl rfl hQ
    have hT₁ : 1 ≤ Real.log (2 * (P.r : ℝ) * M) := by linarith
    obtain ⟨hmajor, homit, hQinv, hend⟩ := budget_comparison_dominantRow P.hr hM hMX
      (hExp'.trans hX) hT₁ hc hc₁ (show K = _ from rfl) (show Q = _ from rfl) hQ
    rw [mixedRow_eq_dominantRow P X M] at hmajor homit hQinv hend
    have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hf₀ : 0 ≤ f := by
      unfold f dominantRow dominantRowCore totientRatio
      positivity
    have hfs : f ^ 2 ≤ f := by
      nlinarith [mul_nonneg hf₀ (sub_nonneg.mpr hF.le)]
    have hD : 0 ≤ D := by norm_num [D, budgetTotientConstant]
    have hD₄ : 0 ≤ D ^ 4 := by positivity
    have hD₅ : 0 ≤ 64 * D ^ 5 / c ^ 2 := by positivity
    have h₁ := hmajor.trans (mul_le_mul_of_nonneg_left hfs hD₄)
    have h₂ := homit.trans (mul_le_mul_of_nonneg_left hfs hD₅)
    have h₃ := hend.trans (mul_le_mul_of_nonneg_left (log_div_sqrt_le_two hX₀)
      (show 0 ≤ D ^ 3 * f by positivity))
    have htotal : budget P X M Q + 1 / (Q : ℝ) + (P.r : ℝ) * (Real.log X)^2 / X
        ≤ rows * f := by
      unfold budget
      have hLe := add_le_add (add_le_add (add_le_add (add_le_add h₁ (le_refl f)) h₂) hQinv) h₃
      refine hLe.trans_eq ?_
      change D^4 * f + f + (64 * D^5 / c^2) * f +
        (4 * D^3 / c) * f + (D^3 * f) * 2 = rows * f
      unfold rows
      ring
    rw [min_eq_right hF.le]
    calc
      _ ≤ C * (X / (P.r : ℝ)) * (rows * f) :=
        h0.trans (mul_le_mul_of_nonneg_left htotal (mul_nonneg hC.le hn))
      _ = (C * rows) * (X / (P.r : ℝ)) * f := by ring
      _ ≤ C' * (X / (P.r : ℝ)) * f :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hn) hf₀
  · rw [min_eq_left (le_of_not_gt hF)]
    calc
      _ ≤ 3 * (X / (P.r : ℝ)) := existenceExceptions_le_targets P hXbase hrX M
      _ ≤ C' * (X / (P.r : ℝ)) * 1 := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right hC₃ hn

/-- The simultaneous sharp-cutoff conclusion with the exceptional sets explicit. -/
def SimultaneousSharpConclusion (X M₀ : ℕ → ℝ) (P : ℕ → ReducedPair) : Prop :=
  ∃ (E : ℕ → Finset ℕ) (ε : ℕ → ℝ),
    (∀ j, E j ⊆ targets (P j) (X j)) ∧
    Tendsto (fun j => ((E j).card : ℝ) / (X j / ((P j).r : ℝ))) atTop (𝓝 0) ∧
    Tendsto ε atTop (𝓝 0) ∧
    (∀ᶠ j in atTop, 0 ≤ ε j ∧
      ∀ (N : ℕ), N ∈ targets (P j) (X j) → N ∉ E j →
        ∀ (M : ℝ), M₀ j ≤ M → M ≤ X j →
          |sharpCount (P j) M N - expectedScale (P j) M * series (P j).r N| ≤
            ε j * expectedScale (P j) M)

/-- Paper 8, (2), with one exceptional set chosen before the real cutoff. -/
def SimultaneousSharpStatement : Prop :=
  FareyGoldbach.DirichletGRH →
  ∀ (X M₀ : ℕ → ℝ) (P : ℕ → ReducedPair),
    Tendsto X atTop atTop →
    (∀ᶠ j in atTop, 1 ≤ M₀ j ∧ M₀ j ≤ X j) →
    Tendsto (fun j => dominantRow (P j) (X j) (M₀ j)) atTop (𝓝 0) →
    SimultaneousSharpConclusion X M₀ P

/-- Specialize the common-target statement to a polylogarithmic modulus. -/
theorem simultaneousSharp_of_polylog_margin (h : SimultaneousSharpStatement)
    (hGRH : DirichletGRH) {X M₀ : ℕ → ℝ} {P : ℕ → ReducedPair} {B : ℝ}
    (hX : Tendsto X atTop atTop) (hB : 0 < B)
    (hrsize : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ᶠ j in atTop, a * (Real.log (X j)) ^ B ≤ ((P j).r : ℝ) ∧
        ((P j).r : ℝ) ≤ b * (Real.log (X j)) ^ B)
    (hM : ∀ᶠ j in atTop, 1 ≤ M₀ j ∧ M₀ j ≤ X j)
    (hMargin : Tendsto (fun j => ((P j).r : ℝ) ^ 3 * Real.log (X j) ^ 2 *
      Real.log (Real.log (X j)) ^ 4 / M₀ j) atTop (𝓝 0)) :
    SimultaneousSharpConclusion X M₀ P :=
  h hGRH X M₀ P hX hM (polylog_margin_tendsto_zero hX hB hrsize
    (Eventually.of_forall fun j => (P j).hr) hM hMargin)

/-- Specialize the common-target statement to a power-sized modulus. -/
theorem simultaneousSharp_of_power_margin (h : SimultaneousSharpStatement)
    (hGRH : DirichletGRH) {X M₀ : ℕ → ℝ} {P : ℕ → ReducedPair} {θ : ℝ}
    (hX : Tendsto X atTop atTop) (hθ : 0 < θ ∧ θ < 1 / 3)
    (hrsize : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ᶠ j in atTop, a * X j ^ θ ≤ ((P j).r : ℝ) ∧ ((P j).r : ℝ) ≤ b * X j ^ θ)
    (hM : ∀ᶠ j in atTop, 1 ≤ M₀ j ∧ M₀ j ≤ X j)
    (hMargin : Tendsto (fun j => ((P j).r : ℝ) ^ 3 * Real.log (X j) ^ 6 / M₀ j)
      atTop (𝓝 0)) : SimultaneousSharpConclusion X M₀ P :=
  h hGRH X M₀ P hX hM (power_margin_tendsto_zero hX hθ hrsize
    (Eventually.of_forall fun j => (P j).hr) hM hMargin)

/-- Specialize the common-target statement to a cutoff comparable to the full scale. -/
theorem simultaneousSharp_of_full_margin (h : SimultaneousSharpStatement)
    (hGRH : DirichletGRH) {X M₀ : ℕ → ℝ} {P : ℕ → ReducedPair}
    (hX : Tendsto X atTop atTop)
    (hr : ∀ᶠ j in atTop, ((P j).r : ℝ) ≤ X j)
    (hM : ∃ a : ℝ, 0 < a ∧ ∀ᶠ j in atTop, a * X j ≤ M₀ j ∧ M₀ j ≤ X j)
    (hMargin : Tendsto (fun j => fullMargin (P j).r (X j)) atTop (𝓝 0)) :
    SimultaneousSharpConclusion X M₀ P := by
  obtain ⟨a, ha, hMa⟩ := hM
  have ht : ∀ᶠ j in atTop, 1 ≤ M₀ j ∧ M₀ j ≤ X j := by
    filter_upwards [hMa, hX.eventually_ge_atTop (1 / a)] with j hj hXj
    refine ⟨?_, hj.2⟩
    exact ((div_le_iff₀ ha).mp hXj).trans_eq (mul_comm _ _) |>.trans hj.1
  apply h hGRH X M₀ P hX ht
  apply (full_margin_tendsto_zero hX (hr.mono fun j hj => ⟨(P j).hr, hj⟩)
    ⟨a, ha, hMa⟩).mp hMargin

end

end FareyGoldbach.APAsymmetricGoldbach

/-! ## Common target sets from grid estimates -/

open Filter
open scoped BigOperators Topology

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

private def sharpenedGridError (P : ReducedPair) (M : ℝ) (N : ℕ) : ℝ :=
  (sharpCount P M N - expectedScale P M * series P.r N) / expectedScale P M

private theorem grid_markov_square (S : Finset ℕ) (f : ℕ → ℝ) {a : ℝ}
    (ha : 0 < a) :
    (((S.filter fun N => a < |f N|).card : ℕ) : ℝ) ≤
      (∑ N ∈ S, (f N) ^ 2) / a ^ 2 := by
  classical
  apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
  have hA (N : ℕ) (hN : N ∈ S.filter fun N => a < |f N|) : a ≤ ‖(f N : ℂ)‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using (Finset.mem_filter.mp hN).2.le
  have h := card_mul_sq_le_sum (Finset.filter_subset _ S) (fun N => (f N : ℂ)) ha.le hA
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

/-- Separate the two signed errors from the common absolute series tail when
passing from the completed smooth brackets to the sharp coefficient. -/
theorem sharpBracket_error_of_expansion
    {A S trunc tail δ c R low high shapeLow shapeHigh errLow errHigh : ℝ}
    (hS : 0 ≤ S)
    (htr : |trunc - S| ≤ tail)
    (hlow : low ≤ R) (hhigh : R ≤ high)
    (hshapeLow : 0 ≤ shapeLow) (hshapeHigh : 0 ≤ shapeHigh)
    (hclipLow : |shapeLow - A| ≤ δ * A)
    (hclipHigh : |shapeHigh - A| ≤ δ * A)
    (hcompleteLow : |low - shapeLow * trunc - errLow| ≤ c * A)
    (hcompleteHigh : |high - shapeHigh * trunc - errHigh| ≤ c * A) :
    |R - A * S| ≤
      A * (δ * S + (1 + δ) * tail + c) + max |errLow| |errHigh| := by
  have hlocal (shape count err : ℝ) (hshape : 0 ≤ shape)
      (hclip : |shape - A| ≤ δ * A) (hcomp : |count - shape * trunc - err| ≤ c * A) :
      |count - A * S| ≤ A * (δ * S + (1 + δ) * tail + c) + |err| := by
    have hshapeHi : shape ≤ (1 + δ) * A := by
      nlinarith only [(abs_le.mp hclip).2]
    have hprod₁ : |shape * (trunc - S)| ≤ (1 + δ) * A * tail := by
      rw [abs_mul, abs_of_nonneg hshape]
      exact mul_le_mul hshapeHi htr (abs_nonneg _) (hshape.trans hshapeHi)
    have hprod₂ : |(shape - A) * S| ≤ δ * A * S := by
      rw [abs_mul, abs_of_nonneg hS]
      exact mul_le_mul_of_nonneg_right hclip hS
    have hprod : |shape * trunc - A * S| ≤ (1 + δ) * A * tail + δ * A * S := by
      rw [show shape * trunc - A * S = shape * (trunc - S) + (shape - A) * S by ring]
      exact (abs_add_le _ _).trans (add_le_add hprod₁ hprod₂)
    have hsum : |count - shape * trunc| ≤ c * A + |err| := by
      rw [show count - shape * trunc = (count - shape * trunc - err) + err by ring]
      exact (abs_add_le _ _).trans (add_le_add hcomp le_rfl)
    rw [show count - A * S = (count - shape * trunc) + (shape * trunc - A * S) by ring]
    refine (abs_add_le _ _).trans ((add_le_add hsum hprod).trans_eq ?_)
    ring
  have hl := hlocal shapeLow low errLow hshapeLow hclipLow hcompleteLow
  have hu := hlocal shapeHigh high errHigh hshapeHigh hclipHigh hcompleteHigh
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp hl).1, hlow, le_max_left |errLow| |errHigh|]
  · linarith only [(abs_le.mp hu).2, hhigh, le_max_right |errLow| |errHigh|]

/-- The union of the squared-error exceptions on a finite grid, together with one
series-cap exception set, suffices for every cutoff between adjacent grid points. -/
theorem sharpCount_simultaneous_from_grid (P : ReducedPair) {X M₀ η H τ U V : ℝ}
    (G : Finset ℝ) (hX : 2 ≤ X) (hM₀ : 1 ≤ M₀)
    (hη : 0 < η) (hH : 0 < H) (hτ : 0 ≤ τ)
    (hG : ∀ m ∈ G, M₀ ≤ m)
    (hcover : ∀ M : ℝ, M₀ ≤ M → M ≤ X →
      ∃ a ∈ G, ∃ b ∈ G, a ≤ M ∧ M ≤ b ∧ b ≤ (1 + τ) * a)
    (herrors : (∑ m ∈ G, ∑ N ∈ targets P X,
      ((sharpCount P m N - expectedScale P m * series P.r N) /
        expectedScale P m) ^ 2) ≤ U)
    (hseries : (∑ N ∈ targets P X, series P.r N ^ 2) ≤ V) :
    ∃ E : Finset ℕ, E ⊆ targets P X ∧
      (E.card : ℝ) ≤ U / η ^ 2 + V / H ^ 2 ∧
      ∀ N ∈ targets P X, N ∉ E → ∀ M : ℝ, M₀ ≤ M → M ≤ X →
        |sharpCount P M N - expectedScale P M * series P.r N| ≤
          (η * (1 + τ) + τ * H) * expectedScale P M := by
  classical
  let T := targets P X
  let Bad : ℝ → Finset ℕ := fun m => T.filter fun N => η < |sharpenedGridError P m N|
  let CapBad := T.filter fun N => H < |series P.r N|
  let E := G.biUnion Bad ∪ CapBad
  have hScale (m : ℝ) (hm : M₀ ≤ m) : 0 < expectedScale P m := by
    have hm₀ : 0 < m := by linarith
    have hr : (0 : ℝ) < P.r := by exact_mod_cast P.hr
    have htot : (0 : ℝ) < P.r.totient := by exact_mod_cast Nat.totient_pos.mpr P.hr
    simp only [expectedScale, scaleCore]
    positivity
  have hbsub (m : ℝ) : Bad m ⊆ T := Finset.filter_subset _ T
  refine ⟨E, ?_, ?_, ?_⟩
  · intro N hN
    rcases Finset.mem_union.mp hN with hGbad | hcap
    · obtain ⟨m, _, hn⟩ := Finset.mem_biUnion.mp hGbad
      exact hbsub m hn
    · exact (Finset.mem_filter.mp hcap).1
  · have heSum :
        (∑ m ∈ G, ∑ N ∈ T, sharpenedGridError P m N ^ 2) ≤ U := herrors
    have hGrid : ((G.biUnion Bad).card : ℝ) ≤ U / η ^ 2 := by
      have hcu : ((G.biUnion Bad).card : ℝ) ≤ ∑ m ∈ G, ((Bad m).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := G) (t := Bad))
      calc
        _ ≤ ∑ m ∈ G, ((Bad m).card : ℝ) := hcu
        _ ≤ ∑ m ∈ G, (∑ N ∈ T, sharpenedGridError P m N ^ 2) / η ^ 2 :=
          Finset.sum_le_sum fun m _ => grid_markov_square T (sharpenedGridError P m) hη
        _ ≤ U / η ^ 2 := by
          rw [← Finset.sum_div]
          exact div_le_div_of_nonneg_right heSum (sq_nonneg _)
    have hCap : (CapBad.card : ℝ) ≤ V / H ^ 2 :=
      (grid_markov_square T (series P.r) hH).trans
        (div_le_div_of_nonneg_right hseries (sq_nonneg _))
    have hc : (E.card : ℝ) ≤ ((G.biUnion Bad).card : ℝ) + (CapBad.card : ℝ) := by
      exact_mod_cast (Finset.card_union_le (G.biUnion Bad) CapBad)
    exact hc.trans (add_le_add hGrid hCap)
  · intro N hN hNE M hlo hhi
    have hmem := (mem_targets (by linarith : 0 ≤ X)).mp hN
    have hNpos : 0 < N := by
      have h : (0 : ℝ) < N := by linarith [hmem.1]
      exact_mod_cast h
    have hseries0 : 0 ≤ series P.r N :=
      (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (series_even_lower P.r N hNpos hmem.2.2.1).1
    have hseriesCap : series P.r N ≤ H := by
      by_contra h
      exact hNE (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hN, (lt_of_not_ge h).trans_le (le_abs_self _)⟩))
    have hgrid (m : ℝ) (hm : m ∈ G) :
        |sharpCount P m N - expectedScale P m * series P.r N| ≤
          η * expectedScale P m := by
      have he : |sharpenedGridError P m N| ≤ η := by
        by_contra h
        have hbad : N ∈ Bad m := Finset.mem_filter.mpr ⟨hN, lt_of_not_ge h⟩
        exact hNE (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨m, hm, hbad⟩))
      rw [sharpenedGridError, abs_div, abs_of_pos (hScale m (hG m hm))] at he
      exact (div_le_iff₀ (hScale m (hG m hm))).mp he
    obtain ⟨a, ha, b, hb, hal, hbh, hstep⟩ := hcover M hlo hhi
    have hp := sharpCount_grid_interpolate P N
      (show 0 ≤ a by linarith [hG a ha]) hal hbh hstep hτ hη.le hseries0
      (hgrid a ha) (hgrid b hb)
    exact hp.trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hseriesCap hτ) _)
      (hScale M hlo).le)

/-- Passing from squared-error bounds on geometric grids to one sequence of
exceptional sets. The two limiting hypotheses are exclusively scalar budgets;
the cutoff is quantified after the exception set has been selected. -/
theorem sharpCount_uniform_of_grid_budgets
    (P : ℕ → ReducedPair) (X M₀ η H τ U V : ℕ → ℝ) (G : ℕ → Finset ℝ)
    (hscale : ∀ᶠ j in atTop, 2 ≤ X j ∧ 1 ≤ M₀ j ∧
      0 < η j ∧ 0 < H j ∧ 0 ≤ τ j)
    (hgrid : ∀ᶠ j in atTop,
      (∀ m ∈ G j, M₀ j ≤ m) ∧
      (∀ M : ℝ, M₀ j ≤ M → M ≤ X j →
        ∃ a ∈ G j, ∃ b ∈ G j, a ≤ M ∧ M ≤ b ∧ b ≤ (1 + τ j) * a))
    (herrors : ∀ᶠ j in atTop,
      (∑ m ∈ G j, ∑ N ∈ targets (P j) (X j),
        ((sharpCount (P j) m N - expectedScale (P j) m * series (P j).r N) /
          expectedScale (P j) m) ^ 2) ≤ U j)
    (hseries : ∀ᶠ j in atTop,
      (∑ N ∈ targets (P j) (X j), series (P j).r N ^ 2) ≤ V j)
    (hcardLimit : Tendsto (fun j =>
      (U j / (η j) ^ 2 + V j / (H j) ^ 2) / (X j / ((P j).r : ℝ))) atTop (𝓝 0))
    (herrLimit : Tendsto (fun j => η j * (1 + τ j) + τ j * H j) atTop (𝓝 0)) :
    ∃ (E : ℕ → Finset ℕ) (ε : ℕ → ℝ),
      (∀ j, E j ⊆ targets (P j) (X j)) ∧
      Tendsto (fun j => ((E j).card : ℝ) / (X j / ((P j).r : ℝ))) atTop (𝓝 0) ∧
      Tendsto ε atTop (𝓝 0) ∧
      (∀ᶠ j in atTop, 0 ≤ ε j ∧
        ∀ (N : ℕ), N ∈ targets (P j) (X j) → N ∉ E j →
          ∀ (M : ℝ), M₀ j ≤ M → M ≤ X j →
            |sharpCount (P j) M N -
              expectedScale (P j) M * series (P j).r N| ≤
                ε j * expectedScale (P j) M) := by
  classical
  let ε : ℕ → ℝ := fun j => η j * (1 + τ j) + τ j * H j
  let Good : ℕ → Finset ℕ → Prop := fun j E =>
    E ⊆ targets (P j) (X j) ∧
    (E.card : ℝ) ≤ U j / (η j) ^ 2 + V j / (H j) ^ 2 ∧
      ∀ N ∈ targets (P j) (X j), N ∉ E → ∀ M : ℝ, M₀ j ≤ M → M ≤ X j →
        |sharpCount (P j) M N - expectedScale (P j) M * series (P j).r N| ≤
          ε j * expectedScale (P j) M
  have hGood : ∀ᶠ j in atTop, ∃ E, Good j E := by
    filter_upwards [hscale, hgrid, herrors, hseries] with j hj hg he hs
    obtain ⟨hX, hM, heta, hH, hτ⟩ := hj
    exact sharpCount_simultaneous_from_grid (P j) (G j) hX hM heta hH hτ hg.1 hg.2 he hs
  let E : ℕ → Finset ℕ := fun j => if h : ∃ Z, Good j Z then h.choose else ∅
  have hE : ∀ᶠ j in atTop, Good j (E j) := by
    filter_upwards [hGood] with j h
    dsimp only [E]
    rw [dite_eq_left h]
    exact h.choose_spec
  have hsub (j : ℕ) : E j ⊆ targets (P j) (X j) := by
    dsimp only [E]
    by_cases hj : ∃ Z, Good j Z
    · rw [dite_eq_left hj]
      exact hj.choose_spec.1
    · rw [dite_eq_right hj]
      exact Finset.empty_subset _
  refine ⟨E, ε, hsub, ?_, herrLimit, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcardLimit
    · filter_upwards [hscale] with j hj
      have hX : 0 ≤ X j := by linarith [hj.1]
      exact div_nonneg (Nat.cast_nonneg _) (div_nonneg hX (Nat.cast_nonneg _))
    · filter_upwards [hscale, hE] with j hj he
      have hX : 0 ≤ X j := by linarith [hj.1]
      exact div_le_div_of_nonneg_right he.2.1 (div_nonneg hX (Nat.cast_nonneg _))
  · filter_upwards [hscale, hE] with j hj he
    obtain ⟨_, _, hη, hH, hτ⟩ := hj
    exact ⟨add_nonneg (mul_nonneg hη.le (by linarith)) (mul_nonneg hτ hH.le), he.2.2⟩

end

end FareyGoldbach.APAsymmetricGoldbach

open MeasureTheory Filter Set
open scoped Topology BigOperators Interval

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

private lemma latticeNorm_sub_le_integral {f f' : ℝ → ℂ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') {a x c : ℝ}
    (hax : a ≤ x) (hxc : x ≤ c) : ‖f x - f a‖ ≤ ∫ t in a..c, ‖f' t‖ := by
  calc
    ‖f x - f a‖ = ‖∫ t in a..x, f' t‖ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (hc.intervalIntegrable ..)]
    _ ≤ ∫ t in a..x, ‖f' t‖ := intervalIntegral.norm_integral_le_integral_norm hax
    _ ≤ ∫ t in a..c, ‖f' t‖ := intervalIntegral.integral_mono_interval le_rfl hax hxc
      (ae_of_all _ (fun t => norm_nonneg (f' t))) (hc.norm.intervalIntegrable ..)

private lemma lattice_sum_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E} (hF : Continuous F) (z : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (∫ x in z k..z (k+1), F x) = ∫ x in z 0..z n, F x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    exact intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable ..)
      (hF.intervalIntegrable ..)

private lemma lattice_local_integral_le {F : ℝ → ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hF : IntegrableOn F (Ioi 0)) :
    (∫ x in a..b, ‖F x‖) ≤ ∫ x in Ioi 0, ‖F x‖ := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_mono_set hF.norm (ae_of_all _ fun _ => norm_nonneg _)
    (show Ioc a b ⊆ Ioi 0 from fun _ hx => ha.trans_lt hx.1).eventuallySubset

private lemma latticeKernel_finite_norm_le {f f' : ℝ → ℂ} {b r : ℝ}
    (hr : 0 < r) (hb : 0 ≤ b)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    (hfi : IntegrableOn f (Ioi 0)) (hvi : IntegrableOn f' (Ioi 0)) (n : ℕ) :
    (∑ k ∈ Finset.range n, ‖f (b+r*(k:ℝ))‖) ≤
      (∫ x in Ioi 0, ‖f x‖) / r + (∫ x in Ioi 0, ‖f' x‖) := by
  let z (k : ℕ) : ℝ := b + r * (k : ℝ)
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hz (k : ℕ) : z k ≤ z (k+1) := by dsimp [z]; push_cast; linarith
  have hl (k : ℕ) : r * ‖f (z k)‖ ≤
      (∫ x in z k..z (k+1), ‖f x‖) + r * (∫ x in z k..z (k+1), ‖f' x‖) := by
    have H (x : ℝ) (hx : x ∈ Icc (z k) (z (k+1))) :
        ‖f (z k)‖ ≤ ‖f x‖ + (∫ t in z k..z (k+1), ‖f' t‖) := by
      calc
        ‖f (z k)‖ = ‖f x + (f (z k) - f x)‖ := by ring_nf
        _ ≤ ‖f x‖ + ‖f (z k) - f x‖ := norm_add_le ..
        _ ≤ _ := add_le_add le_rfl
          (by rw [norm_sub_rev]; exact latticeNorm_sub_le_integral hd hc hx.1 hx.2)
    have hi := intervalIntegral.integral_mono_on (hz k)
      (intervalIntegrable_const (μ := volume) (c := ‖f (z k)‖))
      ((hfc.norm.intervalIntegrable (μ := volume) ..).add intervalIntegrable_const) H
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add
      (hfc.norm.intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at hi
    have hdz : z (k+1) - z k = r := by dsimp [z]; push_cast; ring
    rwa [hdz] at hi
  change (∑ k ∈ Finset.range n, ‖f (z k)‖) ≤ _
  have hfin := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range n) => hl k)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    lattice_sum_integral hfc.norm, lattice_sum_integral hc.norm] at hfin
  have hz₀ : 0 ≤ z 0 := by simpa [z]
  have hzn : z 0 ≤ z n := by dsimp [z]; simp; positivity
  have h₁ := lattice_local_integral_le hz₀ hzn hfi
  have h₂ := lattice_local_integral_le hz₀ hzn hvi
  have hmul := mul_le_mul_of_nonneg_left h₂ hr.le
  have hh : ((∫ x in Ioi 0, ‖f x‖) / r + (∫ x in Ioi 0, ‖f' x‖)) * r =
      (∫ x in Ioi 0, ‖f x‖) + r * (∫ x in Ioi 0, ‖f' x‖) := by
    rw [add_mul, div_mul_cancel₀ _ hr.ne', mul_comm r]
  apply le_of_mul_le_mul_right _ hr
  rw [hh]
  linarith

/-- Absolute convergence of the damped samples from the integrability of the
weight and its continuous derivative. -/
theorem latticeKernel_summable_norm {f f' : ℝ → ℂ} {b r : ℝ}
    (hr : 0 < r) (hb : 0 ≤ b)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    (hfi : IntegrableOn f (Ioi 0)) (hvi : IntegrableOn f' (Ioi 0)) :
    Summable (fun k : ℕ => ‖f (b + r * (k : ℝ))‖) :=
  summable_of_sum_range_le (fun _ => norm_nonneg _) (latticeKernel_finite_norm_le hr hb hd hc hfi hvi)

/-- The pole kernel obtained by omitting arithmetic weights on a progression
with first positive representative `b` and spacing `r`. -/
def latticeKernel (f : ℝ → ℂ) (b r β : ℝ) : ℂ :=
  ∑' k : ℕ, f (b + r*(k:ℝ)) * e ((k:ℝ)*β)

private lemma latticeKernel_summable {f f' : ℝ → ℂ} {b r β : ℝ}
    (hr : 0 < r) (hb : 0 ≤ b) (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    (hfi : IntegrableOn f (Ioi 0)) (hvi : IntegrableOn f' (Ioi 0)) :
    Summable (fun k : ℕ => f (b + r*(k:ℝ)) * e ((k:ℝ)*β)) := by
  apply Summable.of_norm
  simp_rw [norm_mul, norm_e, mul_one]
  exact latticeKernel_summable_norm hr hb hd hc hfi hvi

private lemma lattice_phase_cell {b r β : ℝ} (hr : r ≠ 0) (k : ℕ) :
    (∫ x in (b + r * (k : ℝ))..(b + r * ((k+1 : ℕ) : ℝ)), e (β * ((x-b)/r))) =
      (r : ℂ) * e ((k : ℝ)*β) * (∫ u in (0 : ℝ)..1, e (β*u)) := by
  let a := b + r * (k : ℝ)
  let F (x : ℝ) := e (β * ((x-b)/r))
  have ha : b + r * ((k+1 : ℕ) : ℝ) = a + r * 1 := by dsimp [a]; push_cast; ring
  rw [ha]
  change (∫ x in a..(a+r*1), F x) = _
  have H := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := (1 : ℝ)) F r a
  rw [mul_zero, add_zero] at H
  rw [← H, Complex.real_smul]
  have hh (u : ℝ) : F (a + r*u) = e ((k : ℝ)*β) * e (β*u) := by
    dsimp [a, F]
    rw [← e_add]
    congr 1
    field_simp
    ring
  simp_rw [hh, intervalIntegral.integral_const_mul, mul_assoc]

private lemma lattice_phase_integral_discrepancy {β : ℝ} (hβ : |β| ≤ 1/2) :
    ‖1 - (∫ u in (0 : ℝ)..1, e (β*u))‖ ≤ 2 * ‖1 - e β‖ := by
  have hc : Continuous (fun u : ℝ => e (β*u)) := continuous_e_mul β
  have hconst : (∫ _ : ℝ in (0 : ℝ)..1, (1 : ℂ)) = 1 := by simp
  rw [← hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable ..)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (1 : ℝ)) (C := 2 * ‖1 - e β‖)
    (f := fun u => 1 - e (β*u))
  apply (h ?_).trans (by simp)
  intro u hu
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
  rw [norm_sub_rev (1 : ℂ), norm_sub_rev (1 : ℂ)]
  have h₁ := norm_e_sub_one_le (β*u)
  have h₂ := four_mul_abs_le_norm_e_sub_one hβ
  rw [abs_mul, abs_of_nonneg hu.1.le] at h₁
  have h₃ : 2 * Real.pi * |β| * u ≤ 2 * Real.pi * |β| :=
    mul_le_of_le_one_right (by positivity) hu.2
  have h₄ := mul_le_mul_of_nonneg_right (show 2 * Real.pi ≤ 8 by linarith [Real.pi_lt_four])
    (abs_nonneg β)
  linarith

private lemma lattice_weighted_sum_discrepancy (w : ℕ → ℂ) {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖(1-z) * ∑ k ∈ Finset.range n, w k * z^k‖ ≤
      ‖w 0‖ + ‖w n‖ + ∑ k ∈ Finset.range n, ‖w (k+1) - w k‖ := by
  have he : (1-z) * (∑ k ∈ Finset.range n, w k * z^k) =
      w 0 - w n * z^n + ∑ k ∈ Finset.range n, (w (k+1) - w k) * z^(k+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa [norm_mul, norm_pow, hz] using norm_sub_le (w 0) (w n * z^n)
  · simpa [norm_mul, norm_pow, hz] using norm_sum_le (Finset.range n)
      (fun k => (w (k+1) - w k) * z^(k+1))

private lemma lattice_phase_telescope_bounded {f f' : ℝ → ℂ} {b r β B : ℝ}
    (hr : 0 < r) (hb : 0 ≤ b) (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    (hvi : IntegrableOn f' (Ioi 0)) (hB : ∀ x ≥ 0, ‖f x‖ ≤ B) (n : ℕ) :
    ‖(1-e β) * ∑ k ∈ Finset.range n, f (b+r*(k:ℝ)) * e ((k:ℝ)*β)‖ ≤
      2 * B + (∫ x in Ioi 0, ‖f' x‖) := by
  let z (k : ℕ) := b + r*(k:ℝ)
  have hz (k : ℕ) : z k ≤ z (k+1) := by dsimp [z]; push_cast; linarith
  have hzn (k : ℕ) : 0 ≤ z k := by dsimp [z]; positivity
  simp_rw [e_nat_mul]
  refine (lattice_weighted_sum_discrepancy (fun k => f (z k)) (norm_e β) n).trans ?_
  have hvar k : ‖f (z (k+1)) - f (z k)‖ ≤ ∫ x in z k..z (k+1), ‖f' x‖ :=
    latticeNorm_sub_le_integral hd hc (hz k) le_rfl
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range n) => hvar k)
  rw [lattice_sum_integral hc.norm] at hsum
  have hn : z 0 ≤ z n := by dsimp [z]; simp; positivity
  have hfin := hsum.trans (lattice_local_integral_le (hzn 0) hn hvi)
  linarith [hB (z 0) (hzn 0), hB (z n) (hzn n)]

/-- Absolute-value bound for the pole kernel from the weight and derivative
integrals. -/
theorem latticeKernel_norm_le {f f' : ℝ → ℂ} {b r β : ℝ}
    (hr : 0 < r) (hb : 0 ≤ b) (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    (hfi : IntegrableOn f (Ioi 0)) (hvi : IntegrableOn f' (Ioi 0)) :
    ‖latticeKernel f b r β‖ ≤ (∫ x in Ioi 0, ‖f x‖) / r + (∫ x in Ioi 0, ‖f' x‖) := by
  have hs := latticeKernel_summable (β := β) hr hb hd hc hfi hvi
  apply le_of_tendsto (hs.hasSum.tendsto_sum_nat.norm)
  exact Eventually.of_forall fun n => (norm_sum_le ..).trans <| by
    simp_rw [norm_mul, norm_e, mul_one]
    exact latticeKernel_finite_norm_le hr hb hd hc hfi hvi n

/-- Frequency-decay bound for the pole kernel, including frequency zero. -/
theorem latticeKernel_four_mul_abs_le {f f' : ℝ → ℂ} {b r β B : ℝ}
    (hr : 0 < r) (hb : 0 ≤ b) (hβ : |β| ≤ 1/2)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    (hfi : IntegrableOn f (Ioi 0)) (hvi : IntegrableOn f' (Ioi 0))
    (hB : ∀ x ≥ 0, ‖f x‖ ≤ B) :
    4 * |β| * ‖latticeKernel f b r β‖ ≤ 2 * B + (∫ x in Ioi 0, ‖f' x‖) := by
  have hs := latticeKernel_summable (β := β) hr hb hd hc hfi hvi
  have H : ‖(1-e β) * latticeKernel f b r β‖ ≤ 2 * B + (∫ x in Ioi 0, ‖f' x‖) :=
    le_of_tendsto ((hs.hasSum.tendsto_sum_nat.const_mul (1-e β)).norm)
      (Eventually.of_forall (lattice_phase_telescope_bounded hr hb hd hc hvi hB))
  rw [norm_mul, norm_sub_rev (1:ℂ)] at H
  exact (mul_le_mul_of_nonneg_right (four_mul_abs_le_norm_e_sub_one hβ) (norm_nonneg _)).trans H

private lemma latticeKernel_cell_weight_error {f f' : ℝ → ℂ} {b r β : ℝ}
    (hr : 0 < r) (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') (k : ℕ) :
    ‖(r:ℂ) * (∫ u in (0:ℝ)..1, e (β*u)) * (f (b+r*(k:ℝ)) * e ((k:ℝ)*β)) -
      ∫ x in (b+r*(k:ℝ))..(b+r*((k+1:ℕ):ℝ)), f x * e (β*((x-b)/r))‖ ≤
        r * (∫ x in (b+r*(k:ℝ))..(b+r*((k+1:ℕ):ℝ)), ‖f' x‖) := by
  let a := b+r*(k:ℝ)
  let c := b+r*((k+1:ℕ):ℝ)
  let G (x : ℝ) := e (β*((x-b)/r))
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hGc : Continuous G := (continuous_e_mul β).comp ((continuous_id.sub continuous_const).div_const r)
  have hlen : c - a = r := by dsimp [a,c]; push_cast; ring
  have hac : a ≤ c := by linarith
  have hphase := lattice_phase_cell (β := β) (b := b) hr.ne' k
  change (∫ x in a..c, G x) = _ at hphase
  have heq : (r:ℂ) * (∫ u in (0:ℝ)..1, e (β*u)) * (f a * e ((k:ℝ)*β)) =
      ∫ x in a..c, f a * G x := by rw [intervalIntegral.integral_const_mul, hphase]; ring
  change ‖_ * (f a * _) - ∫ x in a..c, f x * G x‖ ≤ _
  have hconst : Continuous (fun x => f a * G x) := continuous_const.mul hGc
  have hdiff : (∫ x in a..c, (f a * G x) - (f x * G x)) =
      (∫ x in a..c, f a * G x) - (∫ x in a..c, f x * G x) := by
    simpa only [Pi.mul_apply] using intervalIntegral.integral_sub
      (hconst.intervalIntegrable a c) ((hfc.mul hGc).intervalIntegrable a c)
  rw [heq, ← hdiff]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ∫ x in a..c, ‖f' x‖) ?_).trans_eq
  · rw [abs_of_nonneg (sub_nonneg.mpr hac), hlen, mul_comm]
  · intro x hx
    rw [uIoc_of_le hac] at hx
    rw [← sub_mul, norm_mul, show ‖G x‖ = 1 from norm_e _, mul_one, norm_sub_rev]
    exact latticeNorm_sub_le_integral hd hc hx.1.le hx.2

/-- Lattice-to-continuum conversion with an explicit bound, including at zero
frequency. The error depends on the weight and its variation, with no loss in
the length of the short support. -/
theorem latticeKernel_integral_sub_le {f f' : ℝ → ℂ} {b r β B : ℝ}
    (hr : 0 < r) (hb : 0 ≤ b) (hbr : b ≤ r) (hβ : |β| ≤ 1/2)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    (hfi : IntegrableOn f (Ioi 0)) (hvi : IntegrableOn f' (Ioi 0))
    (hB : ∀ x ≥ 0, ‖f x‖ ≤ B) :
    ‖(r:ℂ) * latticeKernel f b r β - e (-β*b/r) *
        (∫ x in Ioi (0:ℝ), f x * e (β*x/r))‖ ≤
      r * (5*B + 3*(∫ x in Ioi 0, ‖f' x‖)) := by
  let z (k : ℕ) := b + r*(k:ℝ)
  let F (x : ℝ) := f x * e (β*((x-b)/r))
  let J := ∫ u in (0:ℝ)..1, e (β*u)
  let S (n : ℕ) := ∑ k ∈ Finset.range n, f (z k) * e ((k:ℝ)*β)
  let V := ∫ x in Ioi (0:ℝ), ‖f' x‖
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hFc : Continuous F := hfc.mul ((continuous_e_mul β).comp
    ((continuous_id.sub continuous_const).div_const r))
  have hz0 : z 0 = b := by simp [z]
  have hzn (n : ℕ) : z 0 ≤ z n := by dsimp [z]; simp; positivity
  have hV0 : 0 ≤ V := integral_nonneg fun _ => norm_nonneg _
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 le_rfl)
  have hhead : ‖∫ x in (0:ℝ)..b, F x‖ ≤ r*B := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_).trans ?_
    · intro x hx
      rw [uIoc_of_le hb] at hx
      dsimp [F]
      rw [norm_mul, norm_e, mul_one]
      exact hB x hx.1.le
    · rw [sub_zero, abs_of_nonneg hb, mul_comm B]
      exact mul_le_mul_of_nonneg_right hbr hB0
  have hquad (n : ℕ) : ‖(r:ℂ)*J*S n - ∫ x in b..z n, F x‖ ≤ r*V := by
    have heq : (r:ℂ)*J*S n - (∫ x in b..z n, F x) =
        ∑ k ∈ Finset.range n, ((r:ℂ)*J*(f (z k)*e ((k:ℝ)*β)) -
          ∫ x in z k..z (k+1), F x) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, lattice_sum_integral hFc, hz0]
    rw [heq]
    refine (norm_sum_le ..).trans ?_
    refine (Finset.sum_le_sum (fun k _ => latticeKernel_cell_weight_error hr hd hc k)).trans ?_
    rw [← Finset.mul_sum, lattice_sum_integral hc.norm]
    have hz₀ : 0 ≤ z 0 := by rw [hz0]; exact hb
    exact mul_le_mul_of_nonneg_left (lattice_local_integral_le hz₀ (hzn n) hvi) hr.le
  have hosc (n : ℕ) : ‖(1-J)*S n‖ ≤ 2*(2*B+V) := by
    have htel := lattice_phase_telescope_bounded (β := β) hr hb hd hc hvi hB n
    change ‖(1-e β)*S n‖ ≤ _ at htel
    rw [norm_mul] at htel ⊢
    exact (mul_le_mul_of_nonneg_right (lattice_phase_integral_discrepancy hβ)
      (norm_nonneg (S n))).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htel (by norm_num))
  have hfinite (n : ℕ) : ‖(r:ℂ)*S n - ∫ x in (0:ℝ)..z n, F x‖ ≤ r*(5*B+3*V) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := b) (hFc.intervalIntegrable ..)
      (hFc.intervalIntegrable ..)]
    have hsplit : (r:ℂ)*S n - ((∫ x in (0:ℝ)..b, F x) + ∫ x in b..z n, F x) =
        ((r:ℂ)*((1-J)*S n) + ((r:ℂ)*J*S n - ∫ x in b..z n, F x)) - ∫ x in (0:ℝ)..b, F x := by ring
    rw [hsplit]
    have hosc' : ‖(r:ℂ)*((1-J)*S n)‖ ≤ r * (2*(2*B+V)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left (hosc n) hr.le
    calc
      _ ≤ (r * (2*(2*B+V)) + r*V) + r*B :=
        (norm_sub_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add hosc' (hquad n))) hhead)
      _ = _ := by ring
  have hFi : IntegrableOn F (Ioi 0) := by
    change Integrable F (volume.restrict (Ioi 0))
    refine (show Integrable f (volume.restrict (Ioi 0)) from hfi).mono
      hFc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simp [F, norm_e]
  have hzT : Tendsto z atTop atTop := by
    dsimp [z]
    exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hr)
  have hI := intervalIntegral_tendsto_integral_Ioi (0:ℝ) hFi hzT
  have hS := (latticeKernel_summable (β := β) hr hb hd hc hfi hvi).hasSum.tendsto_sum_nat
  have hL : ‖(r:ℂ)*latticeKernel f b r β - ∫ x in Ioi (0:ℝ), F x‖ ≤ r*(5*B+3*V) :=
    le_of_tendsto (((hS.const_mul (r:ℂ)).sub hI).norm) (Eventually.of_forall hfinite)
  have he : F = fun x => e (-β*b/r)*(f x*e (β*x/r)) := by
    funext x
    dsimp [F]
    rw [show β*((x-b)/r) = -β*b/r + β*x/r by ring, e_add]
    ring
  rwa [he, integral_const_mul] at hL

end

end FareyGoldbach.APAsymmetricGoldbach

open MeasureTheory Filter Set
open scoped Topology BigOperators Interval

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

private lemma latticeDamping_tendsto {X : ℝ} (hX : 0 < X) :
    Tendsto (fun x : ℝ => Real.exp (-x/X)) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  have h := tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (inv_pos.mpr hX))
  convert h using 1
  ext x
  simp only [Function.comp_apply, id_eq]
  ring

theorem latticeDamping_integrable {X : ℝ} (hX : 0 < X) :
    IntegrableOn (fun x : ℝ => Real.exp (-x/X)) (Ioi 0) := by
  simpa [div_eq_inv_mul] using integrableOn_exp_mul_Ioi (a := -(X⁻¹ : ℝ))
    (neg_neg_of_pos (inv_pos.mpr hX)) 0

private lemma latticeDamping_integral {X : ℝ} (hX : 0 < X) :
    (∫ x in Ioi (0:ℝ), Real.exp (-x/X)) = X := by
  have h := integral_exp_mul_Ioi (a := -(X⁻¹ : ℝ)) (neg_neg_of_pos (inv_pos.mpr hX)) 0
  simpa [div_eq_inv_mul] using h

/-- Derivative and size controls for a smooth nonincreasing damped bracket.
The total variation on the positive half-line is exactly its value at zero. -/
theorem dampedAntitone_kernelWeight {f : ℝ → ℝ} {X : ℝ}
    (hX : 0 < X) (hf : ContDiff ℝ 1 f) (hm : AntitoneOn f (Ici 0))
    (hb : ∀ x ≥ 0, 0 ≤ f x ∧ f x ≤ Real.exp (-x/X)) :
    (∀ x, HasDerivAt (fun x => (f x : ℂ)) ((deriv f x : ℝ) : ℂ) x) ∧
      Continuous (fun x => ((deriv f x : ℝ) : ℂ)) ∧
      IntegrableOn (fun x => (f x : ℂ)) (Ioi 0) ∧
      IntegrableOn (fun x => ((deriv f x : ℝ) : ℂ)) (Ioi 0) ∧
      (∀ x ≥ 0, ‖(f x : ℂ)‖ ≤ 1) ∧
      (∫ x in Ioi (0:ℝ), ‖((deriv f x : ℝ) : ℂ)‖) = f 0 := by
  have hfd := hf.differentiable (by norm_num)
  have hder (x : ℝ) : HasDerivAt f (deriv f x) x := (hfd x).hasDerivAt
  have hn (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : deriv f x ≤ 0 := by
    have hlt : (0:ℝ) < x := hx
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hlt)]
    exact hm.derivWithin_nonpos
  have ht : Tendsto f atTop (𝓝 0) := squeeze_zero'
    ((eventually_ge_atTop 0).mono fun x hx => (hb x hx).1)
    ((eventually_ge_atTop 0).mono fun x hx => (hb x hx).2) (latticeDamping_tendsto hX)
  have hfi : Integrable f (volume.restrict (Ioi 0)) := by
    refine (show Integrable (fun x : ℝ => Real.exp (-x/X)) _ from latticeDamping_integrable hX).mono'
      hf.continuous.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x hx.le).1]
    exact (hb x hx.le).2
  have hdi : Integrable (deriv f) (volume.restrict (Ioi 0)) :=
    integrableOn_Ioi_deriv_of_nonpos' (fun x _ => hder x) hn ht
  have hI := integral_Ioi_of_hasDerivAt_of_nonpos' (fun x (_ : x ∈ Ici 0) => hder x) hn ht
  refine ⟨fun x => (hder x).ofReal_comp, Complex.continuous_ofReal.comp hf.continuous_deriv_one,
    hfi.ofReal, hdi.ofReal, ?_, ?_⟩
  · intro x hx
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb x hx).1]
    exact (hb x hx).2.trans (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hX.le))
  · calc
      (∫ x in Ioi (0:ℝ), ‖((deriv f x : ℝ) : ℂ)‖) = ∫ x in Ioi (0:ℝ), -(deriv f x) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        change ‖((deriv f x : ℝ) : ℂ)‖ = -(deriv f x)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (hn x hx)]
      _ = _ := by rw [integral_neg, hI]; ring

/-- Bounds (15) and (16) for the damped nonincreasing brackets. The third
component makes the progression discretization error uniform in the bracket. -/
theorem latticeKernel_dampedAntitone_bounds {f : ℝ → ℝ} {b r β X : ℝ}
    (hr : 0 < r) (hb : 0 ≤ b) (hbr : b ≤ r) (hβ : |β| ≤ 1/2)
    (hX : 0 < X) (hf : ContDiff ℝ 1 f) (hm : AntitoneOn f (Ici 0))
    (hfdom : ∀ x ≥ 0, 0 ≤ f x ∧ f x ≤ Real.exp (-x/X)) :
    let W := fun x => (f x : ℂ)
    ‖latticeKernel W b r β‖ ≤ X/r+1 ∧
      4 * |β| * ‖latticeKernel W b r β‖ ≤ 3 ∧
      ‖(r:ℂ)*latticeKernel W b r β - e (-β*b/r)*
        (∫ x in Ioi (0:ℝ), W x * e (β*x/r))‖ ≤ 8*r := by
  obtain ⟨hd, hc, hfi, hvi, hB, hV⟩ := dampedAntitone_kernelWeight hX hf hm hfdom
  have hzero : f 0 ≤ 1 := by simpa using (hfdom 0 le_rfl).2
  have hmass : (∫ x in Ioi (0:ℝ), ‖(f x : ℂ)‖) ≤ X := by
    rw [← latticeDamping_integral hX]
    apply setIntegral_mono_on (Integrable.norm hfi) (latticeDamping_integrable hX) measurableSet_Ioi
    intro x hx
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hfdom x hx.le).1]
    exact (hfdom x hx.le).2
  refine ⟨(latticeKernel_norm_le hr hb hd hc hfi hvi).trans ?_,
    (latticeKernel_four_mul_abs_le hr hb hβ hd hc hfi hvi hB).trans ?_,
    (latticeKernel_integral_sub_le hr hb hbr hβ hd hc hfi hvi hB).trans ?_⟩
  · rw [hV]
    exact add_le_add (div_le_div_of_nonneg_right hmass hr.le) hzero
  · rw [hV]
    linarith
  · rw [hV]
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hzero)]

/-- Exact Laplace transform supplying the continuous long-end pole. -/
theorem latticeDamping_poleIntegral {X v : ℝ} (hX : 0 < X) :
    (∫ x in Ioi (0:ℝ), (Real.exp (-x/X) : ℂ) * e (v*x)) =
      (1 : ℂ) / ((X:ℂ)⁻¹ - 2*(Real.pi:ℂ)*Complex.I*(v:ℂ)) := by
  let a : ℂ := -((X:ℂ)⁻¹ - 2*(Real.pi:ℂ)*Complex.I*(v:ℂ))
  have ha : a.re < 0 := by
    simpa [a] using neg_neg_of_pos (inv_pos.mpr hX)
  have H (x : ℝ) : (Real.exp (-x/X) : ℂ) * e (v*x) = Complex.exp (a * (x:ℂ)) := by
    rw [Complex.ofReal_exp, e, ← Complex.exp_add]
    congr 1
    push_cast
    simp [a, div_eq_mul_inv]
    ring
  simp_rw [H]
  rw [integral_exp_mul_complex_Ioi ha]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, a, neg_div_neg_eq]

end

end FareyGoldbach.APAsymmetricGoldbach

open MeasureTheory Filter Set
open scoped Topology BigOperators Interval

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

/-- Bounds for the actual exponential long pole kernel, including comparison
with the closed form of the character pole. -/
theorem latticeKernel_exponential_bounds {b r β X : ℝ}
    (hr : 0 < r) (hb : 0 ≤ b) (hbr : b ≤ r) (hβ : |β| ≤ 1/2) (hX : 0 < X) :
    let F := fun x => (Real.exp (-x/X) : ℂ)
    ‖latticeKernel F b r β‖ ≤ X/r+1 ∧
      4 * |β| * ‖latticeKernel F b r β‖ ≤ 3 ∧
      ‖(r:ℂ)*latticeKernel F b r β - e (-β*b/r)*
        ((1 : ℂ) / ((X:ℂ)⁻¹ - 2*(Real.pi:ℂ)*Complex.I*((β/r : ℝ):ℂ)))‖ ≤ 8*r := by
  have hf : ContDiff ℝ 1 (fun x : ℝ => Real.exp (-x/X)) :=
    Real.contDiff_exp.comp (contDiff_id.neg.div_const X)
  have hm : AntitoneOn (fun x : ℝ => Real.exp (-x/X)) (Ici 0) := by
    intro x _ y _ hxy
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hxy) hX.le)
  have hdom (x : ℝ) (_ : 0 ≤ x) : 0 ≤ Real.exp (-x/X) ∧ Real.exp (-x/X) ≤ Real.exp (-x/X) :=
    ⟨(Real.exp_pos _).le, le_rfl⟩
  have H := latticeKernel_dampedAntitone_bounds hr hb hbr hβ hX hf hm hdom
  have heq : (∫ x in Ioi (0:ℝ), (Real.exp (-x/X):ℂ) * e (β*x/r)) =
      (1 : ℂ) / ((X:ℂ)⁻¹ - 2*(Real.pi:ℂ)*Complex.I*((β/r : ℝ):ℂ)) := by
    simp_rw [show ∀ x : ℝ, β*x/r = (β/r)*x from fun x => by ring]
    exact latticeDamping_poleIntegral hX
  exact ⟨H.1, H.2.1, by simpa only [heq] using H.2.2⟩

end

end FareyGoldbach.APAsymmetricGoldbach

open MeasureTheory Filter Set
open scoped Topology BigOperators Interval

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

set_option maxHeartbeats 1000000 in
/-- Transport of variation under rescaling a real cutoff and applying
exponential damping. The bound remains valid for a fixed nonmonotone bump. -/
theorem dampedProfile_kernelWeight {w : ℝ → ℝ} {X M : ℝ}
    (hX : 0 < X) (hM : 0 < M) (hw : ContDiff ℝ 1 w)
    (hwrange : ∀ u ≥ 0, 0 ≤ w u ∧ w u ≤ 1)
    (hwi : IntegrableOn (deriv w) (Ioi 0)) :
    let F := fun x => (w (x/M) * Real.exp (-x/X) : ℝ)
    (∀ x, HasDerivAt (fun x => (F x : ℂ)) ((deriv F x : ℝ) : ℂ) x) ∧
      Continuous (fun x => ((deriv F x : ℝ) : ℂ)) ∧
      IntegrableOn (fun x => (F x : ℂ)) (Ioi 0) ∧
      IntegrableOn (fun x => ((deriv F x : ℝ) : ℂ)) (Ioi 0) ∧
      (∀ x ≥ 0, ‖(F x : ℂ)‖ ≤ 1) ∧
      (∫ x in Ioi (0:ℝ), ‖((deriv F x : ℝ) : ℂ)‖) ≤ (∫ x in Ioi (0:ℝ), |deriv w x|) + 1 := by
  let F := fun x => w (x/M) * Real.exp (-x/X)
  let D := fun x => Real.exp (-x/X)
  let A := fun x => |deriv w (x/M)|/M
  let B := fun x => D x/X
  change (∀ x, HasDerivAt (fun x => (F x : ℂ)) ((deriv F x : ℝ) : ℂ) x) ∧ _
  have hFc : ContDiff ℝ 1 F := (hw.comp (contDiff_id.div_const M)).mul
    (Real.contDiff_exp.comp (contDiff_id.neg.div_const X))
  have hFd (x : ℝ) : HasDerivAt F (deriv F x) x := ((hFc.differentiable (by norm_num)) x).hasDerivAt
  have hformula (x : ℝ) : deriv F x = (deriv w (x/M)/M)*D x - w (x/M)*D x/X := by
    have hw' := ((hw.differentiable (by norm_num)) (x/M)).hasDerivAt
    have hww := hw'.comp x ((hasDerivAt_id x).div_const M)
    have hd := (((hasDerivAt_id x).neg).div_const X).exp
    have H : HasDerivAt F (deriv w (x/M)*(1/M)*D x + w (x/M)*(D x*(-1/X))) x :=
      hww.mul hd
    rw [H.deriv]
    ring
  have hdom (x : ℝ) (hx : 0 ≤ x) : 0 ≤ F x ∧ F x ≤ D x := by
    have hu := hwrange (x/M) (div_nonneg hx hM.le)
    exact ⟨mul_nonneg hu.1 (Real.exp_pos _).le, mul_le_of_le_one_left (Real.exp_pos _).le hu.2⟩
  have hb (x : ℝ) (hx : 0 ≤ x) : |deriv F x| ≤ A x + B x := by
    rw [hformula]
    refine (abs_sub_le _ (0 : ℝ) _).trans ?_
    simp only [sub_zero, zero_sub, abs_neg]
    have hu := hwrange (x/M) (div_nonneg hx hM.le)
    have hd₀ : 0 ≤ D x := (Real.exp_pos _).le
    have hd₁ : D x ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hX.le)
    simp only [abs_mul, abs_div, abs_of_pos hM, abs_of_pos hX, abs_of_nonneg hd₀, abs_of_nonneg hu.1]
    exact add_le_add (mul_le_of_le_one_right (by positivity) hd₁)
      (div_le_div_of_nonneg_right (mul_le_of_le_one_left hd₀ hu.2) hX.le)
  have hAi : IntegrableOn A (Ioi 0) := by
    have hv : IntegrableOn (fun x => deriv w (x/M)) (Ioi 0) := by
      have h := (integrableOn_Ioi_comp_mul_left_iff (deriv w) 0 (inv_pos.mpr hM)).mpr
        (by simpa using hwi)
      simpa [div_eq_inv_mul] using h
    have h := (Integrable.norm hv).div_const M
    change Integrable A (volume.restrict (Ioi 0))
    simpa [A, Real.norm_eq_abs] using h
  have hBi : IntegrableOn B (Ioi 0) := by
    change Integrable (fun x => D x / X) (volume.restrict (Ioi 0))
    exact (show Integrable D (volume.restrict (Ioi 0)) from latticeDamping_integrable hX).div_const X
  have hFi : Integrable F (volume.restrict (Ioi 0)) := by
    refine (show Integrable D _ from latticeDamping_integrable hX).mono'
      hFc.continuous.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa [Real.norm_eq_abs, abs_of_nonneg (hdom x hx.le).1] using (hdom x hx.le).2
  have hDeri : Integrable (deriv F) (volume.restrict (Ioi 0)) := by
    refine ((show Integrable A _ from hAi).add (show Integrable B _ from hBi)).mono'
      hFc.continuous_deriv_one.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa only [Real.norm_eq_abs, Pi.add_apply] using hb x hx.le
  have hAI : (∫ x in Ioi (0:ℝ), A x) = ∫ x in Ioi (0:ℝ), |deriv w x| := by
    have ht := integral_comp_mul_left_Ioi' (fun x => |deriv w x|) 0 (inv_pos.mpr hM)
    simp only [smul_eq_mul, mul_zero] at ht
    simpa [A, div_eq_inv_mul, integral_const_mul] using ht
  have hBI : (∫ x in Ioi (0:ℝ), B x) = 1 := by
    have ht := integral_exp_mul_Ioi (a := -(X⁻¹ : ℝ)) (neg_neg_of_pos (inv_pos.mpr hX)) 0
    have Heq : (∫ x in Ioi (0:ℝ), D x) = X := by simpa [D, div_eq_inv_mul] using ht
    rw [show B = fun x => D x / X by rfl, integral_div, Heq, div_self hX.ne']
  refine ⟨fun x => (hFd x).ofReal_comp, Complex.continuous_ofReal.comp hFc.continuous_deriv_one,
    hFi.ofReal, hDeri.ofReal, ?_, ?_⟩
  · intro x hx
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hdom x hx).1]
    exact (hdom x hx).2.trans (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hX.le))
  · calc
      (∫ x in Ioi (0:ℝ), ‖((deriv F x : ℝ) : ℂ)‖) ≤ ∫ x in Ioi (0:ℝ), A x + B x := by
        have hnorm : IntegrableOn (fun x => ‖((deriv F x : ℝ) : ℂ)‖) (Ioi 0) := hDeri.ofReal.norm
        have hab : IntegrableOn (fun x => A x + B x) (Ioi 0) :=
          (show Integrable A _ from hAi).add (show Integrable B _ from hBi)
        refine setIntegral_mono_on hnorm hab measurableSet_Ioi ?_
        intro x hx
        simpa only [Complex.norm_real, Real.norm_eq_abs] using hb x hx.le
      _ = _ := by rw [integral_add hAi hBi, hAI, hBI]

end

end FareyGoldbach.APAsymmetricGoldbach

open MeasureTheory Filter Set
open scoped Topology BigOperators Interval

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

theorem compactProfile_deriv_integrable {w : ℝ → ℝ} {a c : ℝ}
    (hw : ContDiff ℝ 1 w) (hs : Function.support w ⊆ Icc a c) :
    IntegrableOn (deriv w) (Ioi 0) :=
  (hw.continuous_deriv_one.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs).deriv).integrableOn

private theorem latticeShort_integral_truncate {G : ℝ → ℂ} {T : ℝ}
    (hT : 0 ≤ T) (hG : IntegrableOn G (Ioi 0)) (hz : ∀ x > T, G x = 0) :
    (∫ x in Ioi (0:ℝ), G x) = ∫ x in (0:ℝ)..T, G x := by
  have ht : (∫ x in Ioi T, G x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hz x hx
  have h := intervalIntegral.integral_Ioi_sub_Ioi hG hT
  rwa [ht, sub_zero] at h

/-- Short support specializes the lattice estimates to the same integral
endpoint used in the short-character pole. -/
theorem latticeKernel_profile_bounds {w : ℝ → ℝ} {X M b r β T : ℝ}
    (hr : 0 < r) (hb : 0 ≤ b) (hbr : b ≤ r) (hβ : |β| ≤ 1/2)
    (hX : 0 < X) (hM : 0 < M) (hT : 0 ≤ T) (hw : ContDiff ℝ 1 w)
    (hwrange : ∀ u ≥ 0, 0 ≤ w u ∧ w u ≤ 1)
    (hwi : IntegrableOn (deriv w) (Ioi 0)) (hwzero : ∀ x > T, w (x/M) = 0) :
    let W := fun x => ((w (x/M) * Real.exp (-x/X) : ℝ) : ℂ)
    let V := ∫ x in Ioi (0:ℝ), |deriv w x|
    ‖latticeKernel W b r β‖ ≤ T/r + (V+1) ∧
      4 * |β| * ‖latticeKernel W b r β‖ ≤ 3+V ∧
      ‖(r:ℂ)*latticeKernel W b r β - e (-β*b/r)*
        (∫ x in (0:ℝ)..T, W x * e (β*x/r))‖ ≤ r*(8+3*V) := by
  let W (x : ℝ) : ℂ := (w (x/M) * Real.exp (-x/X) : ℝ)
  let V := ∫ x in Ioi (0:ℝ), |deriv w x|
  obtain ⟨hd, hc, hfi, hvi, hB, hV⟩ := dampedProfile_kernelWeight hX hM hw hwrange hwi
  have hWc : Continuous W := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hmass : (∫ x in Ioi (0:ℝ), ‖W x‖) ≤ T := by
    have ht : (∫ x in Ioi T, ‖W x‖) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simp [W, hwzero x hx]
    have he := intervalIntegral.integral_Ioi_sub_Ioi (Integrable.norm hfi) hT
    rw [ht, sub_zero] at he
    rw [he]
    have H := intervalIntegral.integral_mono_on hT (hWc.norm.intervalIntegrable (μ := volume) (0:ℝ) T)
      (intervalIntegrable_const (c := (1 : ℝ))) fun x (hx : x ∈ Icc 0 T) => hB x hx.1
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using H
  have hF : IntegrableOn (fun x => W x * e (β*x/r)) (Ioi 0) := by
    have hcont : Continuous (fun x => W x * e (β*x/r)) := by
      have harg (x : ℝ) : β*x/r = (β/r)*x := by ring
      simp_rw [harg]
      exact hWc.mul (continuous_e_mul _)
    change Integrable (fun x => W x * e (β*x/r)) (volume.restrict (Ioi 0))
    refine (show Integrable W _ from hfi).mono hcont.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    simp [norm_e]
  have htrunc := latticeShort_integral_truncate hT hF (fun x hx => by simp [W, hwzero x hx])
  constructor
  · apply (latticeKernel_norm_le (β := β) hr hb hd hc hfi hvi).trans
    exact add_le_add (div_le_div_of_nonneg_right hmass hr.le) hV
  constructor
  · apply (latticeKernel_four_mul_abs_le hr hb hβ hd hc hfi hvi hB).trans
    linarith only [hV]
  · have he := latticeKernel_integral_sub_le hr hb hbr hβ hd hc hfi hvi hB
    change ‖(r:ℂ)*latticeKernel W b r β - e (-β*b/r)*
      (∫ x in (0:ℝ)..T, W x * e (β*x/r))‖ ≤ r*(8+3*V)
    rw [← htrunc]
    refine he.trans ?_
    apply mul_le_mul_of_nonneg_left _ hr.le
    linarith only [hV]

end

end FareyGoldbach.APAsymmetricGoldbach

open MeasureTheory Filter Set
open scoped Topology BigOperators Interval

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

private theorem step_profile_deriv (step : SmoothCutoffStep) {a δ : ℝ} (hδ : 0 < δ) :
    let w := fun x => step.weight ((a-x)/δ)
    ContDiff ℝ 1 w ∧ IntegrableOn (deriv w) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ), |deriv w x|) ≤ 1 := by
  let w := fun x => step.weight ((a-x)/δ)
  have hd1 : ContDiff ℝ 1 step.weight := step.smooth.of_le le_top
  have hwd : ContDiff ℝ 1 w := hd1.comp ((contDiff_const.sub contDiff_id).div_const δ)
  have hder (x : ℝ) : HasDerivAt w (deriv w x) x :=
    ((hwd.differentiable (by norm_num)) x).hasDerivAt
  have hwa : Antitone w := fun u v huv => step.mono
    (div_le_div_of_nonneg_right (sub_le_sub_left huv a) hδ.le)
  have hneg (x : ℝ) (_ : x ∈ Ioi (0:ℝ)) : deriv w x ≤ 0 := hwa.deriv_nonpos
  have hwt : Tendsto w atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop a] with x hx
    exact (step.zero _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hδ.le)).symm
  refine ⟨hwd, integrableOn_Ioi_deriv_of_nonpos' (fun x _ => hder x) hneg hwt, ?_⟩
  have hh := integral_Ioi_of_hasDerivAt_of_nonpos' (fun x (_ : x ∈ Ici 0) => hder x) hneg hwt
  have hi : (∫ x in Ioi (0:ℝ), |deriv w x|) = ∫ x in Ioi (0:ℝ), -(deriv w x) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact abs_of_nonpos (hneg x hx)
  rw [hi, integral_neg, hh]
  simpa [w] using (step.range ((a-0)/δ)).2

/-- Both translated smooth bracket profiles have uniform pole-kernel bounds.
Use translation `a = 1` for the lower bracket and `a = 1 + δ` for the upper. -/
theorem latticeKernel_step_bounds (step : SmoothCutoffStep) {a δ X M b r β : ℝ}
    (hr : 0 < r) (hb : 0 ≤ b) (hbr : b ≤ r) (hβ : |β| ≤ 1/2)
    (hX : 0 < X) (hM : 0 < M) (hδ : 0 < δ) (ha : a ≤ 5/4) :
    let W := fun x => ((step.weight ((a-x/M)/δ) * Real.exp (-x/X) : ℝ) : ℂ)
    let T := (5/4:ℝ)*M
    ‖latticeKernel W b r β‖ ≤ T/r+2 ∧
      4 * |β| * ‖latticeKernel W b r β‖ ≤ 4 ∧
      ‖(r:ℂ)*latticeKernel W b r β - e (-β*b/r)*
        (∫ x in (0:ℝ)..T, W x * e (β*x/r))‖ ≤ 11*r := by
  let w := fun x => step.weight ((a-x)/δ)
  obtain ⟨hwd, hwi, hV⟩ := step_profile_deriv step (a:=a) hδ
  have hrange : ∀ u ≥ 0, 0 ≤ w u ∧ w u ≤ 1 := fun u _ => step.range _
  have hzero (x : ℝ) (hx : (5/4:ℝ)*M < x) : w (x/M) = 0 := by
    have hh := (lt_div_iff₀ hM).mpr hx
    exact step.zero _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha.trans hh.le)) hδ.le)
  have H := latticeKernel_profile_bounds hr hb hbr hβ hX hM (by positivity)
    hwd hrange hwi hzero
  have hV' : (∫ x in Ioi (0:ℝ), |deriv w x|) ≤ 1 := hV
  refine ⟨H.1.trans ?_, H.2.1.trans ?_, H.2.2.trans ?_⟩
  · linarith only [hV']
  · linarith only [hV']
  · nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hV')]

/-- The fixed interior bump has the same truncation endpoint and a finite
variation constant independent of the size of the cutoff. -/
theorem latticeKernel_bump_bounds (bump : SmoothInteriorBump) {X M b r β : ℝ}
    (hr : 0 < r) (hb : 0 ≤ b) (hbr : b ≤ r) (hβ : |β| ≤ 1/2)
    (hX : 0 < X) (hM : 0 < M) :
    let W := fun x => ((bump.weight (x/M) * Real.exp (-x/X) : ℝ) : ℂ)
    let T := (5/4:ℝ)*M
    let V := ∫ x in Ioi (0:ℝ), |deriv bump.weight x|
    ‖latticeKernel W b r β‖ ≤ T/r + (V+1) ∧
      4 * |β| * ‖latticeKernel W b r β‖ ≤ 3+V ∧
      ‖(r:ℂ)*latticeKernel W b r β - e (-β*b/r)*
        (∫ x in (0:ℝ)..T, W x * e (β*x/r))‖ ≤ r*(8+3*V) := by
  have hw : ContDiff ℝ 1 bump.weight := bump.smooth.of_le le_top
  have hwi := compactProfile_deriv_integrable hw bump.support
  have hzero (x : ℝ) (hx : (5/4:ℝ)*M < x) : bump.weight (x/M) = 0 := by
    by_contra hne
    have H : x / M ∈ Icc (1/4:ℝ) (3/4) := bump.support (Function.mem_support.mpr hne)
    have hh : (5/4:ℝ) < x/M := (lt_div_iff₀ hM).mpr hx
    linarith only [H.2, hh]
  exact latticeKernel_profile_bounds hr hb hbr hβ hX hM (by positivity) hw
    (fun u _ => bump.range u) hwi hzero

end

end FareyGoldbach.APAsymmetricGoldbach

open scoped BigOperators

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

/-- The nonnegative weight deleted when passing from Mangoldt to genuine primes. -/
def primePowerWeight (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n - primeWeight n

private theorem primePowerWeight_nonneg (n : ℕ) : 0 ≤ primePowerWeight n :=
  sub_nonneg.mpr (primeWeight_le_vonMangoldt n)

@[simp] private theorem primePowerWeight_zero : primePowerWeight 0 = 0 := by
  simp [primePowerWeight, primeWeight]

/-- The explicit Chebyshev constant for the higher-prime-power weight. -/
def primePowerChebyshevConstant : ℝ := (Real.log 4 + 4) * 3

private theorem primePowerChebyshevConstant_nonneg : 0 ≤ primePowerChebyshevConstant := by
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold primePowerChebyshevConstant
  positivity

private theorem primePower_chebyshev (Y : ℝ) :
    Chebyshev.psi Y - Chebyshev.theta Y ≤ primePowerChebyshevConstant * Real.sqrt Y := by
  rcases le_total Y 1 with h | h
  · rw [Chebyshev.theta_eq_zero_of_le_one h, Chebyshev.psi_eq_zero_of_le_one h, sub_self]
    exact mul_nonneg primePowerChebyshevConstant_nonneg (Real.sqrt_nonneg _)
  have hbase (n : ℕ) (hn : 2 ≤ n) :
      Chebyshev.psi (Y ^ (1 / (n : ℝ))) ≤ (Real.log 4 + 4) * Real.sqrt Y := by
    grw [Chebyshev.psi_le_const_mul_self (by positivity), Real.sqrt_eq_rpow Y]
    gcongr
    norm_cast
  unfold primePowerChebyshevConstant
  linarith [Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi Y,
    hbase 2 le_rfl, hbase 3 (by decide), hbase 5 (by decide)]

/-- For each higher exponent, the residue-root count bounds the actual
deleted weight of the corresponding prime powers. -/
theorem primePowerWeight_fixedExponent_residue_le {r b j A B : ℕ} [NeZero r]
    (hb : Nat.Coprime b r) (hj : 2 ≤ j) {V : ℝ} (hV : 0 < V) (hupper : (B : ℝ) ^ j ≤ V) :
    let S := (Finset.Ioc A B).filter (fun n : ℕ => n ^ j ≡ b [MOD r])
    let R := powerResidueRoots r b j
    let count (u : ZMod r) := (⌊((B : ℝ) - u.val) / r⌋ - ⌊((A : ℝ) - u.val) / r⌋).toNat
    (∑ p ∈ S.filter Nat.Prime, primePowerWeight (p ^ j)) ≤
      (Real.log V / (j : ℝ)) * ∑ u ∈ R, (count u : ℝ) := by
  classical
  dsimp only
  let S := (Finset.Ioc A B).filter (fun n : ℕ => n ^ j ≡ b [MOD r])
  calc
    (∑ p ∈ S.filter Nat.Prime, primePowerWeight (p ^ j)) =
        ∑ p ∈ S.filter Nat.Prime, primeWeight p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hprime := (Finset.mem_filter.mp hp).2
      rw [primePowerWeight, ArithmeticFunction.vonMangoldt_apply_pow (by omega : j ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime hprime]
      simp [primeWeight, hprime, Nat.Prime.not_prime_pow (x := p) hj]
    _ ≤ ∑ p ∈ S, primeWeight p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ => primeWeight_nonneg p)
    _ ≤ _ := (primePowerMass_residue_roots hb hj hV hupper).2

/-- The unrestricted higher-power mass. Restricting to a residue class can only
decrease it. The local root-fiber count in `primePowerMass_residue_roots` handles
shorter intervals without an assumed saving in the modulus. -/
theorem primePowerMass_sqrt_le (Y : ℝ) :
    (∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, primePowerWeight n) ≤
      primePowerChebyshevConstant * Real.sqrt Y := by
  classical
  have hid : (∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, primePowerWeight n) =
      Chebyshev.psi Y - Chebyshev.theta Y := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : n.Prime
    · simp [primePowerWeight, primeWeight, hn, ArithmeticFunction.vonMangoldt_apply_prime hn]
    · simp [primePowerWeight, primeWeight, hn]
  rw [hid]
  exact primePower_chebyshev Y

/-- Short-end deletion for every progression mask, phase, or smooth weight
of norm at most one. The support extends to the full upper bracket. -/
theorem shortPrimePowerMass_le {M : ℝ} (hM : 1 ≤ M) (z : ℕ → ℂ)
    (hz : ∀ n, ‖z n‖ ≤ 1) :
    ‖∑ n ∈ Finset.Ioc 0 ⌊(5 / 4 : ℝ) * M⌋₊, (primePowerWeight n : ℂ) * z n‖ ≤
      (2 * primePowerChebyshevConstant) * Real.sqrt M := by
  have hM₀ : 0 ≤ M := by linarith
  calc
    ‖∑ n ∈ Finset.Ioc 0 ⌊(5 / 4 : ℝ) * M⌋₊, (primePowerWeight n : ℂ) * z n‖ ≤
        ∑ n ∈ Finset.Ioc 0 ⌊(5 / 4 : ℝ) * M⌋₊, ‖(primePowerWeight n : ℂ) * z n‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊(5 / 4 : ℝ) * M⌋₊, primePowerWeight n := by
      apply Finset.sum_le_sum
      intro n _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (primePowerWeight_nonneg n)]
      exact mul_le_of_le_one_right (primePowerWeight_nonneg n) (hz n)
    _ ≤ primePowerChebyshevConstant * Real.sqrt ((5 / 4 : ℝ) * M) := primePowerMass_sqrt_le _
    _ ≤ (2 * primePowerChebyshevConstant) * Real.sqrt M := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      have h : Real.sqrt (5 / 4 : ℝ) ≤ 2 := (Real.sqrt_le_iff).2 (by norm_num)
      calc
        _ ≤ primePowerChebyshevConstant * (2 * Real.sqrt M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg M))
            primePowerChebyshevConstant_nonneg
        _ = _ := by ring

/-- A numerical constant for summing exponentially damped higher prime powers. -/
def dampedPrimePowerConstant : ℝ := primePowerChebyshevConstant / (1 - 2 * Real.exp (-1))

private theorem dampedPrimePower_partial_le {X : ℝ} (hX : 1 ≤ X) (N : ℕ) :
    (∑ n ∈ Finset.range N, primePowerWeight n * Real.exp (-(n : ℝ) / X)) ≤
      dampedPrimePowerConstant * Real.sqrt X := by
  classical
  have hX₀ : 0 < X := by linarith
  let U (j : ℕ) : ℝ := ((j : ℝ) + 1) * X
  let W (j n : ℕ) : ℝ := if (n : ℝ) ≤ U j then
    primePowerWeight n * Real.exp (-(j : ℝ)) else 0
  have hW (j n : ℕ) : 0 ≤ W j n := by
    unfold W
    split_ifs <;> positivity [primePowerWeight_nonneg n]
  have hmajor (n : ℕ) (hn : n ∈ Finset.range N) :
      primePowerWeight n * Real.exp (-(n : ℝ) / X) ≤ ∑ j ∈ Finset.range N, W j n := by
    let j := ⌊(n : ℝ) / X⌋₊
    have hj₀ : (j : ℝ) ≤ (n : ℝ) / X := Nat.floor_le (by positivity)
    have hj₁ : (n : ℝ) / X < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hjn : j ≤ n := by
      exact_mod_cast hj₀.trans (div_le_self (Nat.cast_nonneg n) hX)
    have hj : j ∈ Finset.range N := Finset.mem_range.mpr (hjn.trans_lt (Finset.mem_range.mp hn))
    have hnu : (n : ℝ) ≤ U j := (div_le_iff₀ hX₀).mp hj₁.le
    have hterm : primePowerWeight n * Real.exp (-(n : ℝ) / X) ≤ W j n := by
      unfold W
      rw [ite_eq_left hnu]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (primePowerWeight_nonneg n)
      rw [neg_div]
      exact neg_le_neg hj₀
    exact hterm.trans (Finset.single_le_sum (fun i _ => hW i n) hj)
  have hband (j : ℕ) :
      (∑ n ∈ Finset.range N, W j n) ≤
        (primePowerChebyshevConstant * Real.sqrt X) * ((2 * Real.exp (-1)) ^ j) := by
    have hU (j : ℕ) : 0 ≤ U j := by dsimp [U]; positivity
    have hsub : (Finset.range N).filter (fun n : ℕ => (n : ℝ) ≤ U j ∧ 0 < n) ⊆
        Finset.Ioc 0 ⌊U j⌋₊ := by
      intro n hn
      obtain ⟨_, hle, hn₀⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Ioc.mpr ⟨hn₀, (Nat.le_floor_iff (hU j)).mpr hle⟩
    have hmass : (∑ n ∈ (Finset.range N).filter (fun n : ℕ => (n : ℝ) ≤ U j ∧ 0 < n),
        primePowerWeight n) ≤ primePowerChebyshevConstant * Real.sqrt (U j) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => primePowerWeight_nonneg n)).trans
        (primePowerMass_sqrt_le (U j))
    have hsum : (∑ n ∈ Finset.range N, W j n) =
        (∑ n ∈ (Finset.range N).filter (fun n : ℕ => (n : ℝ) ≤ U j ∧ 0 < n),
          primePowerWeight n) * Real.exp (-(j : ℝ)) := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hn₀ : 0 < n
      · by_cases h : (n : ℝ) ≤ U j <;> simp [W, h, hn₀]
      · have hn : n = 0 := by omega
        simp [hn, W]
    have hroot : Real.sqrt (U j) ≤ (2 : ℝ) ^ j * Real.sqrt X := by
      have hsin : Real.sqrt ((j : ℝ) + 1) ≤ (j : ℝ) + 1 := by
        apply (Real.sqrt_le_iff).mpr
        constructor
        · positivity
        · have hj₀ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          nlinarith
      have hjpow : (j : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := j))
      dsimp [U]
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ j + 1)]
      exact mul_le_mul_of_nonneg_right (hsin.trans hjpow) (Real.sqrt_nonneg _)
    rw [hsum]
    calc
      _ ≤ (primePowerChebyshevConstant * Real.sqrt (U j)) * Real.exp (-(j : ℝ)) :=
        mul_le_mul_of_nonneg_right hmass (Real.exp_pos _).le
      _ ≤ (primePowerChebyshevConstant * ((2 : ℝ) ^ j * Real.sqrt X)) * Real.exp (-(j : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot primePowerChebyshevConstant_nonneg)
          (Real.exp_pos _).le
      _ = _ := by
        have heq : Real.exp (-(j : ℝ)) = Real.exp (-1) ^ j := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
        rw [mul_pow, heq]
        ring
  let R := (2 : ℝ) * Real.exp (-1)
  have hR₀ : 0 ≤ R := by dsimp [R]; positivity
  have hR₁ : ‖R‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hR₀]
    dsimp [R]
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos _)).mpr Real.exp_one_gt_two
  have hgeom := hasSum_geometric_of_norm_lt_one hR₁
  calc
    _ ≤ ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range N, W j n :=
      Finset.sum_le_sum hmajor
    _ = ∑ j ∈ Finset.range N, ∑ n ∈ Finset.range N, W j n := Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range N, (primePowerChebyshevConstant * Real.sqrt X) * R ^ j :=
      Finset.sum_le_sum (fun j _ => hband j)
    _ ≤ dampedPrimePowerConstant * Real.sqrt X := by
      rw [← Finset.mul_sum]
      have hsum : (∑ j ∈ Finset.range N, R ^ j) ≤ (1 - R)⁻¹ := by
        rw [← hgeom.tsum_eq]
        exact hgeom.summable.sum_le_tsum _ (fun n _ => pow_nonneg hR₀ n)
      calc
        _ ≤ (primePowerChebyshevConstant * Real.sqrt X) * (1 - R)⁻¹ :=
          mul_le_mul_of_nonneg_left hsum
            (mul_nonneg primePowerChebyshevConstant_nonneg (Real.sqrt_nonneg X))
        _ = _ := by unfold dampedPrimePowerConstant; dsimp [R]; ring

/-- Global higher-power deletion in every genuine-prime progression.
Apply a bounded mask and phase after summing the nonnegative real majorant. -/
theorem dampedPrimePowerMass_le {X : ℝ} (hX : 1 ≤ X) (z : ℕ → ℂ)
    (hz : ∀ n, ‖z n‖ ≤ 1) :
    Summable (fun n => ‖((primePowerWeight n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * z n‖) ∧
    ‖∑' n, ((primePowerWeight n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * z n‖ ≤
      dampedPrimePowerConstant * Real.sqrt X := by
  let f (n : ℕ) := ((primePowerWeight n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * z n
  have hle (N : ℕ) : (∑ n ∈ Finset.range N, ‖f n‖) ≤
      dampedPrimePowerConstant * Real.sqrt X := by
    apply le_trans _ (dampedPrimePower_partial_le hX N)
    apply Finset.sum_le_sum
    intro n _
    have hn₀ : 0 ≤ primePowerWeight n * Real.exp (-(n : ℝ) / X) :=
      mul_nonneg (primePowerWeight_nonneg n) (Real.exp_pos _).le
    dsimp [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn₀]
    exact mul_le_of_le_one_right hn₀ (hz n)
  have hf := summable_of_sum_range_le (fun n => norm_nonneg (f n)) hle
  exact ⟨hf, (norm_tsum_le_tsum_norm hf).trans (hf.tsum_le_of_sum_range_le hle)⟩

/-- After removing higher powers on the unit side, only the prime divisors
of the character modulus contribute to the nonunit side. -/
def nonunitPrimeTerm (q : ℕ) (z : ℕ → ℂ) (n : ℕ) : ℂ :=
  if Nat.Coprime n q then 0 else (primeWeight n : ℂ) * z n

private theorem nonunitPrimeTerm_zero {q n : ℕ} (hq : 0 < q) (z : ℕ → ℂ)
    (hn : n ∉ q.primeFactors) : nonunitPrimeTerm q z n = 0 := by
  unfold nonunitPrimeTerm
  by_cases hcop : Nat.Coprime n q
  · simp [hcop]
  · by_cases hp : n.Prime
    · have hdvd : n ∣ q := by
        by_contra h
        exact hcop (hp.coprime_iff_not_dvd.mpr h)
      exact (hn (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hq.ne'⟩)).elim
    · simp [hcop, primeWeight, hp]

private theorem primeFactors_logMass_le {q : ℕ} (hq : 0 < q) :
    (∑ p ∈ q.primeFactors, Real.log (p : ℝ)) ≤ Real.log (q : ℝ) := by
  have hprod : (∏ p ∈ q.primeFactors, p) ≤ q :=
    Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hpos (p : ℕ) (hp : p ∈ q.primeFactors) : (0 : ℝ) < p :=
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  rw [← Real.log_prod (fun p hp => (hpos p hp).ne')]
  apply Real.log_le_log (Finset.prod_pos hpos)
  rw [← Nat.cast_prod]
  exact_mod_cast hprod

private theorem nonunitPrimeTerm_norm_le {q : ℕ} {z : ℕ → ℂ}
    (hz : ∀ n, ‖z n‖ ≤ 1) {n : ℕ} (hn : n ∈ q.primeFactors) :
    ‖nonunitPrimeTerm q z n‖ ≤ Real.log (n : ℝ) := by
  have hp := Nat.prime_of_mem_primeFactors hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hp.one_lt.le)
  unfold nonunitPrimeTerm
  split_ifs
  · simpa using hlog
  · rw [norm_mul, primeWeight, ite_eq_left hp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
    exact mul_le_of_le_one_right hlog (hz n)

/-- Short and long bounds for the actual prime nonunit term. The mask can
contain the exponential damping, so the bound does not depend on the cutoff. -/
theorem nonunitPrimeMass_le {q : ℕ} (hq : 0 < q) (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1) :
    (∀ s : Finset ℕ, ‖∑ n ∈ s, nonunitPrimeTerm q z n‖ ≤ Real.log (q : ℝ)) ∧
    Summable (fun n => ‖nonunitPrimeTerm q z n‖) ∧
    ‖∑' n, nonunitPrimeTerm q z n‖ ≤ Real.log (q : ℝ) := by
  classical
  have hfin (s : Finset ℕ) : ‖∑ n ∈ s, nonunitPrimeTerm q z n‖ ≤ Real.log (q : ℝ) := by
    have hsplit : (∑ n ∈ s, nonunitPrimeTerm q z n) =
        ∑ n ∈ s.filter (fun n => n ∈ q.primeFactors), nonunitPrimeTerm q z n := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      split_ifs with h
      · rfl
      · exact nonunitPrimeTerm_zero hq z h
    rw [hsplit]
    calc
      _ ≤ ∑ n ∈ s.filter (fun n => n ∈ q.primeFactors), ‖nonunitPrimeTerm q z n‖ :=
        norm_sum_le _ _
      _ ≤ ∑ n ∈ s.filter (fun n => n ∈ q.primeFactors), Real.log (n : ℝ) :=
        Finset.sum_le_sum (fun n hn => nonunitPrimeTerm_norm_le hz (Finset.mem_filter.mp hn).2)
      _ ≤ ∑ n ∈ q.primeFactors, Real.log (n : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact fun n hn => (Finset.mem_filter.mp hn).2
        · intro n hn _
          exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hn).one_lt.le)
      _ ≤ _ := primeFactors_logMass_le hq
  refine ⟨hfin, summable_of_ne_finset_zero (s := q.primeFactors) ?_, ?_⟩
  · intro n hn
    simp [nonunitPrimeTerm_zero hq z hn]
  · rw [tsum_eq_sum (s := q.primeFactors) (f := nonunitPrimeTerm q z)
      (fun _ hn => nonunitPrimeTerm_zero hq z hn)]
    exact hfin q.primeFactors

/-- Absolute summability of the exponentially damped Mangoldt series,
uniform with respect to every unit-side mask and phase of norm at most one. -/
theorem dampedVonMangoldt_summable {X : ℝ} (hX : 0 < X) (z : ℕ → ℂ)
    (hz : ∀ n, ‖z n‖ ≤ 1) :
    Summable (fun n => ‖((ArithmeticFunction.vonMangoldt n *
      Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * z n‖) := by
  let v := Real.exp (-(1 / X))
  have hv : ‖v‖ < 1 := by
    change ‖Real.exp (-(1 / X))‖ < 1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [Real.exp_lt_one_iff]
    exact neg_neg_of_pos (one_div_pos.mpr hX)
  have hs : Summable (fun n : ℕ => (n : ℝ) * v ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hv
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs
  have hvn : Real.exp (-(n : ℝ) / X) = v ^ n := by
    dsimp [v]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hn : ArithmeticFunction.vonMangoldt n ≤ (n : ℝ) := by
    by_cases h : n = 0
    · simp [h]
    · exact ArithmeticFunction.vonMangoldt_le_log.trans
        ((Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).trans
          (sub_le_self _ zero_le_one))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← hvn]
  exact (mul_le_of_le_one_right (by positivity) (hz n)).trans
    (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le)

end

end FareyGoldbach.APAsymmetricGoldbach

open scoped BigOperators
open MeasureTheory

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

/-- A damped summand at a positive lattice site. -/
def weightedProgressionTerm (r b : ℕ) (X : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℂ :=
  if 0 < n ∧ n ≡ b [MOD r] then (Real.exp (-(n : ℝ) / X) * u n : ℝ) else 0

/-- A damped series in the integer progression coordinate. -/
def weightedProgression (r b : ℕ) (X : ℝ) (u : ℕ → ℝ) (α : ℝ) : ℂ :=
  ∑' n, weightedProgressionTerm r b X u n * e ((progressionCoordinate r b n : ℝ) * α)

/-- Both endpoint weights with the target sum and the congruences enforced. -/
def weightedPairs (P : ReducedPair) (N : ℕ) : Finset ℕ :=
  (Finset.Ico 1 N).filter fun n => n ≡ P.b₁ [MOD P.r] ∧ N - n ≡ P.b₂ [MOD P.r]

def weightedConv (P : ReducedPair) (u v : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ weightedPairs P N, u n * v (N - n)

def weightedPrimeCount (P : ReducedPair) (M : ℝ) (w : ℝ → ℝ) (N : ℕ) : ℝ :=
  weightedConv P (fun n => primeWeight n * w ((n : ℝ) / M)) primeWeight N

def arithmeticKernel (P : ReducedPair) (M : ℝ) (w : ℝ → ℝ) (N : ℕ) : ℝ :=
  weightedConv P (fun n => w ((n : ℝ) / M)) (fun _ => 1) N

private theorem progression_mul_add_of_modEq {r b n : ℕ} (hr : 0 < r)
    (hn : n ≡ b [MOD r]) :
    (r : ℤ) * progressionCoordinate r b n + (b : ℤ) = (n : ℤ) := by
  have hd : (r : ℤ) ∣ (n : ℤ) - b := by
    rw [← dvd_neg, neg_sub, ← Nat.modEq_iff_dvd]
    exact hn
  obtain ⟨k, hk⟩ := hd
  have hq : progressionCoordinate r b n = k := by
    rw [progressionCoordinate, hk, mul_comm, Int.mul_ediv_cancel _ (by exact_mod_cast hr.ne')]
  rw [hq]
  omega

private theorem sum_fourier_characters {ι : Type*} [Countable ι]
    (w : ι → ℂ) (ν : ι → ℤ) (hw : Summable fun i => ‖w i‖) :
    (∫ α in (0 : ℝ)..1, ∑' i, w i * e ((ν i : ℝ) * α)) =
      ∑' i, w i * (if ν i = 0 then 1 else 0) := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let f (i : ι) (α : ℝ) := w i * e ((ν i : ℝ) * α)
  have hfI (i : ι) : IntervalIntegrable (f i) volume 0 1 :=
    (continuous_const.mul (continuous_e_mul (ν i : ℝ))).intervalIntegrable 0 1
  have hfμ (i : ι) : Integrable (f i) μ := (hfI i).1
  have hn (i : ι) : (∫ α, ‖f i α‖ ∂μ) = ‖w i‖ := by
    change (∫ α, ‖f i α‖ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))) = _
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simp [f, norm_e, intervalIntegral.integral_const]
  have hs : Summable (fun i => ∫ α, ‖f i α‖ ∂μ) := by simpa only [hn] using hw
  have hf (i : ι) : (∫ α, f i α ∂μ) = w i * (if ν i = 0 then 1 else 0) := by
    change (∫ α, f i α ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))) = _
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simp only [f, intervalIntegral.integral_const_mul, integral_e_int]
  rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫ α, (∑' i, f i α) ∂μ) = _
  rw [← integral_tsum_of_summable_integral_norm hfμ hs]
  simp only [hf]

private theorem weightedTerm_summable {r b : ℕ} {X C : ℝ} (hX : 0 < X)
    {u : ℕ → ℝ} (hu : ∀ n : ℕ, 0 < n → |u n| ≤ C * n) :
    Summable (fun n => ‖weightedProgressionTerm r b X u n‖) := by
  let z := Real.exp (-(1 / X))
  have hz : 0 < z := Real.exp_pos _
  have hz' : ‖z‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hz, Real.exp_lt_one_iff]
    exact neg_neg_of_pos (one_div_pos.mpr hX)
  have hC : 0 ≤ C := by simpa using (abs_nonneg (u 1)).trans (hu 1 (by decide))
  have hs : Summable fun n : ℕ => (n : ℝ) * z ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hz'
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (hs.mul_left C)
  unfold weightedProgressionTerm
  split_ifs with hn
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (-(n : ℝ) / X) = z ^ n := by
      dsimp [z]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left (hu n hn.1) (by positivity)).trans_eq (by ring)
  · simp only [norm_zero]
    positivity

/-- The same Fourier orthogonality proof gives the weighted prime count
and, on replacing the two prime weights by \(1\), the completed lattice mass. -/
theorem weightedProgression_coeff (P : ReducedPair) (N : ℕ) (X : ℝ)
    (k : ℤ) (hX : 0 < X) (hk : (P.r : ℤ) * k + (P.b₁ : ℤ) + (P.b₂ : ℤ) = N)
    {u v : ℕ → ℝ} {U V : ℝ}
    (hu : ∀ n : ℕ, 0 < n → |u n| ≤ U * n)
    (hv : ∀ n : ℕ, 0 < n → |v n| ≤ V * n) :
    (∫ α in (0 : ℝ)..1, weightedProgression P.r P.b₁ X u α *
      weightedProgression P.r P.b₂ X v α * e (-(k : ℝ) * α)) =
      (Real.exp (-(N : ℝ) / X) : ℂ) * (weightedConv P u v N : ℂ) := by
  classical
  let a := weightedProgressionTerm P.r P.b₁ X u
  let b := weightedProgressionTerm P.r P.b₂ X v
  let W (z : ℕ × ℕ) := a z.1 * b z.2
  let ν (z : ℕ × ℕ) :=
    progressionCoordinate P.r P.b₁ z.1 + progressionCoordinate P.r P.b₂ z.2 - k
  let pair : ℕ ↪ ℕ × ℕ := ⟨fun n => (n, N - n), fun _ _ h => congrArg Prod.fst h⟩
  have hs₁ : Summable (fun n => ‖a n‖) := weightedTerm_summable hX hu
  have hs₂ : Summable (fun n => ‖b n‖) := weightedTerm_summable hX hv
  have hsW : Summable (fun z => ‖W z‖) := hs₁.mul_norm hs₂
  have hphase (z : ℕ × ℕ) (α : ℝ) :
      e ((progressionCoordinate P.r P.b₁ z.1 : ℝ) * α) *
        e ((progressionCoordinate P.r P.b₂ z.2 : ℝ) * α) * e (-(k : ℝ) * α) =
      e ((ν z : ℝ) * α) := by
    rw [← e_add, ← e_add]
    congr 1
    dsimp [ν]
    push_cast
    ring
  have hsum (α : ℝ) : weightedProgression P.r P.b₁ X u α *
       weightedProgression P.r P.b₂ X v α * e (-(k : ℝ) * α) =
        ∑' z, W z * e ((ν z : ℝ) * α) := by
    have h₁ : Summable (fun n => ‖a n * e ((progressionCoordinate P.r P.b₁ n : ℝ) * α)‖) := by
      simpa only [norm_mul, norm_e, mul_one] using hs₁
    have h₂ : Summable (fun n => ‖b n * e ((progressionCoordinate P.r P.b₂ n : ℝ) * α)‖) := by
      simpa only [norm_mul, norm_e, mul_one] using hs₂
    change ((∑' n, a n * _) * (∑' n, b n * _)) * _ = _
    rw [tsum_mul_tsum_of_summable_norm h₁ h₂, ← ((h₁.mul_norm h₂).of_norm).tsum_mul_right]
    refine tsum_congr fun z => ?_
    rw [← hphase]
    dsimp [W]
    ring
  have hν (z : ℕ × ℕ) (h₁ : z.1 ≡ P.b₁ [MOD P.r])
      (h₂ : z.2 ≡ P.b₂ [MOD P.r]) : ν z = 0 ↔ z.1 + z.2 = N := by
    have h := latticeCoordinate_add_iff P (progressionCoordinate P.r P.b₁ z.1)
      (progressionCoordinate P.r P.b₂ z.2) k N hk
    rw [progression_mul_add_of_modEq P.hr h₁, progression_mul_add_of_modEq P.hr h₂] at h
    simpa only [ν, sub_eq_zero, ← Nat.cast_add, Nat.cast_inj] using h
  have hz (z : ℕ × ℕ) (hout : z ∉ (weightedPairs P N).map pair) :
      W z * (if ν z = 0 then 1 else 0) = 0 := by
    by_cases h₁ : 0 < z.1 ∧ z.1 ≡ P.b₁ [MOD P.r]
    · by_cases h₂ : 0 < z.2 ∧ z.2 ≡ P.b₂ [MOD P.r]
      · have hz' : ν z ≠ 0 := by
          intro he
          have h := (hν z h₁.2 h₂.2).1 he
          have hn : N - z.1 = z.2 := by omega
          apply hout
          apply Finset.mem_map.mpr
          refine ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h₁.1, by omega⟩, ?_⟩, ?_⟩
          · exact ⟨h₁.2, hn ▸ h₂.2⟩
          · change (z.1, N - z.1) = z
            rw [hn]
        rw [ite_eq_right hz', mul_zero]
      · simp [W, b, weightedProgressionTerm, h₂]
    · simp [W, a, weightedProgressionTerm, h₁]
  simp_rw [hsum, sum_fourier_characters W ν hsW]
  rw [tsum_eq_sum (s := (weightedPairs P N).map pair) hz, Finset.sum_map]
  unfold weightedConv
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hnI, hb₁, hb₂⟩ := Finset.mem_filter.mp hn
  have hn₁ : 0 < n := (Finset.mem_Ico.mp hnI).1
  have hnlt : n < N := (Finset.mem_Ico.mp hnI).2
  have hs : n + (N - n) = N := by omega
  have hν₀ := (hν (n, N - n) hb₁ hb₂).2 hs
  change W (n, N - n) * (if ν (n, N - n) = 0 then 1 else 0) =
    (Real.exp (-(N : ℝ) / X) : ℂ) * (u n * v (N - n) : ℝ)
  simp only [hν₀, ite_eq_left, mul_one, W, a, b, weightedProgressionTerm,
    hn₁, hb₁, hb₂, Nat.sub_pos_of_lt hnlt, and_self, Complex.ofReal_mul]
  have he : Real.exp (-(n : ℝ) / X) * Real.exp (-((N - n : ℕ) : ℝ) / X) =
      Real.exp (-(N : ℝ) / X) := by
    rw [← Real.exp_add]
    congr 1
    have hc : (n : ℝ) + (N - n : ℕ) = N := by exact_mod_cast hs
    linarith only [div_eq_mul_inv (-(n : ℝ)) X, div_eq_mul_inv (-((N - n : ℕ) : ℝ)) X,
      div_eq_mul_inv (-(N : ℝ)) X, congrArg (fun y => X⁻¹ * y) hc]
  have he' : (Real.exp (-(n : ℝ) / X) : ℂ) * (Real.exp (-((N - n : ℕ) : ℝ) / X) : ℂ) =
      (Real.exp (-(N : ℝ) / X) : ℂ) := by exact_mod_cast he
  linear_combination (u n : ℂ) * (v (N - n) : ℂ) * he'

/-- Absolute convergence yields a continuous function on the circle. -/
theorem weightedProgression_continuous {r b : ℕ} {X C : ℝ}
    (hX : 0 < X) {u : ℕ → ℝ} (hu : ∀ n : ℕ, 0 < n → |u n| ≤ C * n) :
    Continuous (weightedProgression r b X u) := by
  exact continuous_tsum (fun n =>
    continuous_const.mul (continuous_e_mul (progressionCoordinate r b n : ℝ)))
      (weightedTerm_summable (r := r) (b := b) hX hu) (fun n α => by simp [norm_e])

/-- The absolute lattice mass bounds every frequency. -/
theorem weightedProgression_norm_bound {r b : ℕ} {X C : ℝ}
    (hX : 0 < X) {u : ℕ → ℝ} (hu : ∀ n : ℕ, 0 < n → |u n| ≤ C * n) (α : ℝ) :
    ‖weightedProgression r b X u α‖ ≤ ∑' n, ‖weightedProgressionTerm r b X u n‖ := by
  have h := weightedTerm_summable (r := r) (b := b) hX hu
  unfold weightedProgression
  refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
  · simpa only [norm_mul, norm_e, mul_one] using h
  · simp [norm_e]

theorem weightedProgression_add_int (r b : ℕ) (X : ℝ) (u : ℕ → ℝ) (α : ℝ) (j : ℤ) :
    weightedProgression r b X u (α + (j : ℝ)) =
      weightedProgression r b X u α := by
  unfold weightedProgression
  refine tsum_congr fun n => ?_
  have h : (progressionCoordinate r b n : ℝ) * (α + (j : ℝ)) =
      (progressionCoordinate r b n : ℝ) * α + ((progressionCoordinate r b n * j : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h, e_add_int]

theorem weightedProgression_wrap (r b : ℕ) (X : ℝ) (u : ℕ → ℝ) (α : ℝ) :
    weightedProgression r b X u (wrap α) = weightedProgression r b X u α := by
  have h := weightedProgression_add_int r b X u α (-round α)
  simpa only [wrap, Int.cast_neg, sub_eq_add_neg] using h

theorem weightedProgression_periodic (r b : ℕ) (X : ℝ) (u : ℕ → ℝ) :
    Function.Periodic (weightedProgression r b X u) 1 := by
  intro α
  simpa using weightedProgression_add_int r b X u α 1

private theorem primeWeight_le_nat (n : ℕ) : primeWeight n ≤ (n : ℝ) := by
  unfold primeWeight
  split
  · rename_i hp
    exact (Real.log_le_sub_one_of_pos (by exact_mod_cast hp.pos)).trans (by linarith)
  · positivity

/-- The actual smoothly weighted prime convolution. -/
theorem weightedPrimeCount_coeff (P : ReducedPair) (N : ℕ) (X M : ℝ)
    (k : ℤ) (hX : 0 < X) (hk : (P.r : ℤ) * k + (P.b₁ : ℤ) + (P.b₂ : ℤ) = N)
    (w : ℝ → ℝ) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ 1) :
    (∫ α in (0 : ℝ)..1,
      weightedProgression P.r P.b₁ X (fun n => primeWeight n * w ((n : ℝ) / M)) α *
      weightedProgression P.r P.b₂ X primeWeight α * e (-(k : ℝ) * α)) =
      (Real.exp (-(N : ℝ) / X) : ℂ) * (weightedPrimeCount P M w N : ℂ) := by
  apply weightedProgression_coeff P N X k hX hk (U := 1) (V := 1)
  · intro n _
    rw [abs_of_nonneg (mul_nonneg (primeWeight_nonneg _) (hw _).1), one_mul]
    exact (mul_le_of_le_one_right (primeWeight_nonneg _) (hw _).2).trans (primeWeight_le_nat _)
  · intro n _
    rw [abs_of_nonneg (primeWeight_nonneg _), one_mul]
    exact primeWeight_le_nat _

/-- The completed product with both prime weights removed. -/
theorem arithmeticKernel_coeff (P : ReducedPair) (N : ℕ) (X M : ℝ)
    (k : ℤ) (hX : 0 < X) (hk : (P.r : ℤ) * k + (P.b₁ : ℤ) + (P.b₂ : ℤ) = N)
    (w : ℝ → ℝ) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ 1) :
    (∫ α in (0 : ℝ)..1, weightedProgression P.r P.b₁ X (fun n => w ((n : ℝ) / M)) α *
      weightedProgression P.r P.b₂ X (fun _ => 1) α * e (-(k : ℝ) * α)) =
      (Real.exp (-(N : ℝ) / X) : ℂ) * (arithmeticKernel P M w N : ℂ) := by
  apply weightedProgression_coeff P N X k hX hk (U := 1) (V := 1)
  · intro n hn
    rw [abs_of_nonneg (hw _).1, one_mul]
    exact (hw _).2.trans (by exact_mod_cast hn)
  · intro n hn
    simp only [abs_one, one_mul]
    exact_mod_cast hn

private def sharpWeight (M : ℝ) (n : ℕ) : ℝ := if (n : ℝ) ≤ M then 1 else 0

private theorem count_sharpWeight (P : ReducedPair) (M : ℝ) (N : ℕ) :
    weightedConv P (fun n => primeWeight n * sharpWeight M n) primeWeight N =
      sharpCount P M N := by
  classical
  unfold weightedConv weightedPairs sharpCount
  simp only [Finset.sum_filter, sharpWeight]
  apply Finset.sum_congr rfl
  intro n _
  by_cases h : (n : ℝ) ≤ M <;>
    by_cases h₁ : n ≡ P.b₁ [MOD P.r] <;>
    by_cases h₂ : N - n ≡ P.b₂ [MOD P.r] <;> simp [h, h₁, h₂]

private theorem count_mono_weight (P : ReducedPair) (N : ℕ) {a b : ℕ → ℝ}
    (h : ∀ n, a n ≤ b n) :
    weightedConv P (fun n => primeWeight n * a n) primeWeight N ≤
      weightedConv P (fun n => primeWeight n * b n) primeWeight N :=
  Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h n) (primeWeight_nonneg _)) (primeWeight_nonneg _)

/-- The smooth brackets straddle the actual sharp prime count. -/
theorem weightedPrimeCount_brackets (P : ReducedPair) (N : ℕ) {M δ : ℝ}
    (hM : 0 < M) (hδ : 0 < δ) (step : SmoothCutoffStep) :
    weightedPrimeCount P M (lowerBracket step δ) N ≤ sharpCount P M N ∧
    sharpCount P M N ≤ weightedPrimeCount P M (upperBracket step δ) N := by
  rw [← count_sharpWeight]
  constructor
  · apply count_mono_weight
    intro n
    by_cases hn : (n : ℝ) ≤ M
    · simpa [sharpWeight, hn, lowerBracket] using (step.range ((1 - (n : ℝ) / M) / δ)).2
    · have hc : (1 - (n : ℝ) / M) / δ ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ hδ.le
        exact sub_nonpos.mpr ((le_div_iff₀ hM).2 (by simpa using (le_of_not_ge hn)))
      simp [sharpWeight, hn, lowerBracket, step.zero _ hc]
  · apply count_mono_weight
    intro n
    by_cases hn : (n : ℝ) ≤ M
    · have hc : 1 ≤ (1 + δ - (n : ℝ) / M) / δ := by
        have : (n : ℝ) / M ≤ 1 := (div_le_iff₀ hM).2 (by simpa using hn)
        apply (le_div_iff₀ hδ).2
        linarith
      simp [sharpWeight, hn, upperBracket, step.one _ hc]
    · simpa [sharpWeight, hn, upperBracket] using (step.range ((1 + δ - (n : ℝ) / M) / δ)).1

end

end FareyGoldbach.APAsymmetricGoldbach

open scoped BigOperators

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

private theorem arithmeticKernel_mem_clipped {r : ℕ} {b U N : ℝ} {k : ℤ} (hr : 0 < r) :
    k ∈ clippedIndices r b U N ↔
      0 < b + r * (k : ℝ) ∧ b + r * (k : ℝ) ≤ U ∧ b + r * (k : ℝ) < N := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  simp only [clippedIndices, Finset.mem_Ioc, le_min_iff, Int.floor_lt, Int.le_floor]
  have hceil : k ≤ ⌈(N - b) / (r : ℝ)⌉ - 1 ↔
      (k : ℝ) < (N - b) / r := by
    rw [← Int.lt_ceil]
    omega
  rw [hceil, div_lt_iff₀ hr', le_div_iff₀ hr', lt_div_iff₀ hr']
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by linarith [mul_comm (k : ℝ) (r : ℝ)],
      by linarith [mul_comm (k : ℝ) (r : ℝ)],
      by linarith [mul_comm (k : ℝ) (r : ℝ)]⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by linarith [mul_comm (k : ℝ) (r : ℝ)],
      by linarith [mul_comm (k : ℝ) (r : ℝ)],
      by linarith [mul_comm (k : ℝ) (r : ℝ)]⟩

private theorem arithmeticKernel_coord_spec {r b n : ℕ} (hr : 0 < r)
    (hn : n ≡ b [MOD r]) :
    (r : ℤ) * progressionCoordinate r b n + (b : ℤ) = (n : ℤ) := by
  have hd : (r : ℤ) ∣ (n : ℤ) - b := by
    rw [← dvd_neg, neg_sub, ← Nat.modEq_iff_dvd]
    exact hn
  obtain ⟨k, hk⟩ := hd
  have hq : progressionCoordinate r b n = k := by
    rw [progressionCoordinate, hk, mul_comm, Int.mul_ediv_cancel _ (by exact_mod_cast hr.ne')]
  rw [hq]
  omega

/-- The completed arithmetic coefficient is the paired lattice mass, with
strict positivity at the second endpoint supplied by the same index set. -/
theorem arithmeticKernel_eq_pairedLatticeMass (P : ReducedPair) (N : ℕ)
    {M δ : ℝ} {w : ℝ → ℝ} (hM : 0 < M) (hN : N ≡ P.b₁ + P.b₂ [MOD P.r])
    (hs : ∀ u : ℝ, 1 + δ < u → w u = 0) :
    arithmeticKernel P M w N = pairedLatticeMass P.r (P.b₁ : ℝ) M (N : ℝ) δ w := by
  classical
  let U := (1 + δ) * M
  let S := (weightedPairs P N).filter (fun n : ℕ => (n : ℝ) ≤ U)
  have hcut : (∑ n ∈ weightedPairs P N, w ((n : ℝ) / M)) =
      ∑ n ∈ S, w ((n : ℝ) / M) := by
    unfold S
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : (n : ℝ) ≤ U
    · simp [hn]
    · have hw : w ((n : ℝ) / M) = 0 :=
        hs _ ((lt_div_iff₀ hM).mpr (lt_of_not_ge hn))
      simp [hn, hw]
  unfold arithmeticKernel weightedConv pairedLatticeMass
  simp only [mul_one]
  rw [hcut]
  have hmem (n : ℕ) (hn : n ∈ S) :
      1 ≤ n ∧ n < N ∧ n ≡ P.b₁ [MOD P.r] ∧ (n : ℝ) ≤ U := by
    obtain ⟨hnW, hnU⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnI, hnR, _⟩ := Finset.mem_filter.mp hnW
    exact ⟨(Finset.mem_Ico.mp hnI).1, (Finset.mem_Ico.mp hnI).2, hnR, hnU⟩
  have hcoord (n : ℕ) (hn : n ∈ S) :
      (P.r : ℤ) * progressionCoordinate P.r P.b₁ n + P.b₁ = n :=
    arithmeticKernel_coord_spec P.hr (hmem n hn).2.2.1
  have hcoordR (n : ℕ) (hn : n ∈ S) :
      (P.b₁ : ℝ) + (P.r : ℝ) * (progressionCoordinate P.r P.b₁ n : ℝ) = (n : ℝ) := by
    have heq := hcoord n hn
    rw [add_comm] at heq
    exact_mod_cast heq
  refine Finset.sum_bij (fun n _ => progressionCoordinate P.r P.b₁ n) ?_ ?_ ?_ ?_
  · intro n hn
    apply (arithmeticKernel_mem_clipped P.hr).mpr
    rw [hcoordR n hn]
    obtain ⟨hn0, hnN, _, hnU⟩ := hmem n hn
    exact ⟨Nat.cast_pos.mpr (by omega), hnU, Nat.cast_lt.mpr hnN⟩
  · intro n hn m hm hnm
    have heq : (n : ℤ) = (m : ℤ) := by
      rw [← hcoord n hn, ← hcoord m hm, hnm]
    exact_mod_cast heq
  · intro k hk
    obtain ⟨hk0, hkU, hkN⟩ := (arithmeticKernel_mem_clipped P.hr).mp hk
    let z : ℤ := (P.r : ℤ) * k + P.b₁
    have hzR : (z : ℝ) = (P.b₁ : ℝ) + (P.r : ℝ) * (k : ℝ) := by
      dsimp [z]
      push_cast
      ring
    have hz0 : 0 < z := by
      rw [← hzR] at hk0
      exact_mod_cast hk0
    let n := z.toNat
    have hnZ : (n : ℤ) = z := Int.toNat_of_nonneg hz0.le
    have hnR : (n : ℝ) = (P.b₁ : ℝ) + (P.r : ℝ) * (k : ℝ) := by
      have h : (n : ℝ) = (z : ℝ) := by exact_mod_cast hnZ
      exact h.trans hzR
    have hn0 : 1 ≤ n := by
      have hpos : (0 : ℤ) < n := by rwa [hnZ]
      omega
    have hnN : n < N := by
      rw [← hnR] at hkN
      exact_mod_cast hkN
    have hnU : (n : ℝ) ≤ U := by simpa only [hnR] using hkU
    have hnR₁ : n ≡ P.b₁ [MOD P.r] := by
      apply Nat.modEq_iff_dvd.mpr
      refine ⟨-k, ?_⟩
      rw [hnZ]
      dsimp [z]
      ring
    have hnR₂ : N - n ≡ P.b₂ [MOD P.r] := by
      apply hnR₁.add_left_cancel
      rwa [Nat.add_sub_of_le hnN.le]
    have hnM : n ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hn0, hnN⟩, hnR₁, hnR₂⟩, hnU⟩
    refine ⟨n, hnM, ?_⟩
    rw [progressionCoordinate, hnZ]
    dsimp [z]
    rw [add_sub_cancel_right, mul_comm, Int.mul_ediv_cancel _ (by exact_mod_cast P.hr.ne')]
  · intro n hn
    rw [hcoordR n hn]

/-- A weighted interior bump is dominated by the sharp true-prime count. -/
theorem bumpWeightedPrimeCount_le_sharpCount (P : ReducedPair) {M : ℝ} (hM : 0 < M)
    (bump : SmoothInteriorBump) (N : ℕ) :
    weightedPrimeCount P M bump.weight N ≤ sharpCount P M N := by
  classical
  let S := weightedPairs P N
  let T := S.filter (fun n : ℕ => (n : ℝ) ≤ M)
  let f (n : ℕ) := primeWeight n * bump.weight ((n : ℝ) / M) * primeWeight (N - n)
  have hS : (∑ n ∈ S, f n) = ∑ n ∈ T, f n := by
    unfold T
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : (n : ℝ) ≤ M
    · simp [hn]
    · have hl : (1 : ℝ) < (n : ℝ) / M := by
        apply (lt_div_iff₀ hM).mpr
        simpa using (lt_of_not_ge hn)
      have hf : bump.weight ((n : ℝ) / M) = 0 := by
        by_contra hw
        have hs := bump.support (show (n : ℝ) / M ∈ Function.support bump.weight from hw)
        exact (not_le_of_gt (by linarith : (3 / 4 : ℝ) < (n : ℝ) / M)) hs.2
      simp [f, hn, hf]
  have hT : T = (Finset.Ico 1 N).filter (fun n : ℕ =>
      (n : ℝ) ≤ M ∧ n ≡ P.b₁ [MOD P.r] ∧ N - n ≡ P.b₂ [MOD P.r]) := by
    ext n
    simp only [T, S, weightedPairs, Finset.mem_filter]
    tauto
  change (∑ n ∈ S, f n) ≤ _
  unfold sharpCount
  rw [hS, ← hT]
  apply Finset.sum_le_sum
  intro n _
  dsimp [f]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (primeWeight_nonneg n) (bump.range _).2)
    (primeWeight_nonneg (N - n))

private theorem bump_has_positive_plateau (bump : SmoothInteriorBump) :
    ∃ s t c : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧ 0 < c ∧
      ∀ u : ℝ, s ≤ u → u ≤ t → c ≤ bump.weight u := by
  have hp : ∃ u : ℝ, 0 < bump.weight u := by
    by_contra! hn
    have hzero : bump.weight = fun _ => (0 : ℝ) :=
      funext fun u => le_antisymm (hn u) (bump.range u).1
    have hm := bump.mass_pos
    simp [hzero] at hm
  obtain ⟨p, hp⟩ := hp
  have hpS : p ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := bump.support (ne_of_gt hp)
  let c := bump.weight p / 2
  let S := {u : ℝ | c < bump.weight u}
  have hc : 0 < c := by dsimp [c]; positivity
  have hS : IsOpen S := isOpen_lt continuous_const bump.smooth.continuous
  have hpS' : p ∈ S := by change c < bump.weight p; dsimp [c]; linarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS p hpS'
  let d := min (ε / 2) (1 / 8 : ℝ)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hd₁ : d ≤ ε / 2 := min_le_left _ _
  have hd₂ : d ≤ 1 / 8 := min_le_right _ _
  refine ⟨p - d, p + d, c, by linarith [hpS.1], by linarith,
    by linarith [hpS.2], hc, ?_⟩
  intro u hs ht
  have hu : u ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact le_of_lt (show c < bump.weight u from hball hu)

/-- An interior bump with positive integral gives a uniform positive completed
mass once the progression contains enough points. -/
theorem arithmeticKernel_bump_lower (bump : SmoothInteriorBump) :
    ∃ γ R : ℝ, 0 < γ ∧ 0 < R ∧ ∀ (P : ReducedPair) (N : ℕ) (M : ℝ),
      0 < M → M ≤ (N : ℝ) → N ≡ P.b₁ + P.b₂ [MOD P.r] →
      R ≤ M / (P.r : ℝ) → γ * (M / (P.r : ℝ)) ≤ arithmeticKernel P M bump.weight N := by
  obtain ⟨s, t, c, hs, hst, ht, hc, hplateau⟩ := bump_has_positive_plateau bump
  have hd : 0 < t - s := sub_pos.mpr hst
  refine ⟨c * (t - s) / 2, 2 / (t - s), by positivity, by positivity, ?_⟩
  intro P N M hM hMN hN hR
  have hwidth : (2 : ℝ) ≤ (t - s) * (M / (P.r : ℝ)) := by
    have h := (div_le_iff₀ hd).mp hR
    simpa only [mul_comm] using h
  have hsupport (u : ℝ) (hu : 1 + 0 < u) : bump.weight u = 0 := by
    by_contra h
    have huS := bump.support (show u ∈ Function.support bump.weight from h)
    linarith [huS.2]
  rw [arithmeticKernel_eq_pairedLatticeMass P N hM hN hsupport]
  exact pairedLatticeMass_interior_lower P.hr hM hMN le_rfl hs hst ht hc
    (fun u => (bump.range u).1) hplateau hwidth

/-- The arithmetic kernels of both smooth brackets differ from the sharp
length by the transition width and one lattice point. -/
theorem arithmeticKernel_brackets (P : ReducedPair) (N : ℕ) (step : SmoothCutoffStep)
    {M δ : ℝ} (hM : 0 < M) (hMN : M ≤ (N : ℝ)) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hN : N ≡ P.b₁ + P.b₂ [MOD P.r]) :
    |arithmeticKernel P M (lowerBracket step δ) N - M / (P.r : ℝ)| ≤
        δ * (M / (P.r : ℝ)) + 1 ∧
    |arithmeticKernel P M (upperBracket step δ) N - M / (P.r : ℝ)| ≤
        δ * (M / (P.r : ℝ)) + 1 := by
  have hlow (u : ℝ) (hu : 1 + δ < u) : lowerBracket step δ u = 0 := by
    apply step.zero
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have hhigh (u : ℝ) (hu : 1 + δ < u) : upperBracket step δ u = 0 := by
    apply step.zero
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  constructor
  · rw [arithmeticKernel_eq_pairedLatticeMass P N hM hN hlow]
    refine pairedLatticeMass_bracket P.hr hM hMN hδ.le hδ'
      (fun _ => (step.range _).1) (fun _ => (step.range _).2) ?_
    intro u _ hu
    apply step.one
    apply (le_div_iff₀ hδ).mpr
    linarith
  · rw [arithmeticKernel_eq_pairedLatticeMass P N hM hN hhigh]
    refine pairedLatticeMass_bracket P.hr hM hMN hδ.le hδ'
      (fun _ => (step.range _).1) (fun _ => (step.range _).2) ?_
    intro u _ hu
    apply step.one
    apply (le_div_iff₀ hδ).mpr
    linarith

end

end FareyGoldbach.APAsymmetricGoldbach

open scoped BigOperators
open MeasureTheory Set

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

/-- The unit part of a translated progression character expansion, at an integer argument. -/
theorem shiftedCharExpansion_nat {r q a b n : ℕ} (hr : 0 < r) (hq : 0 < q)
    [NeZero (r * q)] :
    (∑ χ : DirichletCharacter ℂ (r * q),
      shiftedCharCoeff r q a b χ * χ (n : ZMod (r * q))) =
      if n ≡ b [MOD r] ∧ Nat.Coprime n (r * q)
      then e ((a : ℝ) * ((n : ℝ) - b) / ((r * q : ℕ) : ℝ)) else 0 := by
  classical
  by_cases hcop : Nat.Coprime n (r * q)
  · have hu : IsUnit (n : ZMod (r * q)) := (ZMod.isUnit_iff_coprime n (r * q)).2 hcop
    have heval := charExpansion_eval r q a b hr hq hu
    have hval_mod : ((n : ZMod (r * q)).val) % r = n % r := by
      rw [ZMod.val_natCast, Nat.mod_mul_right_mod]
    have he_val : e ((a : ℝ) * ((n : ZMod (r * q)).val : ℝ) / ((r * q : ℕ) : ℝ)) =
        e ((a : ℝ) * (n : ℝ) / ((r * q : ℕ) : ℝ)) := by
      rw [ZMod.val_natCast]
      let t := n / (r * q)
      let rem := n % (r * q)
      have hdiv : r * q * t + rem = n := Nat.div_add_mod n (r * q)
      have hdivR : ((r * q : ℕ) : ℝ) * (t : ℝ) + (rem : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
      apply e_eq_of_sub_int (k := -((a * t : ℕ) : ℤ))
      have hrq0 : ((r * q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hr.ne' hq.ne')
      rw [Int.cast_neg, Int.cast_natCast, ← sub_div, div_eq_iff hrq0, Nat.cast_mul]
      change (a : ℝ) * (rem : ℝ) - (a : ℝ) * (n : ℝ) = -((a : ℝ) * (t : ℝ)) * ((r * q : ℕ) : ℝ)
      nlinarith only [hdivR]
    rw [hval_mod] at heval
    have hc := heval
    simp only [shiftedCharCoeff_eq, mul_assoc, ← Finset.mul_sum, hc]
    by_cases hmod : n ≡ b [MOD r]
    · have hmod' : n % r = b % r := hmod
      rw [ite_eq_left hmod', ite_eq_left ⟨hmod, hcop⟩, he_val, ← e_add]
      congr 1
      ring
    · have hmod' : ¬n % r = b % r := hmod
      rw [ite_eq_right hmod', ite_eq_right (fun h => hmod h.1), mul_zero]
  · have hnu : ¬ IsUnit (n : ZMod (r * q)) :=
      fun hu => hcop ((ZMod.isUnit_iff_coprime n (r * q)).1 hu)
    simp only [hcop, and_false, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro χ _
    rw [MulChar.map_nonunit χ hnu, mul_zero]

/-- One-character long residual in the physical frequency. -/
def characterLongResidual {d : ℕ} (χ : DirichletCharacter ℂ d) (X v : ℝ) : ℂ :=
  longCharacterSum χ X v - longCharacterPole χ X v

/-- One-character compact-short residual in the physical frequency. -/
def characterShortResidual {d : ℕ} (χ : DirichletCharacter ℂ d)
    (w : ℝ → ℝ) (X M v : ℝ) : ℂ :=
  shortCharacterSum χ w X M v - shortCharacterPole χ w X M v

/-- The long character residual after shifting from the physical frequency to the lattice frequency. -/
def projectedLongResidual (r q b : ℕ) [NeZero (r * q)] (X : ℝ) (a : ℕ) (β : ℝ) : ℂ :=
  e (-β * (b : ℝ) / (r : ℝ)) *
    ∑ χ : DirichletCharacter ℂ (r * q),
      shiftedCharCoeff r q a b χ * characterLongResidual χ X (β / (r : ℝ))

/-- The short character residual after shifting from the physical frequency to the lattice frequency. -/
def projectedShortResidual (r q b : ℕ) [NeZero (r * q)]
    (w : ℝ → ℝ) (X M : ℝ) (a : ℕ) (β : ℝ) : ℂ :=
  e (-β * (b : ℝ) / (r : ℝ)) *
    ∑ χ : DirichletCharacter ℂ (r * q),
      shiftedCharCoeff r q a b χ * characterShortResidual χ w X M (β / (r : ℝ))

private theorem progression_coordinate_cast {r b n : ℕ} (hr : 0 < r) (h : n ≡ b [MOD r]) :
    (r : ℝ) * (progressionCoordinate r b n : ℝ) = (n : ℝ) - (b : ℝ) := by
  have hd : (r : ℤ) ∣ (n : ℤ) - (b : ℤ) := by
    rwa [← dvd_neg, neg_sub, ← Nat.modEq_iff_dvd]
  obtain ⟨k, hk⟩ := hd
  have hq : progressionCoordinate r b n = k := by
    rw [progressionCoordinate, hk, mul_comm, Int.mul_ediv_cancel _
      (by exact_mod_cast hr.ne')]
  rw [hq]
  exact_mod_cast hk.symm

/-- Exact translation of the internal progression phase to the physical frequency. -/
theorem latticeProgressionPhase_eq {r q a b n : ℕ} (hr : 0 < r) (hq : 0 < q)
    (h : n ≡ b [MOD r]) (β : ℝ) :
    e ((progressionCoordinate r b n : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
      e (-β * (b : ℝ) / (r : ℝ)) *
        (e ((a : ℝ) * ((n : ℝ) - b) / ((r * q : ℕ) : ℝ)) * e ((β / (r : ℝ)) * (n : ℝ))) := by
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hc := progression_coordinate_cast hr h
  have hc' : (progressionCoordinate r b n : ℝ) = ((n : ℝ) - b) / (r : ℝ) := by
    exact (eq_div_iff hrR).mpr (by rw [mul_comm]; exact hc)
  rw [← e_add, ← e_add]
  congr 1
  rw [hc', Nat.cast_mul]
  field_simp
  ring

/-- The unit part of an absolutely summable Fourier series in a progression is
the finite character combination at physical frequency \(\beta/r\).
Weights may include either the exponential damping or a finite short cutoff. -/
theorem unitProgressionFourier_eq {r q a b : ℕ} (hr : 0 < r) (hq : 0 < q)
    [NeZero (r * q)] (β : ℝ) (W : ℕ → ℂ) (hW : Summable fun n => ‖W n‖) :
    (∑' n : ℕ, if n ≡ b [MOD r] ∧ Nat.Coprime n (r * q) then
      W n * e ((progressionCoordinate r b n : ℝ) * ((a : ℝ) / (q : ℝ) + β)) else 0) =
      e (-β * (b : ℝ) / (r : ℝ)) *
        ∑ χ : DirichletCharacter ℂ (r * q), shiftedCharCoeff r q a b χ *
          ∑' n : ℕ, W n * χ (n : ZMod (r * q)) * e ((β / (r : ℝ)) * n) := by
  classical
  let F (χ : DirichletCharacter ℂ (r * q)) (n : ℕ) : ℂ :=
    shiftedCharCoeff r q a b χ * (W n * χ (n : ZMod (r * q)) * e ((β / (r : ℝ)) * n))
  have hF (χ : DirichletCharacter ℂ (r * q)) : Summable (F χ) := by
    apply Summable.mul_left
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hW
    intro n
    simp only [norm_mul, norm_e, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
  calc
    _ = ∑' n : ℕ, e (-β * (b : ℝ) / (r : ℝ)) *
        ∑ χ : DirichletCharacter ℂ (r * q), F χ n := by
      apply tsum_congr
      intro n
      have hsum : (∑ χ : DirichletCharacter ℂ (r * q), F χ n) =
          W n * e ((β / (r : ℝ)) * n) *
            (∑ χ : DirichletCharacter ℂ (r * q),
              shiftedCharCoeff r q a b χ * χ (n : ZMod (r * q))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _
        simp only [F]
        ring
      rw [hsum, shiftedCharExpansion_nat hr hq]
      split_ifs with hn
      · rw [latticeProgressionPhase_eq hr hq hn.1]
        ring
      · simp
    _ = _ := by
      rw [tsum_mul_left]
      congr 1
      rw [Summable.tsum_finsetSum (s := Finset.univ) (fun χ _ => hF χ)]
      simp only [F, tsum_mul_left]

private lemma mul_modulus_le_M {r q K : ℕ} {M : ℝ}
    (hr : 0 < r) (hq : 0 < q) (hK : K = ⌊Real.sqrt (M / (r : ℝ))⌋₊)
    (hqK : q ≤ K) (hM : 0 ≤ M) : ((r * q : ℕ) : ℝ) ≤ M := by
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hqR : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hm : 0 ≤ M / (r : ℝ) := by positivity
  have hq_sqrt : (q : ℝ) ≤ Real.sqrt (M / (r : ℝ)) := by
    have hqK' : (q : ℝ) ≤ K := by exact_mod_cast hqK
    exact hqK'.trans (hK ▸ Nat.floor_le (Real.sqrt_nonneg _))
  have hq_sq := pow_le_pow_left₀ (show 0 ≤ (q : ℝ) by positivity) hq_sqrt 2
  rw [Real.sq_sqrt hm] at hq_sq
  have hq_m : (q : ℝ) ≤ M / (r : ℝ) :=
    ((le_mul_of_one_le_right (show 0 ≤ (q : ℝ) by positivity) hqR).trans (by simpa [pow_two] using hq_sq))
  rw [Nat.cast_mul, mul_comm]
  exact (le_div_iff₀ hrR).mp hq_m

/-- Integrate the all-numerator character projection after the exact change of
variables \(\beta=rv\). The norm of the outer translation phase is one. -/
theorem longNumeratorVariance_projected_le
    {step : SmoothCutoffStep} {bump : SmoothInteriorBump} (inp : ShortLongAnalyticInputs step bump)
    (hGRH : DirichletGRH)
    {r q b K : ℕ} {X M t : ℝ}
    (hr : 0 < r) (hq : 0 < q) [NeZero (r * q)] (hb : b < r)
    (hX : 2 ≤ X) (hM : 1 ≤ M) (hMX : M ≤ X)
    (hK : K = ⌊Real.sqrt (M / (r : ℝ))⌋₊) (hqK : q ≤ K)
    (htM : (r : ℝ) / M ≤ t) (ht : t ≤ 1 / 2)
    (hCharInt : ∀ χ : DirichletCharacter ℂ (r * q),
      IntervalIntegrable (fun β => ‖characterLongResidual χ X (β / (r : ℝ))‖ ^ 2)
        volume (-t) t)
    (hProjInt : ∀ a ∈ coprimeClasses q,
      IntervalIntegrable (fun β => ‖projectedLongResidual r q b X a β‖ ^ 2) volume (-t) t) :
    (∑ a ∈ coprimeClasses q, ∫ β in (-t)..t, ‖projectedLongResidual r q b X a β‖ ^ 2) ≤
      inp.longConstant * (q : ℝ) * X * (Real.log X) ^ 2 * t := by
  classical
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hM0 : 0 < M := by linarith
  have hX0 : 0 < X := by linarith
  have ht0 : 0 < t := (div_pos hrR hM0).trans_le htM
  have htU : t / (r : ℝ) ≤ 1 / 2 :=
    (div_le_self ht0.le hr1).trans ht
  have htL : 1 / (2 * X) ≤ t / (r : ℝ) := by
    have h1 : 1 / X ≤ 1 / M := one_div_le_one_div_of_le hM0 hMX
    have h2 : 1 / (2 * X) ≤ 1 / X := one_div_le_one_div_of_le hX0 (by linarith)
    apply (h2.trans h1).trans
    rw [div_le_div_iff₀ hM0 hrR]
    simpa only [one_mul] using (div_le_iff₀ hM0).mp htM
  have hd : ((r * q : ℕ) : ℝ) ≤ X := (mul_modulus_le_M hr hq hK hqK (by linarith)).trans hMX
  have hV (χ : DirichletCharacter ℂ (r * q)) :
      (∫ β in (-t)..t, ‖characterLongResidual χ X (β / (r : ℝ))‖ ^ 2) ≤
        inp.longConstant * X * t * (Real.log X) ^ 2 := by
    have h := inp.dampedLong hGRH (r * q) χ X (t / (r : ℝ)) hX hd htL htU
    change (∫ v in (-(t / (r : ℝ)))..(t / (r : ℝ)),
        ‖characterLongResidual χ X v‖ ^ 2) ≤ _ at h
    rw [intervalIntegral.integral_comp_div
      (fun v => ‖characterLongResidual χ X v‖ ^ 2) hrR.ne', neg_div, smul_eq_mul]
    calc
      _ ≤ (r : ℝ) * (inp.longConstant * X * (t / (r : ℝ)) * (Real.log X) ^ 2) :=
        mul_le_mul_of_nonneg_left h hrR.le
      _ = _ := by field_simp
  let φ : ℝ := ((r * q).totient : ℝ)
  have hφ : 0 < φ := by
    dsimp [φ]
    exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos hr hq))
  have hab : -t ≤ t := by linarith
  calc
    _ = ∫ β in (-t)..t,
        ∑ a ∈ coprimeClasses q, ‖projectedLongResidual r q b X a β‖ ^ 2 := by
      symm
      simpa only [Finset.sum_apply] using
        intervalIntegral.integral_finsetSum (fun a ha => hProjInt a ha)
    _ ≤ ∫ β in (-t)..t, ((q : ℝ) / φ) *
        ∑ χ : DirichletCharacter ℂ (r * q), ‖characterLongResidual χ X (β / (r : ℝ))‖ ^ 2 := by
      apply intervalIntegral.integral_mono_on hab
      · convert IntervalIntegrable.sum _ (fun a ha => hProjInt a ha) using 1
        ext β
        simp only [Finset.sum_apply]
      · convert (IntervalIntegrable.sum Finset.univ (fun χ _ => hCharInt χ)).const_mul
            ((q : ℝ) / φ) using 1
        ext β
        simp only [Finset.sum_apply]
      · intro β _
        simpa [projectedLongResidual, norm_mul, norm_e, φ] using
          (numerator_projection_sq_le hr hq hb
            (fun χ => characterLongResidual χ X (β / (r : ℝ))))
    _ = ((q : ℝ) / φ) *
        ∑ χ : DirichletCharacter ℂ (r * q),
          ∫ β in (-t)..t, ‖characterLongResidual χ X (β / (r : ℝ))‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      simpa only [Finset.sum_apply] using
        intervalIntegral.integral_finsetSum (s := Finset.univ) (fun χ _ => hCharInt χ)
    _ ≤ ((q : ℝ) / φ) * (φ * (inp.longConstant * X * t * (Real.log X) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∑ _χ : DirichletCharacter ℂ (r * q),
            inp.longConstant * X * t * (Real.log X) ^ 2 :=
          Finset.sum_le_sum (fun χ _ => hV χ)
        _ = _ := by
          change _ = (((r * q).totient : ℕ) : ℝ) * _
          rw [← sum_one_dirichletChar (r * q), Finset.sum_mul]
          simp
    _ = _ := by field_simp

/-- Add the local arithmetic correction to the character projection and retain
the \(qXt(\log X)^2\) long variance, with no progression-modulus factor. -/
theorem longNumeratorVariance_le
    {step : SmoothCutoffStep} {bump : SmoothInteriorBump} (inp : ShortLongAnalyticInputs step bump)
    (hGRH : DirichletGRH)
    {r q b K : ℕ} {X M t C : ℝ}
    (hr : 0 < r) (hq : 0 < q) [NeZero (r * q)] (hb : b < r)
    (hX : 2 ≤ X) (hM : 1 ≤ M) (hMX : M ≤ X)
    (hK : K = ⌊Real.sqrt (M / (r : ℝ))⌋₊) (hqK : q ≤ K)
    (htM : (r : ℝ) / M ≤ t) (ht : t ≤ 1 / 2)
    (E U : ℕ → ℝ → ℂ)
    (hE : ∀ a ∈ coprimeClasses q, ∀ β ∈ Icc (-t) t,
      E a β = projectedLongResidual r q b X a β + U a β)
    (hU : ∀ a ∈ coprimeClasses q, ∀ β ∈ Icc (-t) t,
      ‖U a β‖ ≤ C * Real.sqrt X * Real.log X)
    (_hC : 0 ≤ C)
    (hCharInt : ∀ χ : DirichletCharacter ℂ (r * q),
      IntervalIntegrable (fun β => ‖characterLongResidual χ X (β / (r : ℝ))‖ ^ 2)
        volume (-t) t)
    (hProjInt : ∀ a ∈ coprimeClasses q,
      IntervalIntegrable (fun β => ‖projectedLongResidual r q b X a β‖ ^ 2) volume (-t) t)
    (hEInt : ∀ a ∈ coprimeClasses q,
      IntervalIntegrable (fun β => ‖E a β‖ ^ 2) volume (-t) t) :
    (∑ a ∈ coprimeClasses q, ∫ β in (-t)..t, ‖E a β‖ ^ 2) ≤
      (2 * inp.longConstant + 4 * C ^ 2) * (q : ℝ) * X * (Real.log X) ^ 2 * t := by
  classical
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hM0 : 0 < M := by linarith
  have ht0 : 0 < t := (div_pos hrR hM0).trans_le htM
  have hab : -t ≤ t := by linarith
  have hX0 : 0 ≤ X := by linarith
  let c : ℝ := C ^ 2 * X * (Real.log X) ^ 2
  have hZ := longNumeratorVariance_projected_le inp hGRH hr hq hb hX hM hMX hK hqK
    htM ht hCharInt hProjInt
  have hbound (a : ℕ) (ha : a ∈ coprimeClasses q) :
      (∫ β in (-t)..t, ‖E a β‖ ^ 2) ≤
        2 * (∫ β in (-t)..t, ‖projectedLongResidual r q b X a β‖ ^ 2) + 4 * c * t := by
    calc
      _ ≤ ∫ β in (-t)..t, 2 * ‖projectedLongResidual r q b X a β‖ ^ 2 + 2 * c := by
        apply intervalIntegral.integral_mono_on hab (hEInt a ha)
          (((hProjInt a ha).const_mul (2 : ℝ)).add intervalIntegrable_const)
        intro β hβ
        rw [hE a ha β hβ]
        have h₀ := pow_le_pow_left₀ (norm_nonneg _)
          (norm_add_le (projectedLongResidual r q b X a β) (U a β)) 2
        have h₁ := pow_le_pow_left₀ (norm_nonneg _) (hU a ha β hβ) 2
        rw [mul_pow, mul_pow, Real.sq_sqrt hX0] at h₁
        change ‖U a β‖ ^ 2 ≤ c at h₁
        nlinarith [sq_nonneg (‖projectedLongResidual r q b X a β‖ - ‖U a β‖)]
      _ = _ := by
        rw [intervalIntegral.integral_add ((hProjInt a ha).const_mul (2 : ℝ))
          intervalIntegrable_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul]
        ring
  have hcard : ((coprimeClasses q).card : ℝ) ≤ q := by
    rw [card_coprimeClasses]
    exact_mod_cast Nat.totient_le q
  calc
    _ ≤ ∑ a ∈ coprimeClasses q,
        (2 * (∫ β in (-t)..t, ‖projectedLongResidual r q b X a β‖ ^ 2) + 4 * c * t) :=
      Finset.sum_le_sum hbound
    _ = 2 * (∑ a ∈ coprimeClasses q,
          ∫ β in (-t)..t, ‖projectedLongResidual r q b X a β‖ ^ 2) +
        ((coprimeClasses q).card : ℝ) * (4 * c * t) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (inp.longConstant * (q : ℝ) * X * (Real.log X) ^ 2 * t) +
        (q : ℝ) * (4 * c * t) :=
      add_le_add (mul_le_mul_of_nonneg_left hZ (by norm_num))
        (mul_le_mul_of_nonneg_right hcard (by dsimp [c]; positivity))
    _ = _ := by dsimp [c]; ring

private theorem short_farey_factor_le {r q K : ℕ} {M β D : ℝ}
    (hr : 0 < r) (hq : 0 < q) (hM : 0 < M) (hD : 1 ≤ D)
    (hK : K = ⌊Real.sqrt (M / (r : ℝ))⌋₊) (hqK : q ≤ K)
    (hβ : |β| ≤ 1 / ((q : ℝ) * (K : ℝ))) :
    (q : ℝ) * (Real.sqrt (1 + (M / (r : ℝ)) * |β|) + D) ^ 2 ≤
      8 * D ^ 2 * Real.sqrt (M / (r : ℝ)) := by
  let m := M / (r : ℝ)
  let s := Real.sqrt m
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hKR : 1 ≤ (K : ℝ) := by exact_mod_cast hq.trans_le hqK
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg m
  have hsq : s ^ 2 = m := Real.sq_sqrt hm
  have hq_s : (q : ℝ) ≤ s := by
    have hqK' : (q : ℝ) ≤ K := by exact_mod_cast hqK
    exact hqK'.trans (hK ▸ Nat.floor_le hs_nonneg)
  have hsu : s ≤ 2 * (K : ℝ) := by
    have hl : s < (K : ℝ) + 1 := hK ▸ Nat.lt_floor_add_one s
    linarith
  have hmu : m ≤ 2 * s * (K : ℝ) := by
    rw [← hsq, pow_two]
    nlinarith [mul_le_mul_of_nonneg_left hsu hs_nonneg]
  have hqKβ : (q : ℝ) * (K : ℝ) * |β| ≤ 1 := by
    have hp : 0 < (q : ℝ) * (K : ℝ) := by positivity
    have h := (le_div_iff₀ hp).mp hβ
    nlinarith only [h]
  have hqmβ : (q : ℝ) * (m * |β|) ≤ 2 * s := by
    calc
      _ ≤ (q : ℝ) * ((2 * s * (K : ℝ)) * |β|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmu (abs_nonneg β)) hqR.le
      _ = (2 * s) * ((q : ℝ) * (K : ℝ) * |β|) := by ring
      _ ≤ (2 * s) * 1 := mul_le_mul_of_nonneg_left hqKβ (by positivity)
      _ = _ := mul_one _
  have hDsq : 1 ≤ D ^ 2 := by nlinarith
  have hpq : (q : ℝ) * D ^ 2 ≤ s * D ^ 2 :=
    mul_le_mul_of_nonneg_right hq_s (sq_nonneg _)
  have hsD : s ≤ s * D ^ 2 := le_mul_of_one_le_right hs_nonneg hDsq
  let u := Real.sqrt (1 + m * |β|)
  have hu : u ^ 2 = 1 + m * |β| := Real.sq_sqrt (by positivity)
  have husq : (u + D) ^ 2 ≤ 2 * (1 + m * |β| + D ^ 2) := by
    nlinarith [sq_nonneg (u - D)]
  change (q : ℝ) * (u + D) ^ 2 ≤ 8 * D ^ 2 * s
  apply (mul_le_mul_of_nonneg_left husq hqR.le).trans
  nlinarith only [hq_s, hqmβ, hpq, hsD]

private theorem short_farey_log_le {r q : ℕ} {M β : ℝ}
    (hr : 0 < r) (hq : 0 < q) (hM : 1 ≤ M) (hd : ((r * q : ℕ) : ℝ) ≤ M)
    (hβ : |β| ≤ 1 / 2) :
    Real.log (2 * ((r * q : ℕ) : ℝ) * M * (1 + M * |β / (r : ℝ)|)) ≤
      3 * Real.log (2 * (r : ℝ) * M) := by
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hM0 : 0 < M := by linarith
  have hβv : |β / (r : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hrR]
    exact (div_le_self (abs_nonneg β) hr1).trans (hβ.trans (by norm_num))
  have hβ' : M * |β / (r : ℝ)| ≤ M := by
    exact mul_le_of_le_one_right hM0.le hβv
  have harg :
      2 * ((r * q : ℕ) : ℝ) * M * (1 + M * |β / (r : ℝ)|) ≤
        (2 * (r : ℝ) * M) ^ 3 := by
    calc
      _ ≤ 2 * M * M * (1 + M) := by
        gcongr
      _ ≤ 2 * M * M * (2 * M) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      _ ≤ _ := by
        have hbase : M ≤ (r : ℝ) * M := le_mul_of_one_le_left hM0.le hr1
        have h := pow_le_pow_left₀ hM0.le hbase 3
        nlinarith only [h, show 0 ≤ M ^ 3 by positivity]
  calc
    _ ≤ Real.log ((2 * (r : ℝ) * M) ^ 3) := by
      apply Real.log_le_log _ harg
      positivity
    _ = _ := by rw [Real.log_pow]; norm_num

/-- The pointwise short residual on a Farey cell. The short character estimate
is invoked only at the genuine physical frequency \(\beta/r\); the arithmetic
correction carries the lower-order nonunit, prime-power, and lattice-pole losses. -/
theorem shortResidual_sup_sq_le {r q a b K : ℕ} {X M β D C C' : ℝ}
    (hr : 0 < r) (hq : 0 < q) [NeZero (r * q)]
    (_ha : Nat.Coprime a q) (hbr : Nat.Coprime b r)
    (hM : 1 ≤ M) (_hMX : M ≤ X)
    (hK : K = ⌊Real.sqrt (M / (r : ℝ))⌋₊) (hK2 : 2 ≤ K) (hqK : q ≤ K)
    (hβ : |β| ≤ 1 / ((q : ℝ) * (K : ℝ)))
    (hD : 1 ≤ D) (hC : 0 ≤ C) (_hC' : 0 ≤ C')
    (w : ℝ → ℝ) (E U : ℂ)
    (hchar : ∀ χ : DirichletCharacter ℂ (r * q),
      ‖characterShortResidual χ w X M (β / (r : ℝ))‖ ≤
        C * Real.sqrt M *
          Real.log (2 * ((r * q : ℕ) : ℝ) * M * (1 + M * |β / (r : ℝ)|)) *
          (Real.sqrt (1 + M * |β / (r : ℝ)|) + D))
    (hE : E = projectedShortResidual r q b w X M a β + U)
    (hU : ‖U‖ ≤ C' * Real.sqrt M * Real.log (2 * (r : ℝ) * M)) :
    ‖E‖ ^ 2 ≤ (144 * C ^ 2 + 2 * C' ^ 2) * D ^ 2 * M * Real.sqrt (M / (r : ℝ)) *
      (Real.log (2 * (r : ℝ) * M)) ^ 2 := by
  let m := M / (r : ℝ)
  let s := Real.sqrt m
  let T := Real.log (2 * (r : ℝ) * M)
  let W := Real.sqrt (1 + m * |β|) + D
  let P := projectedShortResidual r q b w X M a β
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hM0 : 0 < M := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hs : 0 ≤ s := Real.sqrt_nonneg m
  have hs2 : 2 ≤ s := hKR.trans (hK ▸ Nat.floor_le hs)
  have hT : 0 ≤ T := by
    dsimp [T]
    apply Real.log_nonneg
    nlinarith [le_mul_of_one_le_left hM0.le hr1]
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hqR : 0 < (q : ℝ) := by linarith
  have hqKR : (2 : ℝ) ≤ (q : ℝ) * (K : ℝ) :=
    hKR.trans (le_mul_of_one_le_left (by positivity) hq1)
  have hβ' : |β| ≤ 1 / 2 := hβ.trans (one_div_le_one_div_of_le (by norm_num) hqKR)
  have hlog := short_farey_log_le hr hq hM (mul_modulus_le_M hr hq hK hqK hM0.le) hβ'
  have hv : M * |β / (r : ℝ)| = m * |β| := by
    rw [abs_div, abs_of_pos hrR]
    dsimp [m]
    ring
  have hvχ (χ : DirichletCharacter ℂ (r * q)) :
      ‖characterShortResidual χ w X M (β / (r : ℝ))‖ ≤ 3 * C * Real.sqrt M * T * W := by
    calc
      _ ≤ C * Real.sqrt M *
          Real.log (2 * ((r * q : ℕ) : ℝ) * M * (1 + M * |β / (r : ℝ)|)) *
          (Real.sqrt (1 + M * |β / (r : ℝ)|) + D) := hchar χ
      _ ≤ C * Real.sqrt M * (3 * T) * W := by
        conv_lhs => enter [2]; rw [hv]
        apply mul_le_mul_of_nonneg_right _ hW
        exact mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by ring
  have hB : 0 ≤ 3 * C * Real.sqrt M * T * W := by positivity
  have hsum :
      (∑ χ : DirichletCharacter ℂ (r * q), ‖shiftedCharCoeff r q a b χ‖) ≤ Real.sqrt q := by
    have h₁ := charCoeff_l1_le r q a b hr hq hbr
    have hg : 1 ≤ (Nat.gcd r q : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left q hr
    calc
      _ = ∑ χ : DirichletCharacter ℂ (r * q), ‖charCoeff r q a b χ‖ := by
        apply Finset.sum_congr rfl
        intro χ _
        rw [shiftedCharCoeff_eq, norm_mul, norm_e, one_mul]
      _ ≤ _ := h₁.trans (Real.sqrt_le_sqrt (div_le_self hqR.le hg))
  have hP : ‖P‖ ≤ Real.sqrt q * (3 * C * Real.sqrt M * T * W) := by
    simp only [P, projectedShortResidual, norm_mul, norm_e, one_mul]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    refine (Finset.sum_le_sum fun χ _ =>
      mul_le_mul_of_nonneg_left (hvχ χ) (norm_nonneg _)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hsum hB
  have hWq : (q : ℝ) * W ^ 2 ≤ 8 * D ^ 2 * s :=
    short_farey_factor_le hr hq hM0 hD hK hqK hβ
  have hP2 : ‖P‖ ^ 2 ≤ 72 * C ^ 2 * D ^ 2 * M * s * T ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hP 2
    have hapeq : (Real.sqrt q * (3 * C * Real.sqrt M * T * W)) ^ 2 =
        (9 * C ^ 2 * M * T ^ 2) * ((q : ℝ) * W ^ 2) := by
      simp only [mul_pow, Real.sq_sqrt hqR.le, Real.sq_sqrt hM0.le]
      ring
    rw [hapeq] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hWq (by positivity)).trans_eq ?_)
    ring
  have hU2 : ‖U‖ ^ 2 ≤ C' ^ 2 * D ^ 2 * M * s * T ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hU 2
    change ‖U‖ ^ 2 ≤ (C' * Real.sqrt M * T) ^ 2 at h
    simp only [mul_pow, Real.sq_sqrt hM0.le] at h
    refine h.trans ?_
    have hDs : 1 ≤ D ^ 2 * s := by
      exact (show (1 : ℝ) ≤ D ^ 2 by nlinarith).trans
        (le_mul_of_one_le_right (sq_nonneg _) (by linarith))
    calc
      _ ≤ (C' ^ 2 * M * T ^ 2) * (D ^ 2 * s) :=
        le_mul_of_one_le_right (by positivity) hDs
      _ = _ := by ring
  have hE2 : ‖E‖ ^ 2 ≤ 2 * (‖P‖ ^ 2 + ‖U‖ ^ 2) := by
    change E = P + U at hE
    rw [hE]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le P U) 2
    nlinarith [sq_nonneg (‖P‖ - ‖U‖)]
  exact hE2.trans ((mul_le_mul_of_nonneg_left (add_le_add hP2 hU2)
    (by norm_num)).trans_eq (by ring))

end

end FareyGoldbach.APAsymmetricGoldbach

open scoped BigOperators
open MeasureTheory Set

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

set_option maxHeartbeats 1200000

/-- Exponentially damped true-prime Fourier series using the internal
progression coordinate, with a weight on the original integer argument. -/
def dampedWeightedAPPrimeSum (r b : ℕ) (W : ℕ → ℝ) (X α : ℝ) : ℂ :=
  ∑' n : ℕ, if n ≡ b [MOD r] then
    ((primeWeight n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * (W n : ℂ) *
      e ((progressionCoordinate r b n : ℝ) * α) else 0

/-- Exponentially damped von Mangoldt Fourier series restricted to units. -/
def dampedWeightedAPUnitSum (r q b : ℕ) (W : ℕ → ℝ) (X α : ℝ) : ℂ :=
  ∑' n : ℕ, if n ≡ b [MOD r] ∧ Nat.Coprime n (r * q) then
    ((ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * (W n : ℂ) *
      e ((progressionCoordinate r b n : ℝ) * α) else 0

private theorem progression_mode_periodic (r b n : ℕ) (α : ℝ) (j : ℤ) :
    e ((progressionCoordinate r b n : ℝ) * (α + (j : ℝ))) =
      e ((progressionCoordinate r b n : ℝ) * α) := by
  apply e_eq_of_sub_int (k := progressionCoordinate r b n * j)
  push_cast
  ring

/-- Integer translations preserve the damped progression Fourier sum. -/
theorem dampedWeightedAPPrimeSum_periodic (r b : ℕ) (W : ℕ → ℝ) (X α : ℝ) (j : ℤ) :
    dampedWeightedAPPrimeSum r b W X (α + (j : ℝ)) = dampedWeightedAPPrimeSum r b W X α := by
  apply tsum_congr
  intro n
  rw [progression_mode_periodic r b n α j]

private theorem primeWeight_le_vonMangoldt_local (n : ℕ) :
    primeWeight n ≤ ArithmeticFunction.vonMangoldt n := by
  by_cases hp : Nat.Prime n
  · simp [primeWeight, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · exact (by simp [primeWeight, hp] : primeWeight n = 0).le.trans ArithmeticFunction.vonMangoldt_nonneg

private theorem dampedPrimeWeight_abs_summable {X : ℝ} (hX : 0 < X) :
    Summable (fun n : ℕ => ‖((primeWeight n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ)‖) := by
  have h := dampedVonMangoldt_summable hX (fun _ => (1 : ℂ)) (fun _ => by simp)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ h
  intro n
  simp only [mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg (primeWeight_nonneg _) (Real.exp_nonneg _)),
    abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_nonneg _))]
  exact mul_le_mul_of_nonneg_right (primeWeight_le_vonMangoldt_local _) (Real.exp_nonneg _)

private theorem bounded_AP_mask {r b : ℕ} {W : ℕ → ℝ} {α : ℝ}
    (hW : ∀ n, 0 ≤ W n ∧ W n ≤ 1) (s : ℕ → Prop) [DecidablePred s] (n : ℕ) :
    ‖if n ≡ b [MOD r] ∧ s n then
      (W n : ℂ) * e ((progressionCoordinate r b n : ℝ) * α) else 0‖ ≤ 1 := by
  split_ifs
  · rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW n).1]
    exact (hW n).2
  · simp

private theorem compatible_prime_coprime_iff {n b r q : ℕ} (hmod : n ≡ b [MOD r])
    (hbr : Nat.Coprime b r) : Nat.Coprime n (r * q) ↔ Nat.Coprime n q := by
  have hnr : Nat.Coprime n r := (hmod.gcd_eq).trans hbr
  exact ⟨fun h => (Nat.coprime_mul_iff_right.mp h).2,
    fun h => Nat.coprime_mul_iff_right.mpr ⟨hnr, h⟩⟩

/-- The uniform passage to true primes after the unit character expansion.
The nonunit true primes cost at most \(\log q\), while the higher prime powers
cost the damped Chebyshev bound. -/
theorem dampedWeightedAPPrime_sub_unit_le {r q b : ℕ}
    (hq : 0 < q) (hbr : Nat.Coprime b r) {X α : ℝ} (hX : 1 ≤ X)
    (W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n ∧ W n ≤ 1) :
    ‖dampedWeightedAPPrimeSum r b W X α - dampedWeightedAPUnitSum r q b W X α‖ ≤
      Real.log q + dampedPrimePowerConstant * Real.sqrt X := by
  classical
  have hX0 : 0 < X := by linarith
  let z (n : ℕ) : ℂ := if n ≡ b [MOD r] then
    (W n : ℂ) * e ((progressionCoordinate r b n : ℝ) * α) else 0
  let u (n : ℕ) : ℂ := if n ≡ b [MOD r] ∧ Nat.Coprime n (r * q) then
    (W n : ℂ) * e ((progressionCoordinate r b n : ℝ) * α) else 0
  have hz (n : ℕ) : ‖z n‖ ≤ 1 := by
    simpa only [z, and_true] using bounded_AP_mask (r := r) (b := b) (α := α) hW (fun _ => True) n
  have hu (n : ℕ) : ‖u n‖ ≤ 1 := by
    exact bounded_AP_mask hW (fun n => Nat.Coprime n (r * q)) n
  let v (n : ℕ) : ℂ := (Real.exp (-(n : ℝ) / X) : ℂ) * z n
  have hv (n : ℕ) : ‖v n‖ ≤ 1 := by
    dsimp [v]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hE : Real.exp (-(n : ℝ) / X) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hX0.le)
    exact (mul_le_of_le_one_right (Real.exp_nonneg _) (hz n)).trans hE
  obtain ⟨_, hNonunitSummable, hNonunit⟩ := nonunitPrimeMass_le hq v hv
  obtain ⟨hPowerSummable, hPower⟩ := dampedPrimePowerMass_le hX u hu
  let p (n : ℕ) : ℂ :=
    ((primeWeight n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * z n
  let m (n : ℕ) : ℂ :=
    ((ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * u n
  let f (n : ℕ) : ℂ := nonunitPrimeTerm q v n
  let g (n : ℕ) : ℂ :=
    ((primePowerWeight n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * u n
  have hp : Summable p := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (dampedPrimeWeight_abs_summable hX0)
    intro n
    change ‖((primeWeight n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * z n‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hz n)
  have hm : Summable m := (dampedVonMangoldt_summable hX0 u hu).of_norm
  have hxP : dampedWeightedAPPrimeSum r b W X α = ∑' n, p n := by
    apply tsum_congr
    intro n
    simp only [p, z]
    split_ifs <;> ring
  have hxM : dampedWeightedAPUnitSum r q b W X α = ∑' n, m n := by
    apply tsum_congr
    intro n
    simp only [m, u]
    split_ifs <;> ring
  have heq (n : ℕ) : p n - m n = f n - g n := by
    simp only [p, m, f, g, v, z, u, nonunitPrimeTerm, primePowerWeight, Complex.ofReal_mul,
      Complex.ofReal_sub]
    by_cases hmod : n ≡ b [MOD r]
    · have hcop := compatible_prime_coprime_iff hmod hbr (q := q)
      by_cases hn : Nat.Coprime n q
      · rw [ite_eq_left hmod, ite_eq_left ⟨hmod, hcop.mpr hn⟩, ite_eq_left hn]
        ring
      · have hn' : ¬Nat.Coprime n (r * q) := fun h => hn (hcop.mp h)
        rw [ite_eq_left hmod, ite_eq_right (fun h => hn' h.2), ite_eq_right hn]
        ring
    · by_cases hn : Nat.Coprime n q <;> simp [hmod, hn]
  rw [hxP, hxM, ← hp.tsum_sub hm, tsum_congr heq,
    hNonunitSummable.of_norm.tsum_sub hPowerSummable.of_norm]
  exact (norm_sub_le _ _).trans (add_le_add hNonunit hPower)

/-- On the unit part of the long AP series, the translated physical character
sum recovers the full sum, before replacing the principal continuous pole. -/
theorem dampedWeightedAPUnitSum_eq_longCharacters {r q a b : ℕ} (hr : 0 < r) (hq : 0 < q)
    [NeZero (r * q)] {X β : ℝ} (hX : 0 < X) :
    dampedWeightedAPUnitSum r q b (fun _ => 1) X ((a : ℝ) / q + β) =
      e (-β * (b : ℝ) / (r : ℝ)) *
        ∑ χ : DirichletCharacter ℂ (r * q),
          shiftedCharCoeff r q a b χ * longCharacterSum χ X (β / (r : ℝ)) := by
  let W (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / X) : ℝ)
  have hW : Summable (fun n => ‖W n‖) := by
    simpa only [W, mul_one] using dampedVonMangoldt_summable hX (fun _ => (1 : ℂ)) (fun _ => by simp)
  rw [dampedWeightedAPUnitSum]
  simp only [Complex.ofReal_one, mul_one]
  rw [unitProgressionFourier_eq hr hq β W hW]
  congr 1
  apply Finset.sum_congr rfl
  intro χ _
  congr 1
  apply tsum_congr
  intro n
  simp only [characterTerm, W, Complex.ofReal_mul]
  ring

private theorem continuous_longCharacterSum_local {d : ℕ} (χ : DirichletCharacter ℂ d)
    {X : ℝ} (hX : 0 < X) : Continuous (longCharacterSum χ X) := by
  let u (n : ℕ) : ℝ := ‖((ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ)‖
  have hu : Summable u := by
    simpa only [u, mul_one] using dampedVonMangoldt_summable hX (fun _ => (1 : ℂ)) (fun _ => by simp)
  have hcont (n : ℕ) :
      Continuous (fun v : ℝ => characterTerm χ n * (Real.exp (-(n : ℝ) / X) : ℂ) * e (v * n)) :=
    continuous_const.mul (by simpa only [mul_comm] using continuous_e_mul (n : ℝ))
  refine continuous_tsum hcont hu ?_
  intro n v
  simp only [characterTerm, norm_mul, norm_e, mul_one, u, Complex.ofReal_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
      (χ.norm_le_one (n : ZMod d)))
    (norm_nonneg ((Real.exp (-(n : ℝ) / X) : ℝ) : ℂ))

private theorem continuous_longCharacterPole_local {d : ℕ} (χ : DirichletCharacter ℂ d)
    {X : ℝ} (hX : 0 < X) : Continuous (longCharacterPole χ X) := by
  classical
  unfold longCharacterPole
  by_cases hχ : χ = 1
  · simp only [hχ, ↓reduceIte]
    apply continuous_const.div
    · exact continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
    · intro v hDen
      have hre := congrArg Complex.re hDen
      simp [Complex.sub_re, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_inv] at hre
      exact hX.ne' hre
  · simpa [hχ] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))

private theorem continuous_characterLongResidual_local {d : ℕ} (χ : DirichletCharacter ℂ d)
    {X : ℝ} (hX : 0 < X) : Continuous (characterLongResidual χ X) :=
  (continuous_longCharacterSum_local χ hX).sub (continuous_longCharacterPole_local χ hX)

private theorem continuous_projectedLongResidual_local {r q b a : ℕ} [NeZero (r * q)]
    {X : ℝ} (hX : 0 < X) : Continuous (projectedLongResidual r q b X a) := by
  unfold projectedLongResidual
  have hp : Continuous (fun β : ℝ => e (-β * (b : ℝ) / (r : ℝ))) := by
    convert continuous_e_mul (-(b : ℝ) / (r : ℝ)) using 2
    ring
  refine hp.mul ?_
  exact continuous_finsetSum _ (fun χ _ =>
    continuous_const.mul ((continuous_characterLongResidual_local χ hX).comp (by fun_prop)))

/-- Local long variance of the genuine shifted character residual; continuity
and interval integrability follow from absolute damping. -/
theorem longNumeratorVariance_projected_of_damping
    {step : SmoothCutoffStep} {bump : SmoothInteriorBump} (inp : ShortLongAnalyticInputs step bump)
    (hGRH : DirichletGRH) {r q b K : ℕ} {X M t : ℝ}
    (hr : 0 < r) (hq : 0 < q) [NeZero (r * q)] (hb : b < r)
    (hX : 2 ≤ X) (hM : 1 ≤ M) (hMX : M ≤ X)
    (hK : K = ⌊Real.sqrt (M / (r : ℝ))⌋₊) (hqK : q ≤ K)
    (htM : (r : ℝ) / M ≤ t) (ht : t ≤ 1 / 2) :
    (∑ a ∈ coprimeClasses q, ∫ β in (-t)..t, ‖projectedLongResidual r q b X a β‖ ^ 2) ≤
      inp.longConstant * (q : ℝ) * X * (Real.log X) ^ 2 * t := by
  have hX0 : 0 < X := by linarith
  apply longNumeratorVariance_projected_le inp hGRH hr hq hb hX hM hMX hK hqK htM ht
  · intro χ
    exact (((continuous_characterLongResidual_local χ hX0).comp
      (by fun_prop : Continuous fun β : ℝ => β / (r : ℝ))).norm.pow 2).intervalIntegrable _ _
  · intro a _
    exact ((continuous_projectedLongResidual_local (r := r) (q := q) (b := b) (a := a) hX0).norm.pow 2).intervalIntegrable _ _

/-- The continuous exponential pole before the lattice translation. -/
def longPhysicalPole (X v : ℝ) : ℂ :=
  (1 : ℂ) / ((X : ℂ)⁻¹ - 2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))

private theorem principalLongPoleSum_eq {r q a b : ℕ} [NeZero (r * q)] (X v : ℝ) :
    (∑ χ : DirichletCharacter ℂ (r * q),
      shiftedCharCoeff r q a b χ * longCharacterPole χ X v) =
      shiftedCharCoeff r q a b 1 * longPhysicalPole X v := by
  classical
  simp [longCharacterPole, longPhysicalPole, mul_ite, Finset.sum_ite_eq']

/-- The projected long residual is exactly the unit-count Fourier sum minus
the translated continuous pole. -/
theorem projectedLongResidual_eq_unit_sub_pole {r q a b : ℕ}
    (hr : 0 < r) (hq : 0 < q) [NeZero (r * q)]
    {X β : ℝ} (hX : 0 < X) :
    projectedLongResidual r q b X a β =
      dampedWeightedAPUnitSum r q b (fun _ => 1) X ((a : ℝ) / q + β) -
        shiftedCharCoeff r q a b 1 *
          (e (-β * (b : ℝ) / (r : ℝ)) * longPhysicalPole X (β / r)) := by
  rw [dampedWeightedAPUnitSum_eq_longCharacters hr hq hX]
  simp_rw [projectedLongResidual, characterLongResidual, mul_sub, Finset.sum_sub_distrib]
  rw [principalLongPoleSum_eq]
  ring

private theorem norm_shiftedPrincipal_le {r q a b : ℕ} (hr : 0 < r) (hq : 0 < q)
    [NeZero (r * q)] (hb : b < r) (ha : Nat.Coprime a q) (hbr : Nat.Coprime b r) :
    ‖shiftedCharCoeff r q a b 1‖ ≤ 1 / (r.totient : ℝ) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hφr : (0 : ℝ) < r.totient := by exact_mod_cast (Nat.totient_pos.mpr hr)
  have hφq : (1 : ℝ) ≤ q.totient := by exact_mod_cast (Nat.totient_pos.mpr hq)
  have hφq0 : (0 : ℝ) < q.totient := by linarith
  have hc := congrArg norm (principalCoeff_cases hr hq hb ha hbr)
  rw [norm_mul, Complex.norm_natCast] at hc
  by_cases hqr : Nat.Coprime q r
  · rw [ite_eq_left hqr, norm_mul, norm_div, norm_mul, norm_div,
      Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast, norm_e, mul_one] at hc
    have hμ : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
    have h := (div_le_self (mul_nonneg (div_nonneg hrR.le hφr.le) (norm_nonneg _)) hφq).trans
      (mul_le_of_le_one_right (div_nonneg hrR.le hφr.le) hμ)
    apply (mul_le_mul_iff_right₀ hrR).mp
    rw [hc]
    simpa only [mul_one_div] using h
  · rw [ite_eq_right hqr, norm_zero] at hc
    have hzero : ‖shiftedCharCoeff r q a b 1‖ = 0 := (mul_eq_zero.mp hc).resolve_left hrR.ne'
    rw [hzero]
    positivity

/-- Absolute damping gives continuity of the weighted true-prime AP Fourier sum. -/
theorem continuous_dampedWeightedAPPrimeSum (r b : ℕ) (W : ℕ → ℝ)
    {X : ℝ} (hX : 0 < X) (hW : ∀ n, 0 ≤ W n ∧ W n ≤ 1) :
    Continuous (dampedWeightedAPPrimeSum r b W X) := by
  classical
  have hcont (n : ℕ) :
      Continuous (fun α : ℝ => if n ≡ b [MOD r] then
        ((primeWeight n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * (W n : ℂ) *
          e ((progressionCoordinate r b n : ℝ) * α) else 0) := by
    by_cases h : n ≡ b [MOD r]
    · simp only [h, ↓reduceIte]
      exact continuous_const.mul (continuous_e_mul _)
    · simp [h, continuous_const]
  refine continuous_tsum hcont (dampedPrimeWeight_abs_summable hX) ?_
  intro n α
  by_cases h : n ≡ b [MOD r]
  · simp only [h, ↓reduceIte, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (hW n).1]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hW n).2
  · simp [h]

private theorem log_two_half_le_local : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (1 / 2 : ℝ) by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at h
  linarith

private theorem dampedPrimePowerConstant_nonneg_local : 0 ≤ dampedPrimePowerConstant := by
  unfold dampedPrimePowerConstant primePowerChebyshevConstant
  apply div_nonneg
  · have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    positivity
  · rw [Real.exp_neg]
    have hsmall : 2 * (Real.exp 1)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact Real.exp_one_gt_two.le
    linarith

/-- For the actual true-prime long Fourier sum and a lattice pole satisfying
the elementary quadrature estimate, derive the reduced-numerator variance
with a uniform, explicit constant. -/
theorem longNumeratorVariance_truePrimes_le
    {step : SmoothCutoffStep} {bump : SmoothInteriorBump} (inp : ShortLongAnalyticInputs step bump)
    (hGRH : DirichletGRH)
    {r q b K : ℕ} {X M t Ck : ℝ}
    (hr : 0 < r) (hq : 0 < q) [NeZero (r * q)] (hb : b < r) (hbr : Nat.Coprime b r)
    (hX : 2 ≤ X) (hM : 1 ≤ M) (hMX : M ≤ X)
    (hK : K = ⌊Real.sqrt (M / (r : ℝ))⌋₊) (hqK : q ≤ K)
    (hrq : ((r * q : ℕ) : ℝ) ≤ M)
    (htM : (r : ℝ) / M ≤ t) (ht : t ≤ 1 / 2)
    (V : ℝ → ℂ) (hVcont : Continuous V) (hCk : 0 ≤ Ck)
    (hV : ∀ β ∈ Icc (-t) t,
      ‖(r : ℂ) * V β - e (-β * (b : ℝ) / (r : ℝ)) * longPhysicalPole X (β / r)‖ ≤
        Ck * (r : ℝ)) :
    let C := 1 + 2 * (dampedPrimePowerConstant + Ck * (2 : ℝ)^16)
    (∑ a ∈ coprimeClasses q, ∫ β in (-t)..t,
      ‖dampedWeightedAPPrimeSum r b (fun _ => 1) X ((a : ℝ) / q + β) -
        (r : ℂ) * shiftedCharCoeff r q a b 1 * V β‖ ^ 2) ≤
      (2 * inp.longConstant + 4 * C ^ 2) * (q : ℝ) * X * (Real.log X) ^ 2 * t := by
  classical
  let C := 1 + 2 * (dampedPrimePowerConstant + Ck * (2 : ℝ)^16)
  let E (a : ℕ) (β : ℝ) : ℂ :=
    dampedWeightedAPPrimeSum r b (fun _ => 1) X ((a : ℝ) / q + β) -
      (r : ℂ) * shiftedCharCoeff r q a b 1 * V β
  let U (a : ℕ) (β : ℝ) : ℂ :=
    (dampedWeightedAPPrimeSum r b (fun _ => 1) X ((a : ℝ) / q + β) -
      dampedWeightedAPUnitSum r q b (fun _ => 1) X ((a : ℝ) / q + β)) -
        shiftedCharCoeff r q a b 1 *
          ((r : ℂ) * V β - e (-β * (b : ℝ) / (r : ℝ)) * longPhysicalPole X (β / r))
  have hX0 : 0 < X := by linarith
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrX : (r : ℝ) ≤ X := by
    rw [Nat.cast_mul] at hrq
    exact ((le_mul_of_one_le_right hrR.le hq1).trans hrq).trans hMX
  have hqX : (q : ℝ) ≤ X := by
    rw [Nat.cast_mul] at hrq
    exact ((le_mul_of_one_le_left hqR.le hr1).trans hrq).trans hMX
  have hlog : (1 / 2 : ℝ) ≤ Real.log X :=
    log_two_half_le_local.trans (Real.log_le_log (by norm_num) hX)
  have hsqrt : 1 ≤ Real.sqrt X := by
    simpa using Real.sqrt_le_sqrt (show 1 ≤ X by linarith)
  have hφ : (r : ℝ) / (r.totient : ℝ) ≤ (2 : ℝ)^16 * Real.sqrt X := by
    apply (div_totient_le_rpow_sixteenth r hr).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)).trans
      (Real.rpow_le_rpow hrR.le hrX (by norm_num))
  have hCp : 0 ≤ dampedPrimePowerConstant := dampedPrimePowerConstant_nonneg_local
  change (∑ a ∈ coprimeClasses q, ∫ β in (-t)..t, ‖E a β‖ ^ 2) ≤ _
  apply longNumeratorVariance_le (C := C) inp hGRH hr hq hb hX hM hMX hK hqK htM ht E U
  · intro a _ β _
    rw [projectedLongResidual_eq_unit_sub_pole hr hq hX0]
    dsimp only [E, U]
    ring
  · intro a ha β hβ
    have ha' : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
    have hnorm := norm_shiftedPrincipal_le hr hq hb ha' hbr
    have hKvar :
        ‖shiftedCharCoeff r q a b 1 * ((r : ℂ) * V β -
          e (-β * (b : ℝ) / (r : ℝ)) * longPhysicalPole X (β / r))‖ ≤
          Ck * (2 : ℝ)^16 * Real.sqrt X := by
      rw [norm_mul]
      calc
        _ ≤ (1 / (r.totient : ℝ)) * (Ck * (r : ℝ)) :=
          mul_le_mul hnorm (hV β hβ) (norm_nonneg _) (by positivity)
        _ = Ck * ((r : ℝ) / (r.totient : ℝ)) := by ring
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left hφ hCk
          rw [← mul_assoc] at h
          exact h
    have hPow := dampedWeightedAPPrime_sub_unit_le hq hbr (show 1 ≤ X by linarith)
      (fun _ => 1) (fun _ => ⟨by norm_num, le_rfl⟩)
      (α := (a : ℝ) / q + β)
    have hlog' : Real.log q ≤ Real.sqrt X * Real.log X :=
      (Real.log_le_log hqR hqX).trans (le_mul_of_one_le_left (by linarith) hsqrt)
    have hprod := mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ 2 * (dampedPrimePowerConstant + Ck * (2 : ℝ)^16) * Real.sqrt X by positivity)
    dsimp only [U]
    apply (norm_sub_le _ _).trans
    apply (add_le_add hPow hKvar).trans
    dsimp [C]
    nlinarith
  · dsimp [C]
    positivity
  · intro χ
    exact (((continuous_characterLongResidual_local χ hX0).comp
      (by fun_prop : Continuous fun β : ℝ => β / (r : ℝ))).norm.pow 2).intervalIntegrable _ _
  · intro a _
    exact ((continuous_projectedLongResidual_local (r := r) (q := q) (b := b) (a := a) hX0).norm.pow 2).intervalIntegrable _ _
  · intro a _
    have h : Continuous (E a) :=
      ((continuous_dampedWeightedAPPrimeSum r b (fun _ => 1) hX0
        (fun _ => ⟨by norm_num, le_rfl⟩)).comp (by fun_prop)).sub
          (continuous_const.mul hVcont)
    exact (h.norm.pow 2).intervalIntegrable _ _

/-- The damped true-prime short Fourier sum with its compact support made explicit. -/
def shortDampedAPPrimeSum (r b : ℕ) (w : ℝ → ℝ) (X M α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊(5 / 4 : ℝ) * M⌋₊,
    if n ≡ b [MOD r] then
      ((primeWeight n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * (w ((n : ℝ) / M) : ℂ) *
        e ((progressionCoordinate r b n : ℝ) * α)
    else 0

/-- The corresponding von Mangoldt short Fourier sum, with only unit arguments. -/
def shortDampedAPUnitSum (r q b : ℕ) (w : ℝ → ℝ) (X M α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊(5 / 4 : ℝ) * M⌋₊,
    if n ≡ b [MOD r] ∧ Nat.Coprime n (r * q) then
      ((ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) *
        (w ((n : ℝ) / M) : ℂ) * e ((progressionCoordinate r b n : ℝ) * α)
    else 0

/-- Integer translations preserve the compact short progression sum. -/
theorem shortDampedAPPrimeSum_periodic (r b : ℕ) (w : ℝ → ℝ) (X M α : ℝ) (j : ℤ) :
    shortDampedAPPrimeSum r b w X M (α + (j : ℝ)) = shortDampedAPPrimeSum r b w X M α := by
  apply Finset.sum_congr rfl
  intro n _
  rw [progression_mode_periodic r b n α j]

/-- The compact true-prime AP Fourier sum is continuous in its frequency. -/
theorem continuous_shortDampedAPPrimeSum (r b : ℕ) (w : ℝ → ℝ) (X M : ℝ) :
    Continuous (shortDampedAPPrimeSum r b w X M) := by
  classical
  unfold shortDampedAPPrimeSum
  apply continuous_finsetSum
  intro n _
  by_cases h : n ≡ b [MOD r]
  · simp only [h, ↓reduceIte]
    exact continuous_const.mul (continuous_e_mul _)
  · simp [h, continuous_const]

/-- The local nonunit and higher-power corrections at the short scale. -/
theorem shortDampedAPPrime_sub_unit_le {r q b : ℕ}
    (hq : 0 < q) (hbr : Nat.Coprime b r) {X M α : ℝ} (hX : 0 < X) (hM : 1 ≤ M)
    (w : ℝ → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    ‖shortDampedAPPrimeSum r b w X M α - shortDampedAPUnitSum r q b w X M α‖ ≤
      Real.log q + 2 * primePowerChebyshevConstant * Real.sqrt M := by
  classical
  let S : Finset ℕ := Finset.Icc 1 ⌊(5 / 4 : ℝ) * M⌋₊
  let W (n : ℕ) := w ((n : ℝ) / M)
  let z (n : ℕ) : ℂ := if n ≡ b [MOD r] then
    (W n : ℂ) * e ((progressionCoordinate r b n : ℝ) * α) else 0
  let u (n : ℕ) : ℂ := if n ≡ b [MOD r] ∧ Nat.Coprime n (r * q) then
    (W n : ℂ) * e ((progressionCoordinate r b n : ℝ) * α) else 0
  have hz (n : ℕ) : ‖z n‖ ≤ 1 := by
    simpa only [z, and_true] using bounded_AP_mask (r := r) (b := b) (α := α)
      (fun k => hw ((k : ℝ) / M)) (fun _ => True) n
  have hu (n : ℕ) : ‖u n‖ ≤ 1 := bounded_AP_mask (fun k => hw ((k : ℝ) / M))
    (fun n => Nat.Coprime n (r * q)) n
  let v (n : ℕ) : ℂ := (Real.exp (-(n : ℝ) / X) : ℂ) * z n
  let vu (n : ℕ) : ℂ := (Real.exp (-(n : ℝ) / X) : ℂ) * u n
  have hV (n : ℕ) (c : ℂ) (hc : ‖c‖ ≤ 1) : ‖(Real.exp (-(n : ℝ) / X) : ℂ) * c‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hex : Real.exp (-(n : ℝ) / X) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hX.le)
    exact (mul_le_of_le_one_right (Real.exp_nonneg _) hc).trans hex
  have hNon := (nonunitPrimeMass_le hq v (fun n => hV n _ (hz n))).1 S
  have hpow := shortPrimePowerMass_le hM vu (fun n => hV n _ (hu n))
  have hS : Finset.Ioc 0 ⌊(5 / 4 : ℝ) * M⌋₊ = S := by
    ext n
    simp only [S, Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [hS] at hpow
  let p (n : ℕ) : ℂ :=
    ((primeWeight n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * z n
  let m (n : ℕ) : ℂ :=
    ((ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * u n
  let f (n : ℕ) : ℂ := nonunitPrimeTerm q v n
  let g (n : ℕ) : ℂ := (primePowerWeight n : ℂ) * vu n
  have hxP : shortDampedAPPrimeSum r b w X M α = ∑ n ∈ S, p n := by
    apply Finset.sum_congr rfl
    intro n _
    simp only [p, z, W]
    split_ifs <;> ring
  have hxM : shortDampedAPUnitSum r q b w X M α = ∑ n ∈ S, m n := by
    apply Finset.sum_congr rfl
    intro n _
    simp only [m, u, W]
    split_ifs <;> ring
  have heq (n : ℕ) : p n - m n = f n - g n := by
    simp only [p, m, f, g, v, vu, z, u, nonunitPrimeTerm, primePowerWeight,
      Complex.ofReal_mul, Complex.ofReal_sub]
    by_cases hmod : n ≡ b [MOD r]
    · have hcop := compatible_prime_coprime_iff hmod hbr (q := q)
      by_cases hn : Nat.Coprime n q
      · rw [ite_eq_left hmod, ite_eq_left ⟨hmod, hcop.mpr hn⟩, ite_eq_left hn]
        ring
      · have hn' : ¬Nat.Coprime n (r * q) := fun h => hn (hcop.mp h)
        rw [ite_eq_left hmod, ite_eq_right (fun h => hn' h.2), ite_eq_right hn]
        ring
    · by_cases hn : Nat.Coprime n q <;> simp [hmod, hn]
  rw [hxP, hxM, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl (fun n _ => heq n), Finset.sum_sub_distrib]
  exact (norm_sub_le _ _).trans (add_le_add hNon hpow)

/-- Identify the compact unit Fourier sum with the finite character combination. -/
theorem shortDampedAPUnitSum_eq_shortCharacters {r q a b : ℕ} (hr : 0 < r) (hq : 0 < q)
    [NeZero (r * q)] (w : ℝ → ℝ) (X M β : ℝ) :
    shortDampedAPUnitSum r q b w X M ((a : ℝ) / q + β) =
      e (-β * (b : ℝ) / (r : ℝ)) *
        ∑ χ : DirichletCharacter ℂ (r * q),
          shiftedCharCoeff r q a b χ * shortCharacterSum χ w X M (β / (r : ℝ)) := by
  classical
  simp only [shortDampedAPUnitSum, shortCharacterSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  let l : ℂ := (ArithmeticFunction.vonMangoldt n : ℝ)
  let d : ℂ := Real.exp (-(n : ℝ) / X)
  let wₙ : ℂ := w ((n : ℝ) / M)
  let P := e ((β / (r : ℝ)) * n)
  let U := e (-β * (b : ℝ) / (r : ℝ))
  have hsum :
      (∑ χ : DirichletCharacter ℂ (r * q),
        U * (shiftedCharCoeff r q a b χ *
          (characterTerm χ n * wₙ * d * P))) =
      U * (l * wₙ * d * P) *
        ∑ χ : DirichletCharacter ℂ (r * q), shiftedCharCoeff r q a b χ * χ (n : ZMod (r * q)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    simp only [characterTerm, l]
    ring
  change _ = ∑ χ : DirichletCharacter ℂ (r * q), U * (shiftedCharCoeff r q a b χ *
    (characterTerm χ n * wₙ * d * P))
  rw [hsum, shiftedCharExpansion_nat hr hq]
  split_ifs with hn
  · rw [latticeProgressionPhase_eq hr hq hn.1, Complex.ofReal_mul]
    dsimp only [l, wₙ, d, U, P]
    ring
  · simp

/-- The short continuous pole at the physical frequency. -/
def shortPhysicalPole (w : ℝ → ℝ) (X M v : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..(5 / 4 : ℝ) * M, (w (x / M) : ℂ) *
    (Real.exp (-x / X) : ℂ) * e (v * x)

private theorem principalShortPoleSum_eq {r q a b : ℕ} [NeZero (r * q)]
    (w : ℝ → ℝ) (X M v : ℝ) :
    (∑ χ : DirichletCharacter ℂ (r * q),
      shiftedCharCoeff r q a b χ * shortCharacterPole χ w X M v) =
      shiftedCharCoeff r q a b 1 * shortPhysicalPole w X M v := by
  classical
  simp [shortCharacterPole, shortPhysicalPole, mul_ite, Finset.sum_ite_eq']

/-- The projected short character residual is the exact unit short Fourier
sum after subtraction of the translated continuous pole. -/
theorem projectedShortResidual_eq_unit_sub_pole {r q a b : ℕ}
    (hr : 0 < r) (hq : 0 < q) [NeZero (r * q)]
    (w : ℝ → ℝ) (X M β : ℝ) :
    projectedShortResidual r q b w X M a β =
      shortDampedAPUnitSum r q b w X M ((a : ℝ) / q + β) -
        shiftedCharCoeff r q a b 1 *
          (e (-β * (b : ℝ) / (r : ℝ)) * shortPhysicalPole w X M (β / r)) := by
  rw [shortDampedAPUnitSum_eq_shortCharacters hr hq w X M β]
  simp_rw [projectedShortResidual, characterShortResidual, mul_sub, Finset.sum_sub_distrib]
  rw [principalShortPoleSum_eq]
  ring

/-- The pointwise residual for the genuine compact short true-prime Fourier
sum and a lattice pole satisfying the elementary quadrature estimate. -/
theorem shortResidual_truePrimes_le {r q a b K : ℕ} {X M β D C Ck : ℝ}
    (hr : 0 < r) (hq : 0 < q) [NeZero (r * q)]
    (hb : b < r) (ha : Nat.Coprime a q) (hbr : Nat.Coprime b r)
    (hM : 1 ≤ M) (hMX : M ≤ X)
    (hK : K = ⌊Real.sqrt (M / (r : ℝ))⌋₊) (hK2 : 2 ≤ K) (hqK : q ≤ K)
    (hrq : ((r * q : ℕ) : ℝ) ≤ M)
    (hβ : |β| ≤ 1 / ((q : ℝ) * (K : ℝ)))
    (hD : 1 ≤ D) (hC : 0 ≤ C) (hCk : 0 ≤ Ck)
    (w : ℝ → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) (V : ℂ)
    (hV : ‖(r : ℂ) * V - e (-β * (b : ℝ) / (r : ℝ)) * shortPhysicalPole w X M (β / r)‖ ≤
      Ck * (r : ℝ))
    (hchar : ∀ χ : DirichletCharacter ℂ (r * q),
      ‖characterShortResidual χ w X M (β / (r : ℝ))‖ ≤
        C * Real.sqrt M *
          Real.log (2 * ((r * q : ℕ) : ℝ) * M * (1 + M * |β / (r : ℝ)|)) *
          (Real.sqrt (1 + M * |β / (r : ℝ)|) + D)) :
    let C' := 1 + 2 * (2 * primePowerChebyshevConstant + Ck * (2 : ℝ)^16)
    ‖shortDampedAPPrimeSum r b w X M ((a : ℝ) / q + β) -
      (r : ℂ) * shiftedCharCoeff r q a b 1 * V‖ ^ 2 ≤
      (144 * C ^ 2 + 2 * C' ^ 2) * D ^ 2 * M * Real.sqrt (M / (r : ℝ)) *
        (Real.log (2 * (r : ℝ) * M)) ^ 2 := by
  let C' := 1 + 2 * (2 * primePowerChebyshevConstant + Ck * (2 : ℝ)^16)
  let S := shortDampedAPPrimeSum r b w X M ((a : ℝ) / q + β)
  let A := shortDampedAPUnitSum r q b w X M ((a : ℝ) / q + β)
  let κ := shiftedCharCoeff r q a b 1
  let Pc := e (-β * (b : ℝ) / (r : ℝ)) * shortPhysicalPole w X M (β / r)
  let U := S - A - κ * ((r : ℂ) * V - Pc)
  have hX0 : 0 < X := by linarith
  have hM0 : 0 < M := by linarith
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrM : (r : ℝ) ≤ M := by
    rw [Nat.cast_mul] at hrq
    exact (le_mul_of_one_le_right hrR.le hq1).trans hrq
  have hqM : (q : ℝ) ≤ M := by
    rw [Nat.cast_mul] at hrq
    exact (le_mul_of_one_le_left hqR.le hr1).trans hrq
  have hTarg : 2 ≤ 2 * (r : ℝ) * M := by
    nlinarith [le_mul_of_one_le_left hM0.le hr1]
  have hT : (1 / 2 : ℝ) ≤ Real.log (2 * (r : ℝ) * M) :=
    log_two_half_le_local.trans (Real.log_le_log (by norm_num) hTarg)
  have hsqrt : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM
  have hφ : (r : ℝ) / (r.totient : ℝ) ≤ (2 : ℝ)^16 * Real.sqrt M := by
    apply (div_totient_le_rpow_sixteenth r hr).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)).trans
      (Real.rpow_le_rpow hrR.le hrM (by norm_num))
  have hCp : 0 ≤ primePowerChebyshevConstant := by
    unfold primePowerChebyshevConstant
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    positivity
  change ‖S - (r : ℂ) * κ * V‖ ^ 2 ≤ _
  apply shortResidual_sup_sq_le hr hq ha hbr hM hMX hK hK2 hqK hβ hD hC
    (show 0 ≤ C' by dsimp [C']; positivity) w _ U hchar
  · rw [projectedShortResidual_eq_unit_sub_pole hr hq w X M β]
    dsimp only [S, A, κ, Pc, U]
    ring
  · have hKvar : ‖κ * ((r : ℂ) * V - Pc)‖ ≤ Ck * (2 : ℝ)^16 * Real.sqrt M := by
      rw [norm_mul]
      calc
        _ ≤ (1 / (r.totient : ℝ)) * (Ck * (r : ℝ)) :=
          mul_le_mul (norm_shiftedPrincipal_le hr hq hb ha hbr) hV (norm_nonneg _) (by positivity)
        _ = Ck * ((r : ℝ) / (r.totient : ℝ)) := by ring
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left hφ hCk
          rw [← mul_assoc] at h
          exact h
    have hPow := shortDampedAPPrime_sub_unit_le hq hbr hX0 hM w hw
      (α := (a : ℝ) / q + β)
    have harg : (q : ℝ) ≤ 2 * (r : ℝ) * M :=
      hqM.trans (by nlinarith [le_mul_of_one_le_left hM0.le hr1])
    have hlog' : Real.log q ≤ Real.sqrt M * Real.log (2 * (r : ℝ) * M) :=
      (Real.log_le_log hqR harg).trans (le_mul_of_one_le_left (by linarith) hsqrt)
    have hprod := mul_le_mul_of_nonneg_left hT
      (show 0 ≤ 2 * (2 * primePowerChebyshevConstant + Ck * (2 : ℝ)^16) * Real.sqrt M by positivity)
    dsimp only [U]
    apply (norm_sub_le _ _).trans
    apply (add_le_add hPow hKvar).trans
    dsimp [C']
    nlinarith

end

end FareyGoldbach.APAsymmetricGoldbach

open scoped BigOperators
open MeasureTheory Set

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

/-- The continuous and weighted-AP Fourier assemblies use the same long sum. -/
theorem dampedWeightedAPPrimeSum_eq_weightedProgression (r b : ℕ) (W : ℕ → ℝ) (X α : ℝ) :
    dampedWeightedAPPrimeSum r b W X α =
      weightedProgression r b X (fun n => primeWeight n * W n) α := by
  classical
  unfold dampedWeightedAPPrimeSum weightedProgression weightedProgressionTerm
  apply tsum_congr
  intro n
  by_cases h0 : n = 0
  · subst n
    simp [primeWeight]
  · have hn : 0 < n := by omega
    by_cases hb : n ≡ b [MOD r]
    · rw [ite_eq_left hb, ite_eq_left ⟨hn, hb⟩]
      push_cast
      ring_nf
    · rw [ite_eq_right hb, ite_eq_right (fun h => hb h.2), zero_mul]

/-- A compact profile makes the short series equal to its supported finite sum. -/
theorem shortDampedAPPrimeSum_eq_weightedProgression (r b : ℕ) (w : ℝ → ℝ) {M X : ℝ}
    (hM : 0 < M) (hw : ∀ y : ℝ, 5 / 4 < y → w y = 0) (α : ℝ) :
    shortDampedAPPrimeSum r b w X M α =
      weightedProgression r b X (fun n => primeWeight n * w ((n : ℝ) / M)) α := by
  classical
  rw [← dampedWeightedAPPrimeSum_eq_weightedProgression]
  unfold shortDampedAPPrimeSum dampedWeightedAPPrimeSum
  symm
  apply tsum_eq_sum
  intro n hn
  by_cases hz : n = 0
  · subst n
    simp [primeWeight]
  · have hcap : ⌊(5 / 4 : ℝ) * M⌋₊ < n := by
      by_contra! h
      exact hn (Finset.mem_Icc.mpr ⟨by omega, h⟩)
    have h₁ : (5 / 4 : ℝ) * M < n := by
      exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Nat.succ_le_of_lt hcap))
    have hw' := hw ((n : ℝ) / M) ((lt_div_iff₀ hM).mpr h₁)
    simp [hw']

/-- The principal character term is exactly the route-k Farey pole coefficient. -/
theorem modelCoeff_eq_shiftedPrincipal {r b : ℕ} (c : RatCenter) (hr : 0 < r)
    (hb : b < r) (hbr : Nat.Coprime b r) [NeZero (r * c.q)] :
    modelCoeff r b c = (r : ℂ) * shiftedCharCoeff r c.q c.a b 1 := by
  classical
  rw [principalCoeff_cases hr c.q_pos hb c.coprime hbr, modelCoeff]
  by_cases h : Nat.Coprime c.q r
  · simp only [Complex.ofReal_div, Complex.ofReal_natCast]
    ring_nf
  · simp [h]

/-- A Farey coefficient written without a dependent proof that its numerator is reduced. -/
def numeratorModelCoeff (r b q a : ℕ) : ℂ :=
  if Nat.Coprime q r then
    e (-((a : ℝ) * (rInv r q : ℝ) * (b : ℝ) / (q : ℝ))) *
      (((r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) *
      ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ))
  else 0

theorem numeratorModelCoeff_eq_modelCoeff (r b : ℕ) (c : RatCenter) :
    numeratorModelCoeff r b c.q c.a = modelCoeff r b c := rfl

/-- The reduced-numerator coefficient is the shifted principal coefficient
times the lattice spacing, including the non-coprime zero case. -/
theorem numeratorModelCoeff_eq_shiftedPrincipal {r q a b : ℕ} (hr : 0 < r) (hq : 0 < q)
    [NeZero (r * q)] (hb : b < r) (ha : Nat.Coprime a q) (hbr : Nat.Coprime b r) :
    numeratorModelCoeff r b q a = (r : ℂ) * shiftedCharCoeff r q a b 1 := by
  classical
  rw [principalCoeff_cases hr hq hb ha hbr, numeratorModelCoeff]
  by_cases h : Nat.Coprime q r
  · simp only [Complex.ofReal_div, Complex.ofReal_natCast]
    ring_nf
  · simp [h]

/-- The true-prime long variance in the weighted progression notation used
by the Fourier coefficient assembly. -/
theorem longNumeratorVariance_weightedModel_le
    {step : SmoothCutoffStep} {bump : SmoothInteriorBump} (inp : ShortLongAnalyticInputs step bump)
    (hGRH : DirichletGRH)
    {r q b K : ℕ} {X M t Ck : ℝ}
    (hr : 0 < r) (hq : 0 < q) [NeZero (r * q)] (hb : b < r) (hbr : Nat.Coprime b r)
    (hX : 2 ≤ X) (hM : 1 ≤ M) (hMX : M ≤ X)
    (hK : K = ⌊Real.sqrt (M / (r : ℝ))⌋₊) (hqK : q ≤ K)
    (hrq : ((r * q : ℕ) : ℝ) ≤ M)
    (htM : (r : ℝ) / M ≤ t) (ht : t ≤ 1 / 2)
    (V : ℝ → ℂ) (hVcont : Continuous V) (hCk : 0 ≤ Ck)
    (hV : ∀ β ∈ Icc (-t) t,
      ‖(r : ℂ) * V β - e (-β * (b : ℝ) / (r : ℝ)) * longPhysicalPole X (β / r)‖ ≤
        Ck * (r : ℝ)) :
    let C := 1 + 2 * (dampedPrimePowerConstant + Ck * (2 : ℝ)^16)
    (∑ a ∈ coprimeClasses q, ∫ β in (-t)..t,
      ‖weightedProgression r b X primeWeight ((a : ℝ) / q + β) -
        numeratorModelCoeff r b q a * V β‖ ^ 2) ≤
      (2 * inp.longConstant + 4 * C ^ 2) * (q : ℝ) * X * (Real.log X) ^ 2 * t := by
  have h := longNumeratorVariance_truePrimes_le inp hGRH hr hq hb hbr hX hM hMX hK hqK
    hrq htM ht V hVcont hCk hV
  refine le_trans ?_ h
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
  rw [numeratorModelCoeff_eq_shiftedPrincipal hr hq hb ha' hbr]
  simp only [dampedWeightedAPPrimeSum_eq_weightedProgression, mul_one]

/-- The true-prime short supremum for the actual compact weighted progression
used by the Fourier coefficient computation and for the route-k Farey model. -/
theorem shortResidual_weightedModel_le {r b K : ℕ} (c : RatCenter)
    {X M β D C Ck : ℝ} (hr : 0 < r) [NeZero (r * c.q)]
    (hb : b < r) (hbr : Nat.Coprime b r) (hM : 1 ≤ M) (hMX : M ≤ X)
    (hK : K = ⌊Real.sqrt (M / (r : ℝ))⌋₊) (hK2 : 2 ≤ K) (hqK : c.q ≤ K)
    (hrq : ((r * c.q : ℕ) : ℝ) ≤ M)
    (hβ : |β| ≤ 1 / ((c.q : ℝ) * (K : ℝ)))
    (hD : 1 ≤ D) (hC : 0 ≤ C) (hCk : 0 ≤ Ck)
    (w : ℝ → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (hw_support : ∀ y : ℝ, 5 / 4 < y → w y = 0) (V : ℂ)
    (hV : ‖(r : ℂ) * V - e (-β * (b : ℝ) / (r : ℝ)) * shortPhysicalPole w X M (β / r)‖ ≤
      Ck * (r : ℝ))
    (hchar : ∀ χ : DirichletCharacter ℂ (r * c.q),
      ‖characterShortResidual χ w X M (β / (r : ℝ))‖ ≤
        C * Real.sqrt M *
          Real.log (2 * ((r * c.q : ℕ) : ℝ) * M * (1 + M * |β / (r : ℝ)|)) *
          (Real.sqrt (1 + M * |β / (r : ℝ)|) + D)) :
    let C' := 1 + 2 * (2 * primePowerChebyshevConstant + Ck * (2 : ℝ)^16)
    ‖weightedProgression r b X (fun n => primeWeight n * w ((n : ℝ) / M)) (c.val + β) -
      modelCoeff r b c * V‖ ^ 2 ≤
      (144 * C ^ 2 + 2 * C' ^ 2) * D ^ 2 * M * Real.sqrt (M / (r : ℝ)) *
        (Real.log (2 * (r : ℝ) * M)) ^ 2 := by
  rw [← shortDampedAPPrimeSum_eq_weightedProgression r b w (by linarith) hw_support,
    modelCoeff_eq_shiftedPrincipal c hr hb hbr]
  exact shortResidual_truePrimes_le hr c.q_pos hb c.coprime hbr hM hMX hK hK2 hqK
    hrq hβ hD hC hCk w hw V hV hchar

end

end FareyGoldbach.APAsymmetricGoldbach

open Filter Set MeasureTheory
open scoped Topology BigOperators Interval

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

/-- Least positive site of the progression for a canonical residue. -/
def positiveProgressionRep (r b : ℕ) : ℕ := if b = 0 then r else b

/-- First integer frequency coordinate corresponding to a positive site. -/
def positiveProgressionShift (b : ℕ) : ℕ := if b = 0 then 1 else 0

private theorem positiveProgressionRep_eq (r b : ℕ) :
    positiveProgressionRep r b = r * positiveProgressionShift b + b := by
  by_cases h : b = 0 <;> simp [positiveProgressionRep, positiveProgressionShift, h]

private theorem positiveProgressionRep_pos {r : ℕ} (hr : 0 < r) (b : ℕ) :
    0 < positiveProgressionRep r b := by
  by_cases h : b = 0 <;> simp [positiveProgressionRep, h, hr, Nat.pos_iff_ne_zero]

private theorem positiveProgressionRep_le {r b : ℕ} (hb : b < r) :
    positiveProgressionRep r b ≤ r := by
  by_cases h : b = 0 <;> simp [positiveProgressionRep, h, hb.le]

/-- Reindex the positive progression by its increasing lattice enumeration.
For residue `0`, the first positive site is `r` and the Fourier coordinate
has initial phase `e β`. -/
theorem weightedProgression_eq_latticeKernel {r b : ℕ} (hr : 0 < r) (hb : b < r)
    (X β : ℝ) (w : ℝ → ℝ) :
    weightedProgression r b X (fun n => w (n : ℝ)) β =
      e ((positiveProgressionShift b : ℝ) * β) *
        latticeKernel (fun x => ((w x * Real.exp (-x/X) : ℝ) : ℂ))
          (positiveProgressionRep r b : ℝ) (r : ℝ) β := by
  let a := positiveProgressionRep r b
  let s := positiveProgressionShift b
  let g (k : ℕ) := a + r*k
  let W (n : ℕ) := weightedProgressionTerm r b X (fun n => w (n : ℝ)) n *
    e ((progressionCoordinate r b n : ℝ) * β)
  have ha : 0 < a := positiveProgressionRep_pos hr b
  have has : a = r*s+b := positiveProgressionRep_eq r b
  have hgpos (k : ℕ) : 0 < g k := by dsimp [g]; omega
  have hgmod (k : ℕ) : g k ≡ b [MOD r] := by
    change (a + r*k) % r = b % r
    simp [has, Nat.add_mod]
  have hginj : Function.Injective g := by
    intro j k h
    have hh : r*j = r*k := by simpa [g] using h
    exact mul_left_cancel₀ hr.ne' hh
  have hcover {n : ℕ} (hn : 0 < n) (hmod : n ≡ b [MOD r]) : n ∈ Set.range g := by
    have hN : b + r*(n/r) = n := by
      have hh : n % r = b := (show n % r = b % r from hmod).trans (Nat.mod_eq_of_lt hb)
      simpa only [hh] using Nat.mod_add_div n r
    by_cases h : b = 0
    · have hq : 0 < n/r := by
        by_contra! hq
        have hz : n/r = 0 := Nat.eq_zero_of_le_zero hq
        rw [hz, h, mul_zero, zero_add] at hN
        omega
      use n/r-1
      have he : n/r-1+1 = n/r := by omega
      calc
        g (n/r-1) = r*(n/r-1+1) := by simp [g, a, positiveProgressionRep, h, Nat.mul_add, add_comm]
        _ = n := by simpa [h, he] using hN
    · use n/r
      simpa [g, a, positiveProgressionRep, h] using hN
  have hsupport : Function.support W ⊆ Set.range g := by
    intro n hn
    by_cases h : 0 < n ∧ n ≡ b [MOD r]
    · exact hcover h.1 h.2
    · exact False.elim ((Function.mem_support.mp hn) (by simp [W, weightedProgressionTerm, h]))
  have hcoord (k : ℕ) : progressionCoordinate r b (g k) = (k : ℤ) + (s : ℤ) := by
    unfold progressionCoordinate
    have he : (g k : ℤ) - b = ((k : ℤ) + (s : ℤ)) * (r : ℤ) := by
      have hh : (a : ℤ) = (r : ℤ)*(s : ℤ)+(b : ℤ) := by exact_mod_cast has
      simp [g, hh]
      ring
    rw [he, Int.mul_ediv_cancel _ (by exact_mod_cast hr.ne')]
  change (∑' n, W n) = _
  rw [← hginj.tsum_eq hsupport, latticeKernel, ← tsum_mul_left]
  apply tsum_congr
  intro k
  have hphase : e ((progressionCoordinate r b (g k) : ℝ) * β) =
      e ((s : ℝ)*β) * e ((k:ℝ)*β) := by
    rw [hcoord, ← e_add]
    congr 1
    push_cast
    ring
  have hmem : 0 < g k ∧ g k ≡ b [MOD r] := ⟨hgpos k, hgmod k⟩
  have hterm : weightedProgressionTerm r b X (fun n => w (n : ℝ)) (g k) =
      ((w ((a:ℝ)+(r:ℝ)*(k:ℝ)) * Real.exp (-((a:ℝ)+(r:ℝ)*(k:ℝ))/X) : ℝ) : ℂ) := by
    rw [weightedProgressionTerm, ite_eq_left hmem]
    simp only [g, Nat.cast_add, Nat.cast_mul]
    rw [mul_comm]
  simp only [W, hterm, hphase, a, s]
  ring

private theorem weightedProgression_kernel_norms {r b : ℕ} (hr : 0 < r) (hb : b < r)
    (X β : ℝ) (w : ℝ → ℝ) :
    let W := fun x => ((w x * Real.exp (-x/X) : ℝ) : ℂ)
    let a := (positiveProgressionRep r b : ℝ)
    ‖weightedProgression r b X (fun n => w (n : ℝ)) β‖ =
      ‖latticeKernel W a (r:ℝ) β‖ ∧
    ∀ z : ℂ,
      ‖(r:ℂ)*weightedProgression r b X (fun n => w (n : ℝ)) β - e (-β*(b:ℝ)/r)*z‖ =
        ‖(r:ℂ)*latticeKernel W a (r:ℝ) β - e (-β*a/r)*z‖ := by
  dsimp only
  rw [weightedProgression_eq_latticeKernel hr hb]
  constructor
  · simp [norm_e]
  · intro z
    let a := (positiveProgressionRep r b : ℝ)
    let s := (positiveProgressionShift b : ℝ)
    let V := latticeKernel (fun x => ((w x * Real.exp (-x/X) : ℝ) : ℂ)) a (r:ℝ) β
    change ‖(r:ℂ)*(e (s*β)*V)-e (-β*(b:ℝ)/r)*z‖ = ‖(r:ℂ)*V-e (-β*a/r)*z‖
    have ha : a = (r:ℝ)*s+(b:ℝ) := by
      dsimp [a, s]
      exact_mod_cast positiveProgressionRep_eq r b
    have hre : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have he : e (-β*(b:ℝ)/r) = e (s*β)*e (-β*a/r) := by
      rw [← e_add, ha]
      congr 1
      field_simp
      ring
    rw [he, show (r:ℂ)*(e (s*β)*V) - (e (s*β)*e (-β*a/r))*z =
      e (s*β)*((r:ℂ)*V-e (-β*a/r)*z) by ring]
    simp [norm_e]

/-- Long kernel envelopes and the continuum pole comparison in the canonical
integer coordinate. The phase is valid at zero residue as well. -/
theorem weightedProgression_exponential_bounds {r b : ℕ} (hr : 0 < r) (hb : b < r)
    {X β : ℝ} (hX : 0 < X) (hβ : |β| ≤ 1/2) :
    let V := weightedProgression r b X (fun _ => 1) β
    ‖V‖ ≤ X/(r:ℝ)+1 ∧
      4 * |β| * ‖V‖ ≤ 3 ∧
      ‖(r:ℂ)*V-e (-β*(b:ℝ)/r)*
        ((1:ℂ)/((X:ℂ)⁻¹-2*(Real.pi:ℂ)*Complex.I*((β/(r:ℝ):ℝ):ℂ)))‖ ≤ 8*(r:ℝ) := by
  have hR : (0:ℝ) < (r:ℝ) := Nat.cast_pos.mpr hr
  have hA : 0 ≤ (positiveProgressionRep r b : ℝ) := Nat.cast_nonneg _
  have hAR : (positiveProgressionRep r b : ℝ) ≤ (r:ℝ) := Nat.cast_le.mpr (positiveProgressionRep_le hb)
  have H := latticeKernel_exponential_bounds hR hA hAR hβ hX
  obtain ⟨hm, hp⟩ := weightedProgression_kernel_norms hr hb X β (fun _ => 1)
  simp only [one_mul] at hm hp
  refine ⟨?_, ?_, ?_⟩
  · rw [hm]
    exact H.1
  · rw [hm]
    exact H.2.1
  · rw [hp]
    exact H.2.2

/-- Short kernel envelopes and discretization in the canonical coordinate
for either smooth step profile used in the two-sided cutoff. -/
theorem weightedProgression_step_bounds (step : SmoothCutoffStep) {r b : ℕ}
    (hr : 0 < r) (hb : b < r) {a δ X M β : ℝ}
    (hX : 0 < X) (hM : 0 < M) (hδ : 0 < δ) (ha : a ≤ 5/4) (hβ : |β| ≤ 1/2) :
    let w := fun x : ℝ => step.weight ((a-x/M)/δ)
    let W := fun x => ((w x * Real.exp (-x/X) : ℝ) : ℂ)
    let T := (5/4:ℝ)*M
    let V := weightedProgression r b X (fun n => w (n:ℝ)) β
    ‖V‖ ≤ T/(r:ℝ)+2 ∧
      4 * |β| * ‖V‖ ≤ 4 ∧
      ‖(r:ℂ)*V - e (-β*(b:ℝ)/r)*
        (∫ x in (0:ℝ)..T, W x * e (β*x/r))‖ ≤ 11*(r:ℝ) := by
  have hR : (0:ℝ) < (r:ℝ) := Nat.cast_pos.mpr hr
  have hA : 0 ≤ (positiveProgressionRep r b : ℝ) := Nat.cast_nonneg _
  have hAR : (positiveProgressionRep r b : ℝ) ≤ (r:ℝ) := Nat.cast_le.mpr (positiveProgressionRep_le hb)
  have H := latticeKernel_step_bounds step hR hA hAR hβ hX hM hδ ha
  obtain ⟨hm, hp⟩ := weightedProgression_kernel_norms hr hb X β (fun x => step.weight ((a-x/M)/δ))
  refine ⟨?_, ?_, ?_⟩
  · rw [hm]
    exact H.1
  · rw [hm]
    exact H.2.1
  · rw [hp]
    exact H.2.2

/-- The fixed interior bump in the canonical progression coordinate. Its
finite variation controls the error uniformly in `M`. -/
theorem weightedProgression_bump_bounds (bump : SmoothInteriorBump) {r b : ℕ}
    (hr : 0 < r) (hb : b < r) {X M β : ℝ}
    (hX : 0 < X) (hM : 0 < M) (hβ : |β| ≤ 1/2) :
    let w := fun x : ℝ => bump.weight (x/M)
    let W := fun x => ((w x * Real.exp (-x/X) : ℝ) : ℂ)
    let T := (5/4:ℝ)*M
    let B := ∫ x in Ioi (0:ℝ), |deriv bump.weight x|
    let V := weightedProgression r b X (fun n => w (n:ℝ)) β
    ‖V‖ ≤ T/(r:ℝ)+(B+1) ∧
      4 * |β| * ‖V‖ ≤ 3+B ∧
      ‖(r:ℂ)*V - e (-β*(b:ℝ)/r)*
        (∫ x in (0:ℝ)..T, W x * e (β*x/r))‖ ≤ (r:ℝ)*(8+3*B) := by
  have hR : (0:ℝ) < (r:ℝ) := Nat.cast_pos.mpr hr
  have hA : 0 ≤ (positiveProgressionRep r b : ℝ) := Nat.cast_nonneg _
  have hAR : (positiveProgressionRep r b : ℝ) ≤ (r:ℝ) := Nat.cast_le.mpr (positiveProgressionRep_le hb)
  have H := latticeKernel_bump_bounds bump hR hA hAR hβ hX hM
  obtain ⟨hm, hp⟩ := weightedProgression_kernel_norms hr hb X β (fun x => bump.weight (x/M))
  refine ⟨?_, ?_, ?_⟩
  · rw [hm]
    exact H.1
  · rw [hm]
    exact H.2.1
  · rw [hp]
    exact H.2.2

end

end FareyGoldbach.APAsymmetricGoldbach

open MeasureTheory Set
open scoped Interval

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

/-- A common decay constant for the long pole and all three short profiles. -/
def paper8KernelDecayConstant (bump : SmoothInteriorBump) : ℝ :=
  4 + ∫ x in Ioi (0 : ℝ), |deriv bump.weight x|

private theorem paper8KernelVariation_nonneg (bump : SmoothInteriorBump) :
    0 ≤ ∫ x in Ioi (0 : ℝ), |deriv bump.weight x| :=
  integral_nonneg fun x => abs_nonneg (deriv bump.weight x)

theorem one_le_paper8KernelDecayConstant (bump : SmoothInteriorBump) :
    1 ≤ paper8KernelDecayConstant bump := by
  unfold paper8KernelDecayConstant
  linarith [paper8KernelVariation_nonneg bump]

private theorem kernel_decay_of_four_mul_abs_norm_le {β C A : ℝ} {V : ℂ}
    (hβ : β ≠ 0) (hV : 4 * |β| * ‖V‖ ≤ A) (hA : A ≤ 4 * C) :
    ‖V‖ ≤ C / |β| := by
  rw [le_div_iff₀ (abs_pos.mpr hβ)]
  nlinarith [hV.trans hA]

/-- Fourier decay of the actual long lattice kernel, including the zero residue
of the modulus-one progression. -/
theorem weightedProgression_long_kernel_decay (bump : SmoothInteriorBump)
    (P : ReducedPair) {X β : ℝ} (hX : 0 < X) (hβ : β ≠ 0) (hβ' : |β| ≤ 1 / 2) :
    ‖weightedProgression P.r P.b₂ X (fun _ => 1) β‖ ≤ paper8KernelDecayConstant bump / |β| := by
  apply kernel_decay_of_four_mul_abs_norm_le hβ
    (weightedProgression_exponential_bounds P.hr P.hb₂ hX hβ').2.1
  unfold paper8KernelDecayConstant
  linarith [paper8KernelVariation_nonneg bump]

/-- Fourier decay of the actual short kernel with the fixed interior bump. -/
theorem weightedProgression_bump_kernel_decay (bump : SmoothInteriorBump)
    (P : ReducedPair) {X M β : ℝ} (hX : 0 < X) (hM : 0 < M)
    (hβ : β ≠ 0) (hβ' : |β| ≤ 1 / 2) :
    ‖weightedProgression P.r P.b₁ X (fun n => bump.weight ((n : ℝ) / M)) β‖ ≤
      paper8KernelDecayConstant bump / |β| := by
  apply kernel_decay_of_four_mul_abs_norm_le hβ
    (weightedProgression_bump_bounds bump P.hr P.hb₁ hX hM hβ').2.1
  unfold paper8KernelDecayConstant
  linarith [paper8KernelVariation_nonneg bump]

private theorem weightedProgression_step_kernel_decay (step : SmoothCutoffStep)
    (bump : SmoothInteriorBump) (P : ReducedPair) {X M a δ β : ℝ}
    (hX : 0 < X) (hM : 0 < M) (hδ : 0 < δ) (ha : a ≤ 5 / 4)
    (hβ : β ≠ 0) (hβ' : |β| ≤ 1 / 2) :
    ‖weightedProgression P.r P.b₁ X
      (fun n => step.weight ((a - (n : ℝ) / M) / δ)) β‖ ≤
      paper8KernelDecayConstant bump / |β| := by
  apply kernel_decay_of_four_mul_abs_norm_le hβ
    (weightedProgression_step_bounds step P.hr P.hb₁ hX hM hδ ha hβ').2.1
  unfold paper8KernelDecayConstant
  linarith [paper8KernelVariation_nonneg bump]

/-- Fourier decay of the actual lower-bracket short kernel. -/
theorem weightedProgression_lower_kernel_decay (step : SmoothCutoffStep)
    (bump : SmoothInteriorBump) (P : ReducedPair) {X M δ β : ℝ}
    (hX : 0 < X) (hM : 0 < M) (hδ : 0 < δ) (hβ : β ≠ 0) (hβ' : |β| ≤ 1 / 2) :
    ‖weightedProgression P.r P.b₁ X (fun n => lowerBracket step δ ((n : ℝ) / M)) β‖ ≤
      paper8KernelDecayConstant bump / |β| :=
  weightedProgression_step_kernel_decay step bump P hX hM hδ (a := 1) (by norm_num) hβ hβ'

/-- Fourier decay of the actual upper-bracket short kernel. -/
theorem weightedProgression_upper_kernel_decay (step : SmoothCutoffStep)
    (bump : SmoothInteriorBump) (P : ReducedPair) {X M δ β : ℝ}
    (hX : 0 < X) (hM : 0 < M) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (hβ : β ≠ 0) (hβ' : |β| ≤ 1 / 2) :
    ‖weightedProgression P.r P.b₁ X (fun n => upperBracket step δ ((n : ℝ) / M)) β‖ ≤
      paper8KernelDecayConstant bump / |β| :=
  weightedProgression_step_kernel_decay step bump P hX hM hδ (a := 1 + δ) (by linarith) hβ hβ'

end

end FareyGoldbach.APAsymmetricGoldbach

open scoped BigOperators
open MeasureTheory Set

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

/-- Exact reduced-numerator variance with the actual long lattice pole.
The quadrature hypothesis has been discharged, including the residue-zero shift. -/
theorem longNumeratorVariance_actual_le
    {step : SmoothCutoffStep} {bump : SmoothInteriorBump} (inp : ShortLongAnalyticInputs step bump)
    (hGRH : DirichletGRH)
    {r q b K : ℕ} {X M t : ℝ}
    (hr : 0 < r) (hq : 0 < q) [NeZero (r * q)] (hb : b < r) (hbr : Nat.Coprime b r)
    (hX : 2 ≤ X) (hM : 1 ≤ M) (hMX : M ≤ X)
    (hK : K = ⌊Real.sqrt (M / (r : ℝ))⌋₊) (hqK : q ≤ K)
    (hrq : ((r * q : ℕ) : ℝ) ≤ M)
    (htM : (r : ℝ) / M ≤ t) (ht : t ≤ 1 / 2) :
    let C := 1 + 2 * (dampedPrimePowerConstant + 8 * (2 : ℝ)^16)
    (∑ a ∈ coprimeClasses q, ∫ β in (-t)..t,
      ‖weightedProgression r b X primeWeight ((a : ℝ) / q + β) -
        numeratorModelCoeff r b q a * weightedProgression r b X (fun _ => 1) β‖ ^ 2) ≤
      (2 * inp.longConstant + 4 * C ^ 2) * (q : ℝ) * X * (Real.log X) ^ 2 * t := by
  have hX0 : 0 < X := by linarith
  have hV := weightedProgression_continuous (C := 1) (r := r) (b := b) hX0
    (u := fun _ => (1 : ℝ)) (fun n hn => by
      rw [abs_one, one_mul]
      exact_mod_cast (Nat.succ_le_of_lt hn))
  apply longNumeratorVariance_weightedModel_le inp hGRH hr hq hb hbr hX hM hMX hK hqK
    hrq htM ht _ hV (Ck := 8) (by norm_num)
  intro β hβ
  have hβ' : |β| ≤ 1 / 2 := (abs_le.mpr hβ).trans ht
  exact (weightedProgression_exponential_bounds hr hb hX0 hβ').2.2

/-- Choose the upper or lower smooth cutoff with the same analytic width. -/
def stepBracketProfile (step : SmoothCutoffStep) (upper : Bool) (δ : ℝ) : ℝ → ℝ :=
  if upper then upperBracket step δ else lowerBracket step δ

/-- The short true-prime residual for the actual bracket lattice model, with
the stationary-phase and lattice quadrature inputs applied at their proper scales. -/
theorem shortResidual_bracket_actual_le
    {step : SmoothCutoffStep} {bump : SmoothInteriorBump} (inp : ShortLongAnalyticInputs step bump)
    (hGRH : DirichletGRH) (upper : Bool) {r b K : ℕ} (c : RatCenter)
    {X M β δ : ℝ} (hr : 0 < r) [NeZero (r * c.q)]
    (hb : b < r) (hbr : Nat.Coprime b r) (hM : 4 ≤ M) (hMX : M ≤ X)
    (hK : K = ⌊Real.sqrt (M / (r : ℝ))⌋₊) (hK2 : 2 ≤ K) (hqK : c.q ≤ K)
    (hrq : ((r * c.q : ℕ) : ℝ) ≤ M)
    (hβ : |β| ≤ 1 / ((c.q : ℝ) * (K : ℝ)))
    (hδ₁ : 1 / M ≤ δ) (hδ₂ : δ ≤ 1 / 4) :
    let w := stepBracketProfile step upper δ
    let D := 1 + Real.log (1 / δ)
    let C' := 1 + 2 * (2 * primePowerChebyshevConstant + 11 * (2 : ℝ)^16)
    ‖weightedProgression r b X (fun n => primeWeight n * w ((n : ℝ) / M)) (c.val + β) -
      modelCoeff r b c * weightedProgression r b X (fun n => w ((n : ℝ) / M)) β‖ ^ 2 ≤
      (144 * inp.shortConstant ^ 2 + 2 * C' ^ 2) * D ^ 2 * M * Real.sqrt (M / (r : ℝ)) *
        (Real.log (2 * (r : ℝ) * M)) ^ 2 := by
  let w := stepBracketProfile step upper δ
  let a : ℝ := if upper then 1 + δ else 1
  let D := 1 + Real.log (1 / δ)
  have hM0 : 0 < M := by linarith
  have hX0 : 0 < X := hM0.trans_le hMX
  have hδ : 0 < δ := (one_div_pos.mpr hM0).trans_le hδ₁
  have hD : 1 ≤ D := by
    dsimp [D]
    have h₀ : 1 ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by linarith)
    linarith [Real.log_nonneg h₀]
  have hqr : (1 : ℝ) ≤ c.q := by exact_mod_cast c.q_pos
  have hkr : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hrate : (2 : ℝ) ≤ (c.q : ℝ) * (K : ℝ) :=
    hkr.trans (le_mul_of_one_le_left (by positivity) hqr)
  have hβ' : |β| ≤ 1 / 2 := hβ.trans (one_div_le_one_div_of_le (by norm_num) hrate)
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hfreq : |β / (r : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hrR]
    exact (div_le_self (abs_nonneg _) hr1).trans hβ'
  have hw_eq (x : ℝ) : w x = step.weight ((a - x) / δ) := by
    cases upper <;> rfl
  have ha : a ≤ 5 / 4 := by
    cases upper <;> simp [a] <;> linarith
  have hwr (x : ℝ) : 0 ≤ w x ∧ w x ≤ 1 := by
    rw [hw_eq x]
    exact step.range _
  have hws (x : ℝ) (hx : 5 / 4 < x) : w x = 0 := by
    rw [hw_eq x]
    exact step.zero _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  have hV := (weightedProgression_step_bounds step hr hb hX0 hM0 hδ ha hβ').2.2
  have hV' :
      ‖(r : ℂ) * weightedProgression r b X (fun n => w ((n : ℝ) / M)) β -
        e (-β * (b : ℝ) / (r : ℝ)) * shortPhysicalPole w X M (β / r)‖ ≤
        11 * (r : ℝ) := by
    simpa only [hw_eq, shortPhysicalPole, Complex.ofReal_mul,
      show ∀ x : ℝ, β * x / (r : ℝ) = (β / (r : ℝ)) * x from fun x => by ring] using hV
  have hchar (χ : DirichletCharacter ℂ (r * c.q)) :
      ‖characterShortResidual χ w X M (β / (r : ℝ))‖ ≤
        shortCharacterMajorant inp.shortConstant (r * c.q) M δ (β / (r : ℝ)) := by
    cases upper
    · exact inp.lower hGRH _ χ X M δ (β / r) hM hMX hrq hδ₁ hδ₂ hfreq
    · exact inp.upper hGRH _ χ X M δ (β / r) hM hMX hrq hδ₁ hδ₂ hfreq
  exact shortResidual_weightedModel_le c hr hb hbr (by linarith) hMX hK hK2 hqK
    hrq hβ hD inp.shortConstant_pos.le (by norm_num) w hwr hws _ hV' hchar

/-- The fixed interior bump has the same short residual estimate, with an
absolute width and a constant determined by the integral of its variation. -/
theorem shortResidual_bump_actual_le
    {step : SmoothCutoffStep} {bump : SmoothInteriorBump} (inp : ShortLongAnalyticInputs step bump)
    (hGRH : DirichletGRH) {r b K : ℕ} (c : RatCenter) {X M β : ℝ}
    (hr : 0 < r) [NeZero (r * c.q)] (hb : b < r) (hbr : Nat.Coprime b r)
    (hM : 4 ≤ M) (hMX : M ≤ X)
    (hK : K = ⌊Real.sqrt (M / (r : ℝ))⌋₊) (hK2 : 2 ≤ K) (hqK : c.q ≤ K)
    (hrq : ((r * c.q : ℕ) : ℝ) ≤ M)
    (hβ : |β| ≤ 1 / ((c.q : ℝ) * (K : ℝ))) :
    let B := ∫ x in Ioi (0 : ℝ), |deriv bump.weight x|
    let C' := 1 + 2 * (2 * primePowerChebyshevConstant + (8 + 3 * B) * (2 : ℝ)^16)
    ‖weightedProgression r b X (fun n => primeWeight n * bump.weight ((n : ℝ) / M))
        (c.val + β) - modelCoeff r b c *
      weightedProgression r b X (fun n => bump.weight ((n : ℝ) / M)) β‖ ^ 2 ≤
      (144 * inp.shortConstant ^ 2 + 2 * C' ^ 2) * (1 + Real.log 4) ^ 2 *
        M * Real.sqrt (M / (r : ℝ)) * (Real.log (2 * (r : ℝ) * M)) ^ 2 := by
  let B := ∫ x in Ioi (0 : ℝ), |deriv bump.weight x|
  have hB : 0 ≤ B := integral_nonneg (fun _ => abs_nonneg _)
  have hM0 : 0 < M := by linarith
  have hX0 : 0 < X := hM0.trans_le hMX
  have hqr : (1 : ℝ) ≤ c.q := by exact_mod_cast c.q_pos
  have hkr : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hrate : (2 : ℝ) ≤ (c.q : ℝ) * (K : ℝ) :=
    hkr.trans (le_mul_of_one_le_left (by positivity) hqr)
  have hβ' : |β| ≤ 1 / 2 := hβ.trans (one_div_le_one_div_of_le (by norm_num) hrate)
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hfreq : |β / (r : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hrR]
    exact (div_le_self (abs_nonneg _) hr1).trans hβ'
  have hD : 1 ≤ 1 + Real.log 4 := le_add_of_nonneg_right (Real.log_nonneg (by norm_num))
  have hws (x : ℝ) (hx : 5 / 4 < x) : bump.weight x = 0 := by
    by_contra hn
    have hmem := bump.support (Function.mem_support.mpr hn)
    linarith [hmem.2]
  have hV := (weightedProgression_bump_bounds bump hr hb hX0 hM0 hβ').2.2
  have hV' :
      ‖(r : ℂ) * weightedProgression r b X (fun n => bump.weight ((n : ℝ) / M)) β -
        e (-β * (b : ℝ) / (r : ℝ)) * shortPhysicalPole bump.weight X M (β / r)‖ ≤
        (8 + 3 * B) * (r : ℝ) := by
    rw [mul_comm (8 + 3 * B)]
    simpa only [shortPhysicalPole, Complex.ofReal_mul,
      show ∀ x : ℝ, β * x / (r : ℝ) = (β / (r : ℝ)) * x from fun x => by ring] using hV
  have hchar (χ : DirichletCharacter ℂ (r * c.q)) :
      ‖characterShortResidual χ bump.weight X M (β / (r : ℝ))‖ ≤
        inp.shortConstant * Real.sqrt M *
          Real.log (2 * (r * c.q : ℕ) * M * (1 + M * |β / (r : ℝ)|)) *
            (Real.sqrt (1 + M * |β / (r : ℝ)|) + (1 + Real.log 4)) := by
    simpa only [characterShortResidual, shortCharacterMajorant,
      show (1 : ℝ) / (1 / 4) = 4 by norm_num] using
      inp.interior hGRH _ χ X M (β / r) hM hMX hrq hfreq
  exact shortResidual_weightedModel_le c hr hb hbr (by linarith) hMX hK hK2 hqK
    hrq hβ hD inp.shortConstant_pos.le (by positivity) bump.weight bump.range hws _ hV' hchar

end

end FareyGoldbach.APAsymmetricGoldbach

open Set MeasureTheory

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

/-- One spatial-envelope constant bounds the two bracket kernels and the
fixed interior bump, with the bump's finite variation included explicitly. -/
def shortKernelEnvelope (bump : SmoothInteriorBump) : ℝ :=
  5 + ∫ x in Ioi (0 : ℝ), |deriv bump.weight x|

private theorem shortKernelEnvelope_ge_five (bump : SmoothInteriorBump) :
    5 ≤ shortKernelEnvelope bump := by
  have hn : 0 ≤ ∫ x in Ioi (0 : ℝ), |deriv bump.weight x| :=
    integral_nonneg (fun _ => abs_nonneg _)
  unfold shortKernelEnvelope
  linarith

private theorem weightedKernel_envelope_of_bounds {r : ℕ} {M β B D : ℝ} {V : ℂ}
    (hm : 1 ≤ M / (r : ℝ)) (hB : 0 ≤ B)
    (hmD : 5 / 4 + B ≤ D) (hdD : B ≤ D)
    (hmass : ‖V‖ ≤ ((5 / 4 : ℝ) * M) / (r : ℝ) + B)
    (hdecay : 4 * |β| * ‖V‖ ≤ 4 * B) :
    ‖V‖ ≤ D * (M / (r : ℝ)) ∧ (β ≠ 0 → ‖V‖ ≤ D / |β|) := by
  constructor
  · refine hmass.trans ?_
    rw [mul_div_assoc]
    have hb : B ≤ B * (M / (r : ℝ)) := by simpa using mul_le_mul_of_nonneg_left hm hB
    nlinarith [mul_le_mul_of_nonneg_right hmD (show 0 ≤ M / (r : ℝ) by linarith)]
  · intro hb
    have hb' : 0 < |β| := abs_pos.mpr hb
    exact ((le_div_iff₀ hb').mpr (by nlinarith)).trans (div_le_div_of_nonneg_right hdD hb'.le)

/-- Simultaneous boundedness and reciprocal decay for a bracket, in the same
physical coordinate used by the major moment. -/
theorem shortKernel_bracket_envelope (step : SmoothCutoffStep) (bump : SmoothInteriorBump)
    {r b : ℕ} (hr : 0 < r) (hb : b < r) {X M δ β : ℝ} (upper : Bool)
    (hX : 0 < X) (hM : 0 < M) (hm : 1 ≤ M / (r : ℝ))
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hβ : |β| ≤ 1 / 2) :
    let V := weightedProgression r b X (fun n => stepBracketProfile step upper δ ((n : ℝ) / M)) β
    ‖V‖ ≤ shortKernelEnvelope bump * (M / (r : ℝ)) ∧
      (β ≠ 0 → ‖V‖ ≤ shortKernelEnvelope bump / |β|) := by
  let a : ℝ := if upper then 1 + δ else 1
  have ha : a ≤ 5 / 4 := by cases upper <;> simp [a] <;> linarith
  have hV := weightedProgression_step_bounds step hr hb hX hM hδ ha hβ
  have hD := shortKernelEnvelope_ge_five bump
  have hh := weightedKernel_envelope_of_bounds hm (show (0 : ℝ) ≤ 2 by norm_num)
    (by linarith : 5 / 4 + 2 ≤ shortKernelEnvelope bump)
    (by linarith : 2 ≤ shortKernelEnvelope bump) hV.1 (hV.2.1.trans (by norm_num))
  cases upper <;> exact hh

/-- Simultaneous boundedness and reciprocal decay for the bump kernel. -/
theorem shortKernel_bump_envelope (bump : SmoothInteriorBump) {r b : ℕ}
    (hr : 0 < r) (hb : b < r) {X M β : ℝ} (hX : 0 < X) (hM : 0 < M)
    (hm : 1 ≤ M / (r : ℝ)) (hβ : |β| ≤ 1 / 2) :
    let V := weightedProgression r b X (fun n => bump.weight ((n : ℝ) / M)) β
    ‖V‖ ≤ shortKernelEnvelope bump * (M / (r : ℝ)) ∧
      (β ≠ 0 → ‖V‖ ≤ shortKernelEnvelope bump / |β|) := by
  let B := ∫ x in Ioi (0 : ℝ), |deriv bump.weight x|
  have hB : 0 ≤ B := integral_nonneg (fun _ => abs_nonneg _)
  have hV := weightedProgression_bump_bounds bump hr hb hX hM hβ
  have hlarge : 4 * |β| * ‖weightedProgression r b X (fun n => bump.weight ((n : ℝ) / M)) β‖ ≤
      4 * (B + 1) := hV.2.1.trans (by linarith)
  exact weightedKernel_envelope_of_bounds hm (by linarith : 0 ≤ B + 1)
    (by change 5 / 4 + (B + 1) ≤ 5 + B; linarith)
    (by change B + 1 ≤ 5 + B; linarith) hV.1 hlarge

/-- The exponential long pole has the same reciprocal envelope as a
bracket, uniformly all the way down to the zero residue at modulus one. -/
theorem longKernel_reciprocal_envelope {r b : ℕ} (hr : 0 < r) (hb : b < r)
    {X β : ℝ} (hX : 0 < X) (hβ : |β| ≤ 1 / 2) (hβ₀ : β ≠ 0) :
    ‖weightedProgression r b X (fun _ => 1) β‖ ≤ 1 / |β| := by
  apply (le_div_iff₀ (abs_pos.mpr hβ₀)).mpr
  have h := (weightedProgression_exponential_bounds hr hb hX hβ).2.1
  nlinarith

private theorem squareKernel_envelope {V : ℂ} {β D m : ℝ}
    (h : ‖V‖ ≤ D * m ∧ (β ≠ 0 → ‖V‖ ≤ D / |β|)) :
    ‖V‖ ^ 2 ≤ D ^ 2 * m ^ 2 ∧ (β ≠ 0 → ‖V‖ ^ 2 ≤ D ^ 2 / β ^ 2) := by
  constructor
  · simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h.1 2
  · intro hβ
    simpa only [div_pow, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (h.2 hβ) 2

/-- Squared cap and reciprocal decay for the retained major bracket cells. -/
theorem shortKernel_bracket_envelope_sq (step : SmoothCutoffStep) (bump : SmoothInteriorBump)
    {r b : ℕ} (hr : 0 < r) (hb : b < r) {X M δ β : ℝ} (upper : Bool)
    (hX : 0 < X) (hM : 0 < M) (hm : 1 ≤ M / (r : ℝ))
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hβ : |β| ≤ 1 / 2) :
    let V := weightedProgression r b X (fun n => stepBracketProfile step upper δ ((n : ℝ) / M)) β
    ‖V‖ ^ 2 ≤ shortKernelEnvelope bump ^ 2 * (M / (r : ℝ)) ^ 2 ∧
      (β ≠ 0 → ‖V‖ ^ 2 ≤ shortKernelEnvelope bump ^ 2 / β ^ 2) :=
  squareKernel_envelope (shortKernel_bracket_envelope step bump hr hb upper hX hM hm hδ hδ4 hβ)

/-- Squared cap and reciprocal decay for the retained bump cells. -/
theorem shortKernel_bump_envelope_sq (bump : SmoothInteriorBump) {r b : ℕ}
    (hr : 0 < r) (hb : b < r) {X M β : ℝ} (hX : 0 < X) (hM : 0 < M)
    (hm : 1 ≤ M / (r : ℝ)) (hβ : |β| ≤ 1 / 2) :
    let V := weightedProgression r b X (fun n => bump.weight ((n : ℝ) / M)) β
    ‖V‖ ^ 2 ≤ shortKernelEnvelope bump ^ 2 * (M / (r : ℝ)) ^ 2 ∧
      (β ≠ 0 → ‖V‖ ^ 2 ≤ shortKernelEnvelope bump ^ 2 / β ^ 2) :=
  squareKernel_envelope (shortKernel_bump_envelope bump hr hb hX hM hm hβ)

end

end FareyGoldbach.APAsymmetricGoldbach

open MeasureTheory Set
open scoped Interval

namespace FareyGoldbach.APAsymmetricGoldbach

set_option maxHeartbeats 1000000 in
/-- Annular energy estimate from the cumulative short-frequency variance.
At the last radius the dyadic intervals are capped at the desired bandwidth. -/
theorem majorArc_energy_le_of_cumulative {m t C A : ℝ} (hm : 0 < m)
    (ht : 1 / m ≤ t) (hC : 0 ≤ C) (hA : 0 ≤ A) {g kern : ℝ → ℝ}
    (hg : ∀ x ∈ Icc (-t) t, 0 ≤ g x)
    (hgI : IntervalIntegrable g volume (-t) t)
    (hkI : IntervalIntegrable (fun x => kern x * g x) volume (-t) t)
    (hvar : ∀ s : ℝ, 1 / m ≤ s → s ≤ t → (∫ x in (-s)..s, g x) ≤ C * s)
    (hsmall : ∀ x ∈ Icc (-t) t, kern x ≤ A * m ^ 2)
    (hlarge : ∀ x ∈ Icc (-t) t, x ≠ 0 → kern x ≤ A / x ^ 2) :
    (∫ x in (-t)..t, kern x * g x) ≤ 5 * A * C * m := by
  let F (s : ℝ) : ℝ := ∫ x in (-s)..s, kern x * g x
  let G (s : ℝ) : ℝ := ∫ x in (-s)..s, g x
  have ht₀ : 0 < t := (one_div_pos.mpr hm).trans_le ht
  have sub_int {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-t) t)
      {a b : ℝ} (ha : -t ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
      IntervalIntegrable f volume a b := by
    apply hf.mono_set
    rw [uIcc_of_le hab, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc ha hb
  have hcontrol {a b : ℝ} (ha : -t ≤ a) (hab : a ≤ b) (hb : b ≤ t) (cap : ℝ)
      (hh : ∀ x ∈ Icc a b, kern x ≤ cap) :
      (∫ x in a..b, kern x * g x) ≤ cap * (∫ x in a..b, g x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab (sub_int hkI ha hab hb)
      ((sub_int hgI ha hab hb).const_mul cap)
    intro x hx
    exact mul_le_mul_of_nonneg_right (hh x hx) (hg x (Icc_subset_Icc ha hb hx))
  have hdecomp {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-t) t)
      {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ t) :
      (∫ x in (-s)..s, f x) = (∫ x in (-s)..(-r), f x) +
        (∫ x in (-r)..r, f x) + (∫ x in r..s, f x) := by
    have hsr' : -s ≤ -r := neg_le_neg hrs
    have hr' : -r ≤ r := by linarith
    have hs' : -t ≤ -s := neg_le_neg hs
    have hleft := sub_int hf hs' hsr' (by linarith)
    have hmid := sub_int hf (by linarith) hr' (hrs.trans hs)
    have hright := sub_int hf (by linarith) hrs hs
    rw [intervalIntegral.integral_add_adjacent_intervals hleft hmid,
      intervalIntegral.integral_add_adjacent_intervals (hleft.trans hmid) hright]
  have hfirst : F (1 / m) ≤ A * C * m := by
    have hpos : 0 < 1 / m := one_div_pos.mpr hm
    have hf := hcontrol (neg_le_neg ht) (by linarith : -(1 / m) ≤ 1 / m) ht (A * m ^ 2)
      (fun x hx => hsmall x (Icc_subset_Icc (neg_le_neg ht) ht hx))
    calc
      F (1 / m) ≤ (A * m ^ 2) * G (1 / m) := hf
      _ ≤ (A * m ^ 2) * (C * (1 / m)) :=
        mul_le_mul_of_nonneg_left (hvar _ le_rfl ht) (by positivity)
      _ = _ := by field_simp
  have shell {r s : ℝ} (hr : 1 / m ≤ r) (hrs : r ≤ s) (hs : s ≤ t) :
      F s ≤ F r + (A / r ^ 2) * (C * s) := by
    have hr₀ : 0 < r := (one_div_pos.mpr hm).trans_le hr
    have hss : -t ≤ -s := neg_le_neg hs
    have hrr : r ≤ t := hrs.trans hs
    have hneg_r : -t ≤ -r := neg_le_neg hrr
    have cap (x : ℝ) (hx : x ∈ Icc (-t) t) (hx' : r ≤ |x|) : kern x ≤ A / r ^ 2 := by
      have hx0 : x ≠ 0 := by
        intro h
        simp [h] at hx'
        exact (not_le_of_gt hr₀) hx'
      have hpow : r ^ 2 ≤ x ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ hr₀.le hx' 2
      exact (hlarge x hx hx0).trans
        (div_le_div_of_nonneg_left hA (by positivity) hpow)
    have hleft := hcontrol hss (neg_le_neg hrs) (by linarith : -r ≤ t) (A / r ^ 2)
      (fun x hx => cap x (Icc_subset_Icc hss (by linarith) hx) (by
        simpa only [neg_neg] using (neg_le_neg hx.2).trans (neg_le_abs x)))
    have hright := hcontrol (by linarith : -t ≤ r) hrs hs (A / r ^ 2)
      (fun x hx => cap x (Icc_subset_Icc (by linarith) hs hx) (hx.1.trans (le_abs_self x)))
    have hgmid : 0 ≤ G r :=
      intervalIntegral.integral_nonneg (by linarith)
        (fun x hx => hg x (Icc_subset_Icc hneg_r hrr hx))
    have hgs : G s = (∫ x in (-s)..(-r), g x) + G r + (∫ x in r..s, g x) :=
      hdecomp hgI hr₀.le hrs hs
    have hpos := mul_nonneg (show 0 ≤ A / r ^ 2 by positivity) hgmid
    have hvar_s := mul_le_mul_of_nonneg_left (hvar s (hr.trans hrs) hs)
      (show 0 ≤ A / r ^ 2 by positivity)
    calc
      F s = (∫ x in (-s)..(-r), kern x * g x) + F r +
          (∫ x in r..s, kern x * g x) := hdecomp hkI hr₀.le hrs hs
      _ ≤ (A / r ^ 2) * (∫ x in (-s)..(-r), g x) + F r +
          (A / r ^ 2) * (∫ x in r..s, g x) :=
        add_le_add (add_le_add hleft le_rfl) hright
      _ ≤ F r + (A / r ^ 2) * G s := by rw [hgs]; linarith
      _ ≤ _ := add_le_add le_rfl hvar_s
  let rad (n : ℕ) := min t ((2 : ℝ) ^ n / m)
  have hrad₀ (n : ℕ) : 1 / m ≤ rad n := by
    apply le_min ht
    apply div_le_div_of_nonneg_right _ hm.le
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.zero_le n)
  have hrad_t (n : ℕ) : rad n ≤ t := min_le_left _ _
  have hdyad (n : ℕ) : (2 : ℝ) ^ n / m ≤ (2 : ℝ) ^ (n + 1) / m := by
    apply div_le_div_of_nonneg_right _ hm.le
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
  have hrad_s (n : ℕ) : rad n ≤ rad (n + 1) := min_le_min_left _ (hdyad n)
  have hstep (n : ℕ) : F (rad (n + 1)) ≤ F (rad n) + A * C * m * (2 / (2 : ℝ) ^ n) := by
    by_cases htcap : t ≤ (2 : ℝ) ^ n / m
    · have hₙ : rad n = t := min_eq_left htcap
      have hₙ₁ : rad (n + 1) = t := min_eq_left (htcap.trans (hdyad n))
      rw [hₙ, hₙ₁]
      exact le_add_of_nonneg_right (by positivity)
    have hrad : rad n = (2 : ℝ) ^ n / m := min_eq_right (le_of_not_ge htcap)
    have hrad₁ : rad (n + 1) ≤ (2 : ℝ) ^ (n + 1) / m := min_le_right _ _
    refine (shell (hrad₀ n) (hrad_s n) (hrad_t (n + 1))).trans (add_le_add le_rfl ?_)
    rw [hrad]
    calc
      _ ≤ (A / ((2 : ℝ) ^ n / m) ^ 2) * (C * ((2 : ℝ) ^ (n + 1) / m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad₁ hC) (by positivity)
      _ = _ := by
        rw [pow_succ]
        field_simp
        ring
  have hsum (n : ℕ) : F (rad n) ≤ A * C * m * (5 - 4 / (2 : ℝ) ^ n) := by
    induction n with
    | zero =>
        have h₀ : rad 0 = 1 / m := by simp only [rad, pow_zero, min_eq_right ht]
        rw [h₀]
        norm_num only [pow_zero, div_one, show (5 : ℝ) - 4 = 1 by norm_num, mul_one]
        exact hfirst
    | succ n ih =>
        refine (hstep n).trans ((add_le_add ih le_rfl).trans_eq ?_)
        rw [pow_succ]
        field_simp
        ring
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t * m) (by norm_num : (1 : ℝ) < 2)
  have htn : t ≤ (2 : ℝ) ^ n / m := (le_div_iff₀ hm).mpr hn.le
  have hrn : rad n = t := min_eq_left htn
  calc
    _ = F (rad n) := by rw [hrn]
    _ ≤ A * C * m * (5 - 4 / (2 : ℝ) ^ n) := hsum n
    _ ≤ A * C * m * 5 :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
    _ = _ := by ring

end FareyGoldbach.APAsymmetricGoldbach

open scoped BigOperators Interval
open MeasureTheory

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

def arcCenters (K Q : ℕ) : Finset RatCenter := (centers K).filter fun c => c.q ≤ Q

def arcPole (r b K Q : ℕ) (V : ℝ → ℂ) (α : ℝ) : ℂ :=
  ∑ c ∈ arcCenters K Q, (voronoiCell K c).indicator
    (fun x => modelCoeff r b c * V (wrap (x - c.val))) α

private theorem arcPole_eq_at_cell {r b K Q : ℕ} {V : ℝ → ℂ} {α : ℝ}
    {c : RatCenter} (hc : c ∈ centers K) (ha : α ∈ voronoiCell K c) :
    arcPole r b K Q V α =
      if c.q ≤ Q then modelCoeff r b c * V (wrap (α - c.val)) else 0 := by
  classical
  unfold arcPole
  by_cases hq : c.q ≤ Q
  · rw [ite_eq_left hq, Finset.sum_eq_single c, Set.indicator_of_mem ha]
    · intro y _ hy
      exact Set.indicator_of_notMem (fun hn => Set.disjoint_left.mp (voronoiCell_disjoint hy) hn ha) _
    · intro h
      exact (h (Finset.mem_filter.mpr ⟨hc, hq⟩)).elim
  · rw [ite_eq_right hq]
    apply Finset.sum_eq_zero
    intro y hy
    have hne : y ≠ c := by
      intro e
      subst y
      exact hq ((Finset.mem_filter.mp hy).2)
    exact Set.indicator_of_notMem (fun hn => Set.disjoint_left.mp (voronoiCell_disjoint hne) hn ha) _

private def retainedArcs (K Q : ℕ) : Set ℝ :=
  {α | ∃ c ∈ arcCenters K Q, α ∈ voronoiCell K c}

/-- A product with every retained local pole removed. -/
def actualProductData (r b₁ b₂ K Q : ℕ) (A B V₁ V₂ : ℝ → ℂ) : ProductArcData where
  retained := retainedArcs K Q
  short := A
  long := B
  shortPole := arcPole r b₁ K K V₁
  longPole := arcPole r b₂ K K V₂

theorem retained_product_eq (r b₁ b₂ K Q : ℕ) (hK : 0 < K) (_hQ : Q ≤ K)
    (A B V₁ V₂ : ℝ → ℂ) (α : ℝ) :
    let d := actualProductData r b₁ b₂ K Q A B V₁ V₂
    d.retained.indicator (fun x => d.shortPole x * d.longPole x) α =
      arcPole r b₁ K Q V₁ α * arcPole r b₂ K Q V₂ α := by
  classical
  dsimp only [actualProductData]
  obtain ⟨c, hc, ha⟩ := voronoiCell_cover K hK α
  have hqi : c.q ≤ K := mem_centers_iff.mp hc
  rw [arcPole_eq_at_cell hc ha, arcPole_eq_at_cell hc ha]
  by_cases h : c.q ≤ Q
  · rw [Set.indicator_of_mem (show α ∈ retainedArcs K Q from
      ⟨c, Finset.mem_filter.mpr ⟨hc, h⟩, ha⟩)]
    rw [arcPole_eq_at_cell hc ha, arcPole_eq_at_cell hc ha, ite_eq_left hqi, ite_eq_left hqi]
    simp only [ite_eq_left h]
  · have hn : α ∉ retainedArcs K Q := by
      rintro ⟨y, hy, hyα⟩
      by_cases he : y = c
      · subst y
        exact h (Finset.mem_filter.mp hy).2
      · exact Set.disjoint_left.mp (voronoiCell_disjoint he) hyα ha
    rw [Set.indicator_of_notMem hn, ite_eq_right h, ite_eq_right h, mul_zero]

private def centerFactor (r b₁ b₂ : ℕ) (k : ℤ) (c : RatCenter) : ℂ :=
  modelCoeff r b₁ c * modelCoeff r b₂ c * e (-(k : ℝ) * c.val)

private theorem modelCoeff_norm (r b : ℕ) (c : RatCenter) :
    ‖modelCoeff r b c‖ ≤ ((r : ℝ) / r.totient) *
      (‖(ArithmeticFunction.moebius c.q : ℂ)‖ / c.q.totient) := by
  unfold modelCoeff
  split_ifs
  · simp only [norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_div, Complex.norm_natCast]
    rw [abs_of_nonneg (show (0 : ℝ) ≤ r by positivity),
      abs_of_nonneg (show (0 : ℝ) ≤ r.totient by positivity)]
  · simp only [norm_zero]
    positivity

private theorem centerFactor_norm_sum {r b₁ b₂ K Q : ℕ} (hk : ℤ) :
    (∑ c ∈ arcCenters K Q, ‖centerFactor r b₁ b₂ hk c‖ * (c.q : ℝ)) ≤
      3 * ((r : ℝ) / r.totient) ^ 2 * Q := by
  classical
  let S := arcCenters K Q
  let T := (Finset.Icc 1 Q).filter Squarefree
  let w (c : RatCenter) := ‖centerFactor r b₁ b₂ hk c‖ * (c.q : ℝ)
  have keep : (∑ c ∈ S, w c) = ∑ c ∈ S.filter (fun c => c.q ∈ T), w c := by
    symm
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c hc
    split_ifs with h
    · rfl
    · have hq : c.q ≤ Q := (Finset.mem_filter.mp hc).2
      have hn : ¬Squarefree c.q :=
        fun hf => h (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨c.q_pos, hq⟩, hf⟩)
      have hmo := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn
      simp [w, centerFactor, modelCoeff, hmo]
  change (∑ c ∈ S, w c) ≤ _
  rw [keep, ← Finset.sum_fiberwise_of_maps_to
    (s := S.filter (fun c => c.q ∈ T)) (t := T) (g := fun c : RatCenter => c.q)
    (fun c hc => (Finset.mem_filter.mp hc).2)]
  have hsum :
      (∑ q ∈ T, ∑ c ∈ (S.filter (fun c => c.q ∈ T)).filter (fun c => c.q = q), w c) ≤
        ∑ q ∈ T, ((r : ℝ) / r.totient) ^ 2 * ((q : ℝ) / q.totient) := by
    apply Finset.sum_le_sum
    intro q hq
    let F := (S.filter (fun c => c.q ∈ T)).filter (fun c => c.q = q)
    have hs := (Finset.mem_filter.mp hq).2
    have hq₀ : 0 < q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq₀
    have hn (c : RatCenter) (hc : c ∈ F) :
        w c ≤ (((r : ℝ) / r.totient) / q.totient) ^ 2 * (q : ℝ) := by
      have hce : c.q = q := (Finset.mem_filter.mp hc).2
      have hm (b : ℕ) : ‖modelCoeff r b c‖ ≤ ((r : ℝ) / r.totient) / q.totient := by
        have h := modelCoeff_norm r b c
        rw [hce, ArithmeticFunction.moebius_apply_of_squarefree hs] at h
        simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one, norm_pow, norm_neg, norm_one,
          one_pow, div_eq_mul_inv, one_mul] using h
      unfold w centerFactor
      simp only [norm_mul, norm_e, mul_one]
      rw [hce, sq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hm b₁) (hm b₂) (norm_nonneg _) (by positivity)) (by positivity)
    have hcard : F.card ≤ q.totient := by
      have hh : F.card ≤ ((Finset.range q).filter (fun a => Nat.Coprime a q)).card := by
        apply Finset.card_le_card_of_injOn (fun c => c.a)
        · intro c hc
          have he := (Finset.mem_filter.mp hc).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (he ▸ c.a_lt), he ▸ c.coprime⟩
        · intro a ha b hb hab
          exact RatCenter.ext hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      exact hh.trans (by rw [Nat.totient_eq_card_coprime, show
          ((Finset.range q).filter (fun a => q.Coprime a)) =
            (Finset.range q).filter (fun a => a.Coprime q) from
              Finset.filter_congr fun a _ => Nat.coprime_comm])
    calc
      _ ≤ ∑ _c ∈ F, (((r : ℝ) / r.totient) / q.totient) ^ 2 * (q : ℝ) :=
        Finset.sum_le_sum hn
      _ = (F.card : ℝ) * ((((r : ℝ) / r.totient) / q.totient) ^ 2 * (q : ℝ)) := by
        simp [nsmul_eq_mul]
      _ ≤ (q.totient : ℝ) * ((((r : ℝ) / r.totient) / q.totient) ^ 2 * (q : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by field_simp
  refine hsum.trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_sqfree_div_totient_le Q) (by positivity)).trans_eq
    (by ring)

private theorem centerFactor_sum {r b₁ b₂ K Q N : ℕ} {k : ℤ}
    (hr : 0 < r) (hQ : Q ≤ K) (hN : b₁ + b₂ ≤ N)
    (hk : (r : ℤ) * k + (b₁ : ℤ) + (b₂ : ℤ) = N) :
    (∑ c ∈ arcCenters K Q, centerFactor r b₁ b₂ k c) =
      ((((r : ℝ) / r.totient) ^ 2 : ℝ) : ℂ) * singularTrunc r N Q := by
  classical
  let S := arcCenters K Q
  let T := (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q r)
  let F := S.filter fun c => c.q ∈ T
  have htrim : (∑ c ∈ S, centerFactor r b₁ b₂ k c) = ∑ c ∈ F, centerFactor r b₁ b₂ k c := by
    symm
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c hc
    split_ifs with h
    · rfl
    · have hn : ¬ Nat.Coprime c.q r := fun hc' =>
        h (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨c.q_pos, (Finset.mem_filter.mp hc).2⟩, hc'⟩)
      simp [centerFactor, modelCoeff, hn]
  change (∑ c ∈ S, centerFactor r b₁ b₂ k c) = _
  rw [htrim, ← Finset.sum_fiberwise_of_maps_to
      (s := F) (t := T) (g := fun c : RatCenter => c.q)
      (fun c hc => (Finset.mem_filter.mp hc).2)]
  unfold singularTrunc
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
  have hcop := (Finset.mem_filter.mp hq).2
  rw [← completedArc_phase_sum hr hqI.1 hcop hN hk]
  rw [show ∀ (x y z t : ℂ), x * ((y * z) / t) = (x * (y / t)) * z by
    intro x y z t; ring, Finset.mul_sum]
  refine Finset.sum_bij (fun c _ => c.a) ?_ ?_ ?_ ?_
  · intro c hc
    have he : c.q = q := (Finset.mem_filter.mp hc).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (he ▸ c.a_lt), he ▸ c.coprime⟩
  · intro c₁ h₁ c₂ h₂ he
    exact RatCenter.ext he ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
  · intro a ha
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_filter.mp ha
    let c : RatCenter := ⟨a, q, hqI.1, Finset.mem_range.mp ha₁, ha₂⟩
    have hc : c ∈ centers K := mem_centers_iff.mpr (hqI.2.trans hQ)
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hc, hqI.2⟩, hq⟩, rfl⟩, rfl⟩
  · intro c hc
    have he : c.q = q := (Finset.mem_filter.mp hc).2
    unfold centerFactor modelCoeff RatCenter.val
    rw [he, ite_eq_left hcop, ite_eq_left hcop]
    push_cast
    ring

private theorem cell_completion_single {K : ℕ} {c : RatCenter}
    (hK : 2 ≤ K) (hc : c ∈ centers K) {g : ℝ → ℂ} {C B : ℝ}
    (hC : 0 ≤ C) (hg : Measurable g) (hgB : ∀ β, ‖g β‖ ≤ B)
    (hper : Function.Periodic g 1)
    (hdecay : ∀ β : ℝ, β ≠ 0 → |β| ≤ 1 / 2 → ‖g β‖ ≤ C * (4 / β ^ 2)) :
    ‖(∫ α in (0 : ℝ)..1, (voronoiCell K c).indicator (fun x => g (x - c.val)) α) -
        (∫ β in (0 : ℝ)..1, g β)‖ ≤ C * (16 * (c.q : ℝ) * (K : ℝ)) := by
  let f := (voronoiCell K c).indicator (fun x => g (x - c.val))
  let t := 1 / (2 * (c.q : ℝ) * (K : ℝ))
  have ht₀ : 0 < t := by
    have hq : (0 : ℝ) < c.q := by exact_mod_cast c.q_pos
    have hK' : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    unfold t
    positivity
  have hfper : Function.Periodic f 1 := by
    intro x
    by_cases hx : x ∈ voronoiCell K c
    · have hx' := (voronoiCell_periodic K c x).2 hx
      unfold f
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
      have he : x + 1 - c.val = (x - c.val) + 1 := by ring
      rw [he, hper _]
    · have hx' : x + 1 ∉ voronoiCell K c := fun h => hx ((voronoiCell_periodic K c x).1 h)
      unfold f
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
  have hfmeas : Measurable f :=
    (hg.comp (measurable_id.sub measurable_const)).indicator (voronoiCell_measurable _ _)
  have hB : 0 ≤ B := (norm_nonneg (g 0)).trans (hgB _)
  have hfB (x : ℝ) : ‖f x‖ ≤ B := by
    unfold f
    by_cases h : x ∈ voronoiCell K c
    · rw [Set.indicator_of_mem h]
      exact hgB _
    · rwa [Set.indicator_of_notMem h, norm_zero]
  change ‖(∫ α in (0 : ℝ)..1, f α) - (∫ β in (0 : ℝ)..1, g β)‖ ≤ _
  rw [intervalIntegral_shift_symm hfper c.val, intervalIntegral_shift_symm hper 0]
  simp only [zero_add]
  have hfi : IntervalIntegrable (fun β => f (c.val + β)) volume (-(1 / 2)) (1 / 2) :=
    intervalIntegrable_of_measurable_bounded (hfmeas.comp (measurable_const.add measurable_id))
      (fun x => hfB _)
  have hgi : IntervalIntegrable g volume (-(1 / 2)) (1 / 2) :=
    intervalIntegrable_of_measurable_bounded hg hgB
  rw [← intervalIntegral.integral_sub hfi hgi]
  let maj : ℝ → ℝ := fun β => C * (if |β| < t then 0 else 4 / β ^ 2)
  have hmaj_i : IntervalIntegrable maj volume (-(1 / 2)) (1 / 2) := by
    have hm : Measurable maj :=
      measurable_const.mul (Measurable.ite
        (measurableSet_lt continuous_abs.measurable measurable_const) measurable_const
        (measurable_const.div (measurable_id.pow_const 2)))
    apply intervalIntegrable_of_measurable_bounded (B := C * (4 / t ^ 2)) hm
    intro β
    rw [Real.norm_eq_abs]
    unfold maj
    split_ifs with h
    · rw [mul_zero, abs_zero]
      positivity
    · rw [abs_of_nonneg (by positivity)]
      have hs : t ^ 2 ≤ β ^ 2 := by
        rw [← sq_abs β]
        exact pow_le_pow_left₀ ht₀.le (not_lt.mp h) 2
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by norm_num) (pow_pos ht₀ 2) hs) hC
  have hbnd : ‖∫ β in (-(1 / 2) : ℝ)..(1 / 2), f (c.val + β) - g β‖ ≤
        ∫ β in (-(1 / 2) : ℝ)..(1 / 2), maj β := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_ hmaj_i
    filter_upwards with β hβ
    have hhalf : |β| ≤ 1 / 2 := abs_le.mpr ⟨hβ.1.le, hβ.2⟩
    have hsub (hmem : c.val + β ∈ voronoiCell K c) : f (c.val + β) - g β = 0 := by
      unfold f
      rw [Set.indicator_of_mem hmem]
      have e : c.val + β - c.val = β := by ring
      rw [e, sub_self]
    by_cases ht : |β| < t
    · have hmem := voronoiCell_inner_subset_beta (show 0 < K by omega) hc ht
      rw [hsub hmem, norm_zero]
      simp [maj, ht]
    · have hβ₀ : β ≠ 0 := by
        intro h
        exact ht (by simpa [h] using ht₀)
      dsimp [maj]
      rw [ite_eq_right ht]
      by_cases hmem : c.val + β ∈ voronoiCell K c
      · rw [hsub hmem, norm_zero]
        positivity
      · unfold f
        rw [Set.indicator_of_notMem hmem, zero_sub, norm_neg]
        exact hdecay β hβ₀ hhalf
  refine hbnd.trans ?_
  have htail := tail_integral_four_div_sq c.q_pos hK
  change (∫ β in (-(1 / 2) : ℝ)..(1 / 2), C * (if |β| < t then 0 else 4 / β ^ 2)) ≤ _
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left htail hC

/-- The retained-pole coefficient can be completed at a cost controlled by
the two lattice kernel decay constants. The completed coefficient retains
the exact coprime singular truncation, including modulus one. -/
theorem retainedPoles_complete {r b₁ b₂ K Q N : ℕ} {k : ℤ}
    (hr : 0 < r) (hK : 2 ≤ K) (hQ : Q ≤ K) (hN : b₁ + b₂ ≤ N)
    (hk : (r : ℤ) * k + (b₁ : ℤ) + (b₂ : ℤ) = N)
    {V₁ V₂ : ℝ → ℂ} {B₁ B₂ C₁ C₂ : ℝ}
    (h₁ : Measurable V₁) (h₂ : Measurable V₂)
    (hB₁ : ∀ β, ‖V₁ β‖ ≤ B₁) (hB₂ : ∀ β, ‖V₂ β‖ ≤ B₂)
    (hP₁ : Function.Periodic V₁ 1) (hP₂ : Function.Periodic V₂ 1)
    (hW₁ : ∀ β, V₁ (wrap β) = V₁ β) (hW₂ : ∀ β, V₂ (wrap β) = V₂ β)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hd₁ : ∀ β : ℝ, β ≠ 0 → |β| ≤ 1 / 2 → ‖V₁ β‖ ≤ C₁ / |β|)
    (hd₂ : ∀ β : ℝ, β ≠ 0 → |β| ≤ 1 / 2 → ‖V₂ β‖ ≤ C₂ / |β|) :
    ‖(∫ α in (0 : ℝ)..1, arcPole r b₁ K Q V₁ α * arcPole r b₂ K Q V₂ α *
          e (-(k : ℝ) * α)) -
      ((((r : ℝ) / r.totient) ^ 2 : ℝ) : ℂ) * singularTrunc r N Q *
        (∫ β in (0 : ℝ)..1, V₁ β * V₂ β * e (-(k : ℝ) * β))‖ ≤
      48 * C₁ * C₂ * ((r : ℝ) / r.totient) ^ 2 * (K : ℝ) * (Q : ℝ) := by
  classical
  let S := arcCenters K Q
  let g (β : ℝ) := V₁ β * V₂ β * e (-(k : ℝ) * β)
  let a (c : RatCenter) := centerFactor r b₁ b₂ k c
  let atom (c : RatCenter) := (voronoiCell K c).indicator (fun α => g (α - c.val))
  have hB₁' : 0 ≤ B₁ := (norm_nonneg (V₁ 0)).trans (hB₁ _)
  have hg : Measurable g := (h₁.mul h₂).mul (continuous_e_mul (-(k : ℝ))).measurable
  have hgB (β : ℝ) : ‖g β‖ ≤ B₁ * B₂ := by
    simp only [g, norm_mul, norm_e, mul_one]
    exact mul_le_mul (hB₁ _) (hB₂ _) (norm_nonneg _) hB₁'
  have hgP : Function.Periodic g 1 := by
    intro x
    dsimp [g]
    rw [hP₁, hP₂]
    have he : -(k : ℝ) * (x + 1) = -(k : ℝ) * x + ((-k : ℤ) : ℝ) := by
      push_cast
      ring
    rw [he, e_add_int]
  have hgD (β : ℝ) (hβ : β ≠ 0) (hhalf : |β| ≤ 1 / 2) :
      ‖g β‖ ≤ (C₁ * C₂) * (4 / β ^ 2) := by
    simp only [g, norm_mul, norm_e, mul_one]
    refine (mul_le_mul (hd₁ _ hβ hhalf) (hd₂ _ hβ hhalf)
      (norm_nonneg _) (by positivity)).trans ?_
    rw [div_mul_div_comm, ← sq, sq_abs]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hC₁ hC₂]) (sq_nonneg β)
  have hsplit (α : ℝ) : arcPole r b₁ K Q V₁ α * arcPole r b₂ K Q V₂ α *
      e (-(k : ℝ) * α) = ∑ c ∈ S, a c * atom c α := by
    unfold arcPole
    rw [mul_sum_disjoint_indicator S (voronoiCell K)
      (fun c d _ _ hne => voronoiCell_disjoint hne)]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : α ∈ voronoiCell K c
    · simp only [Set.indicator_of_mem h, atom, g, a, centerFactor, hW₁, hW₂]
      have he : e (-(k : ℝ) * α) = e (-(k : ℝ) * c.val) * e (-(k : ℝ) * (α - c.val)) := by
        rw [← e_add]
        congr 1
        ring
      rw [he]
      ring
    · simp only [Set.indicator_of_notMem h, zero_mul, mul_zero, atom]
  have haI (c : RatCenter) : IntervalIntegrable (fun α => a c * atom c α) volume 0 1 := by
    apply intervalIntegrable_of_measurable_bounded (B := ‖a c‖ * (B₁ * B₂))
      (measurable_const.mul
        ((hg.comp (measurable_id.sub measurable_const)).indicator (voronoiCell_measurable _ _)))
    intro x
    change ‖a c * atom c x‖ ≤ _
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    change ‖(voronoiCell K c).indicator (fun α => g (α - c.val)) x‖ ≤ _
    by_cases h : x ∈ voronoiCell K c
    · rw [Set.indicator_of_mem h]
      exact hgB _
    · rw [Set.indicator_of_notMem h, norm_zero]
      exact (norm_nonneg (g 0)).trans (hgB _)
  change ‖(∫ α in (0 : ℝ)..1, _) - _ * _ * (∫ β in (0 : ℝ)..1, g β)‖ ≤ _
  simp_rw [hsplit, intervalIntegral_finset_sum (fun c _ => haI c), intervalIntegral.integral_const_mul]
  rw [← centerFactor_sum hr hQ hN hk]
  change ‖(∑ c ∈ S, a c * (∫ α in (0 : ℝ)..1, atom c α)) -
    (∑ c ∈ S, a c) * (∫ β in (0 : ℝ)..1, g β)‖ ≤ _
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ c ∈ S, ‖a c * (∫ α in (0 : ℝ)..1, atom c α) -
          a c * (∫ β in (0 : ℝ)..1, g β)‖ := norm_sum_le _ _
    _ ≤ ∑ c ∈ S, (16 * C₁ * C₂ * (K : ℝ)) * (‖a c‖ * (c.q : ℝ)) := by
      apply Finset.sum_le_sum
      intro c hc
      rw [← mul_sub, norm_mul]
      have hcell := cell_completion_single hK (Finset.mem_filter.mp hc).1
        (mul_nonneg hC₁ hC₂) hg hgB hgP hgD
      refine (mul_le_mul_of_nonneg_left hcell (norm_nonneg _)).trans_eq ?_
      ring
    _ = (16 * C₁ * C₂ * (K : ℝ)) * ∑ c ∈ S, ‖a c‖ * (c.q : ℝ) := by rw [Finset.mul_sum]
    _ ≤ (16 * C₁ * C₂ * (K : ℝ)) * (3 * ((r : ℝ) / r.totient)^2 * (Q : ℝ)) :=
      mul_le_mul_of_nonneg_left (centerFactor_norm_sum k) (by positivity)
    _ = _ := by ring

end

end FareyGoldbach.APAsymmetricGoldbach

open MeasureTheory Set
open scoped BigOperators Interval

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

/-- Unwrap a weighted Voronoi cell of the period-one circle and enlarge it to
the whole symmetric interval of the cell's outer Farey radius. -/
theorem voronoiCell_integral_le_outer {K : ℕ} (hK : 2 ≤ K) (c : RatCenter)
    {g : ℝ → ℝ} {B : ℝ} (hg : Measurable g) (hgB : ∀ x, ‖g x‖ ≤ B)
    (hg₀ : ∀ x, 0 ≤ g x) (hper : Function.Periodic g 1) :
    let t : ℝ := 1 / ((c.q : ℝ) * (K : ℝ))
    (∫ α in (0 : ℝ)..1, (voronoiCell K c).indicator (fun x => g (x - c.val)) α) ≤
      ∫ β in (-t)..t, g β := by
  classical
  dsimp only
  let t : ℝ := 1 / ((c.q : ℝ) * (K : ℝ))
  let f := (voronoiCell K c).indicator (fun x => g (x - c.val))
  change (∫ α in (0 : ℝ)..1, f α) ≤ ∫ β in (-t)..t, g β
  have hK₀ : 0 < K := by omega
  have ht₀ : 0 ≤ t := by unfold t; positivity
  have hfper : Function.Periodic f 1 := by
    intro x
    by_cases hx : x ∈ voronoiCell K c
    · have hx' := (voronoiCell_periodic K c x).2 hx
      unfold f
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
      have he : x + 1 - c.val = (x - c.val) + 1 := by ring
      rw [he, hper _]
    · have hx' : x + 1 ∉ voronoiCell K c := fun h => hx ((voronoiCell_periodic K c x).1 h)
      unfold f
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
  have hfmeas : Measurable f :=
    (hg.comp (measurable_id.sub measurable_const)).indicator (voronoiCell_measurable _ _)
  have hB : 0 ≤ B := (norm_nonneg (g 0)).trans (hgB _)
  have hfB (x : ℝ) : ‖f x‖ ≤ B := by
    unfold f
    by_cases h : x ∈ voronoiCell K c
    · rw [Set.indicator_of_mem h]
      exact hgB _
    · rwa [Set.indicator_of_notMem h, norm_zero]
  have hgI : IntervalIntegrable g volume (-t) t := intervalIntegrable_of_measurable_bounded hg hgB
  have hfI : IntervalIntegrable (fun β => f (c.val + β)) volume (-(1 / 2)) (1 / 2) :=
    intervalIntegrable_of_measurable_bounded (hfmeas.comp (measurable_const.add measurable_id))
      (fun x => hfB _)
  let k := (Icc (-t) t).indicator g
  have hkI : IntervalIntegrable k volume (-(1 / 2)) (1 / 2) := by
    apply intervalIntegrable_of_measurable_bounded (hg.indicator measurableSet_Icc) (B := B)
    intro x
    by_cases h : x ∈ Icc (-t) t
    · rw [Set.indicator_of_mem h]
      exact hgB _
    · rwa [Set.indicator_of_notMem h, norm_zero]
  have hp : ∀ β ∈ Icc (-(1 / 2) : ℝ) (1 / 2), f (c.val + β) ≤ k β := by
    intro β hβ
    by_cases hcell : c.val + β ∈ voronoiCell K c
    · have hout := voronoiCell_outer_radius hK₀ hcell
      have he : c.val + β - c.val = β := by ring
      rw [he, abs_wrap_eq_abs_of_abs_le_half (abs_le.mpr hβ)] at hout
      change |β| ≤ t at hout
      have hmem : β ∈ Icc (-t) t := abs_le.mp hout
      rw [show f (c.val + β) = g β by
        change (voronoiCell K c).indicator (fun x => g (x - c.val)) (c.val + β) = g β
        rw [Set.indicator_of_mem hcell, he],
        show k β = g β from Set.indicator_of_mem hmem _]
    · rw [show f (c.val + β) = 0 from Set.indicator_of_notMem hcell _]
      exact Set.indicator_nonneg (fun x _ => hg₀ x) _
  rw [intervalIntegral_shift_symm hfper c.val]
  refine (intervalIntegral.integral_mono_on (by norm_num) hfI hkI hp).trans ?_
  have ht : -t ≤ t := by linarith
  rw [intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
    intervalIntegral.integral_of_le ht]
  change (∫ β in Ioc (-(1 / 2 : ℝ)) (1 / 2), (Icc (-t) t).indicator g β) ≤
    ∫ β in Ioc (-t) t, g β
  rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    ← integral_Icc_eq_integral_Ioc]
  have hgIcc : IntegrableOn g (Icc (-t) t) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hgI
  apply setIntegral_mono_set hgIcc
  · exact Filter.Eventually.of_forall hg₀
  · exact ae_of_all _ (fun _ hx => hx.1)

end

end FareyGoldbach.APAsymmetricGoldbach

open MeasureTheory Set
open scoped BigOperators Interval

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

private theorem major_arcPole_at {r b K H : ℕ} {V : ℝ → ℂ} {α : ℝ}
    {c : RatCenter} (hc : c ∈ centers K) (ha : α ∈ voronoiCell K c) (hH : c.q ≤ H) :
    arcPole r b K H V α = modelCoeff r b c * V (wrap (α - c.val)) := by
  classical
  unfold arcPole
  rw [Finset.sum_eq_single c, Set.indicator_of_mem ha]
  · intro y _ hy
    exact Set.indicator_of_notMem (fun hn => Set.disjoint_left.mp (voronoiCell_disjoint hy) hn ha) _
  · intro h
    exact (h (Finset.mem_filter.mpr ⟨hc, hH⟩)).elim

private def majorCellVariance (r b : ℕ) (B V : ℝ → ℂ) (c : RatCenter) (β : ℝ) : ℝ :=
  ‖B (c.val + β) - modelCoeff r b c * V β‖ ^ 2

private theorem majorMoment_cell_identity {r b₁ b₂ K Q : ℕ} (hK : 0 < K)
    (A B V₁ V₂ : ℝ → ℂ) (hV₁ : ∀ β, V₁ (wrap β) = V₁ β)
    (hV₂ : ∀ β, V₂ (wrap β) = V₂ β) (α : ℝ) :
    ‖(actualProductData r b₁ b₂ K Q A B V₁ V₂).majorLong α‖ ^ 2 =
      ∑ c ∈ arcCenters K Q, (voronoiCell K c).indicator
        (fun x => ‖modelCoeff r b₁ c‖ ^ 2 * (‖V₁ (x - c.val)‖ ^ 2 *
          majorCellVariance r b₂ B V₂ c (x - c.val))) α := by
  classical
  let d := actualProductData r b₁ b₂ K Q A B V₁ V₂
  obtain ⟨c, hc, ha⟩ := voronoiCell_cover K hK α
  have hci := mem_centers_iff.mp hc
  change ‖d.majorLong α‖ ^ 2 = _
  by_cases hq : c.q ≤ Q
  · have hcr : c ∈ arcCenters K Q := Finset.mem_filter.mpr ⟨hc, hq⟩
    have hmem : α ∈ d.retained := ⟨c, hcr, ha⟩
    rw [ProductArcData.majorLong, Set.indicator_of_mem hmem, Finset.sum_eq_single c,
      Set.indicator_of_mem ha]
    · change ‖arcPole r b₁ K K V₁ α * (B α - arcPole r b₂ K K V₂ α)‖ ^ 2 = _
      rw [major_arcPole_at hc ha hci, major_arcPole_at hc ha hci, hV₁, hV₂]
      unfold majorCellVariance
      rw [show c.val + (α - c.val) = α by ring]
      simp only [norm_mul, mul_pow, mul_assoc]
    · intro j _ hj
      exact Set.indicator_of_notMem (fun h => Set.disjoint_left.mp (voronoiCell_disjoint hj) h ha) _
    · intro h
      exact (h hcr).elim
  · have hnot (j : RatCenter) (hj : j ∈ arcCenters K Q) : α ∉ voronoiCell K j := by
      by_cases he : j = c
      · subst j
        exact (hq (Finset.mem_filter.mp hj).2).elim
      · exact fun h => Set.disjoint_left.mp (voronoiCell_disjoint he) h ha
    have hn : α ∉ d.retained := by
      rintro ⟨j, hj, hja⟩
      exact hnot j hj hja
    rw [ProductArcData.majorLong, Set.indicator_of_notMem hn, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact (Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (hnot j hj) _).symm

/-- Major residual mass splits into the exact disjoint cells and is bounded by
the corresponding symmetric-band integrals. The coefficient is retained
before summing over numerators of a fixed denominator. -/
theorem majorMoment_le_cellSum {r b₁ b₂ K Q : ℕ} (hK : 2 ≤ K)
    (A B V₁ V₂ : ℝ → ℂ) (hV₁w : ∀ β, V₁ (wrap β) = V₁ β)
    (hV₂w : ∀ β, V₂ (wrap β) = V₂ β)
    (hB : Continuous B) (hV₁ : Continuous V₁) (hV₂ : Continuous V₂)
    (hB₁ : Function.Periodic B 1) (hV₁₁ : Function.Periodic V₁ 1)
    (hV₂₁ : Function.Periodic V₂ 1)
    {D D₁ D₂ : ℝ} (hBD : ∀ β, ‖B β‖ ≤ D) (hV₁D : ∀ β, ‖V₁ β‖ ≤ D₁)
    (hV₂D : ∀ β, ‖V₂ β‖ ≤ D₂) :
    (∫ α in (0 : ℝ)..1, ‖(actualProductData r b₁ b₂ K Q A B V₁ V₂).majorLong α‖ ^ 2) ≤
      ∑ c ∈ arcCenters K Q, ‖modelCoeff r b₁ c‖ ^ 2 *
        (∫ β in (- (1 / ((c.q : ℝ) * K)))..(1 / ((c.q : ℝ) * K)),
          ‖V₁ β‖ ^ 2 * ‖B (c.val + β) - modelCoeff r b₂ c * V₂ β‖ ^ 2) := by
  classical
  let f (c : RatCenter) (β : ℝ) := ‖V₁ β‖ ^ 2 * majorCellVariance r b₂ B V₂ c β
  let F (c : RatCenter) (α : ℝ) := (voronoiCell K c).indicator
    (fun x => ‖modelCoeff r b₁ c‖ ^ 2 * f c (x - c.val)) α
  have h₀ (c : RatCenter) (β : ℝ) : 0 ≤ f c β := by dsimp [f, majorCellVariance]; positivity
  have hcont (c : RatCenter) : Continuous (f c) := by
    unfold f majorCellVariance
    fun_prop
  have hper (c : RatCenter) : Function.Periodic (f c) 1 := by
    intro β
    dsimp [f, majorCellVariance]
    rw [show c.val + (β + 1) = (c.val + β) + 1 by ring,
      hV₁₁ β, hB₁ (c.val + β), hV₂₁ β]
  let cap (c : RatCenter) := D₁ ^ 2 * (D + ‖modelCoeff r b₂ c‖ * D₂) ^ 2
  have hcap (c : RatCenter) (β : ℝ) : ‖f c β‖ ≤ cap c := by
    rw [Real.norm_eq_abs, abs_of_nonneg (h₀ c β)]
    have h : ‖B (c.val + β) - modelCoeff r b₂ c * V₂ β‖ ≤
        D + ‖modelCoeff r b₂ c‖ * D₂ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      exact add_le_add (hBD _) (mul_le_mul_of_nonneg_left (hV₂D _) (norm_nonneg _))
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hV₁D β) 2)
      (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _) (sq_nonneg _)
  have hFmeas (c : RatCenter) : Measurable (F c) := by
    exact (measurable_const.mul ((hcont c).measurable.comp
      (measurable_id.sub measurable_const))).indicator (voronoiCell_measurable _ _)
  have hFcap (c : RatCenter) (α : ℝ) : ‖F c α‖ ≤ ‖modelCoeff r b₁ c‖ ^ 2 * cap c := by
    by_cases hmem : α ∈ voronoiCell K c
    · unfold F
      rw [Set.indicator_of_mem hmem, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hcap c _) (sq_nonneg _)
    · unfold F
      rw [Set.indicator_of_notMem hmem, norm_zero]
      positivity
  have hFint (c : RatCenter) : IntervalIntegrable (F c) volume 0 1 :=
    intervalIntegrable_of_measurable_bounded (hFmeas c) (hFcap c)
  calc
    _ = ∫ α in (0 : ℝ)..1, ∑ c ∈ arcCenters K Q, F c α := by
      apply intervalIntegral.integral_congr
      intro α _
      exact majorMoment_cell_identity (show 0 < K by omega) A B V₁ V₂ hV₁w hV₂w α
    _ = ∑ c ∈ arcCenters K Q, ∫ α in (0 : ℝ)..1, F c α :=
      intervalIntegral.integral_finsetSum (fun c _ => hFint c)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro c _
      have hF (α : ℝ) : F c α = ‖modelCoeff r b₁ c‖ ^ 2 *
          (voronoiCell K c).indicator (fun x => f c (x - c.val)) α := by
        by_cases hmem : α ∈ voronoiCell K c <;> simp [F, hmem]
      simp_rw [hF, intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (voronoiCell_integral_le_outer hK c (hcont c).measurable (hcap c) (h₀ c) (hper c))
        (sq_nonneg _)

end

end FareyGoldbach.APAsymmetricGoldbach

open MeasureTheory Set
open scoped BigOperators Interval

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

private theorem norm_sq_modelCoefficient {r b : ℕ} {c : RatCenter}
    (h : Nat.Coprime c.q r) :
    ‖modelCoeff r b c‖ ^ 2 = ((r : ℝ) / r.totient) ^ 2 *
      (ArithmeticFunction.moebius c.q : ℝ) ^ 2 / (c.q.totient : ℝ) ^ 2 := by
  unfold modelCoeff
  rw [ite_eq_left h]
  simp only [norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_div, Complex.norm_natCast, Complex.norm_intCast]
  rw [abs_of_nonneg (Nat.cast_nonneg r), abs_of_nonneg (Nat.cast_nonneg r.totient),
    mul_pow]
  simp only [div_pow, sq_abs, mul_div_assoc]

set_option maxHeartbeats 1200000 in
/-- Sum the actual major residual by denominator, use all its reduced
numerators in the cumulative variance, and apply the annular energy bound. -/
theorem majorMoment_le_of_numeratorVariance {r b₁ b₂ K Q : ℕ} {m A₀ C : ℝ}
    (hK : 2 ≤ K) (hQ : Q ≤ K) (hm : 0 < m) (hmK : (K : ℝ) ^ 2 ≤ m)
    (hA₀ : 0 ≤ A₀) (hC : 0 ≤ C)
    (A B V₁ V₂ : ℝ → ℂ) (hV₁w : ∀ β, V₁ (wrap β) = V₁ β)
    (hV₂w : ∀ β, V₂ (wrap β) = V₂ β)
    (hB : Continuous B) (hV₁ : Continuous V₁) (hV₂ : Continuous V₂)
    (hB₁ : Function.Periodic B 1) (hV₁₁ : Function.Periodic V₁ 1)
    (hV₂₁ : Function.Periodic V₂ 1)
    {D D₁ D₂ : ℝ} (hBD : ∀ β, ‖B β‖ ≤ D) (hV₁D : ∀ β, ‖V₁ β‖ ≤ D₁)
    (hV₂D : ∀ β, ‖V₂ β‖ ≤ D₂)
    (hsmall : ∀ β : ℝ, |β| ≤ 1 / 2 → ‖V₁ β‖ ^ 2 ≤ A₀ * m ^ 2)
    (hlarge : ∀ β : ℝ, β ≠ 0 → |β| ≤ 1 / 2 → ‖V₁ β‖ ^ 2 ≤ A₀ / β ^ 2)
    (hvariance : ∀ q : ℕ, 1 ≤ q → q ≤ Q → ∀ s : ℝ, 1 / m ≤ s → s ≤ 1 / 2 →
      (∑ a ∈ coprimeClasses q, ∫ β in (-s)..s,
        ‖B ((a : ℝ) / q + β) - numeratorModelCoeff r b₂ q a * V₂ β‖ ^ 2) ≤
          C * (q : ℝ) * s) :
    (∫ α in (0 : ℝ)..1, ‖(actualProductData r b₁ b₂ K Q A B V₁ V₂).majorLong α‖ ^ 2) ≤
      5 * A₀ * C * ((r : ℝ) / r.totient) ^ 2 * m *
        ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q r),
          (q : ℝ) * (ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 := by
  classical
  refine (majorMoment_le_cellSum hK A B V₁ V₂ hV₁w hV₂w hB hV₁ hV₂ hB₁ hV₁₁ hV₂₁
    hBD hV₁D hV₂D).trans ?_
  let S := arcCenters K Q
  let T := (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q r)
  let F := S.filter fun c => c.q ∈ T
  let u (c : RatCenter) : ℝ := 1 / ((c.q : ℝ) * K)
  let J (c : RatCenter) : ℝ := ‖modelCoeff r b₁ c‖ ^ 2 * (∫ β in (-u c)..(u c),
    ‖V₁ β‖ ^ 2 * ‖B (c.val + β) - modelCoeff r b₂ c * V₂ β‖ ^ 2)
  have htrim : (∑ c ∈ S, J c) = ∑ c ∈ F, J c := by
    symm
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c hc
    split_ifs with h
    · rfl
    · have hn : ¬Nat.Coprime c.q r := fun hc' =>
        h (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨c.q_pos, (Finset.mem_filter.mp hc).2⟩, hc'⟩)
      simp [J, modelCoeff, hn]
  change (∑ c ∈ S, J c) ≤ _
  rw [htrim, ← Finset.sum_fiberwise_of_maps_to (s := F) (t := T) (g := fun c : RatCenter => c.q)
       (fun c hc => (Finset.mem_filter.mp hc).2), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
  have hcop := (Finset.mem_filter.mp hq).2
  let t : ℝ := 1 / ((q : ℝ) * K)
  let V (a : ℕ) (β : ℝ) : ℝ := ‖B ((a : ℝ) / q + β) - numeratorModelCoeff r b₂ q a * V₂ β‖ ^ 2
  let w : ℝ := ((r : ℝ) / r.totient) ^ 2 * (ArithmeticFunction.moebius q : ℝ) ^ 2 /
    (q.totient : ℝ) ^ 2
  have hsum : (∑ c ∈ F.filter (fun c => c.q = q), J c) =
      w * (∑ a ∈ coprimeClasses q, ∫ β in (-t)..t, ‖V₁ β‖ ^ 2 * V a β) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun c _ => c.a) ?_ ?_ ?_ ?_
    · intro c hc
      have he : c.q = q := (Finset.mem_filter.mp hc).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (he ▸ c.a_lt), he ▸ c.coprime⟩
    · intro c₁ h₁ c₂ h₂ he
      exact RatCenter.ext he ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
    · intro a ha
      obtain ⟨ha₁, ha₂⟩ := Finset.mem_filter.mp ha
      let c : RatCenter := ⟨a, q, hqI.1, Finset.mem_range.mp ha₁, ha₂⟩
      have hc : c ∈ centers K := mem_centers_iff.mpr (hqI.2.trans hQ)
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hc, hqI.2⟩, hq⟩, rfl⟩, rfl⟩
    · intro c hc
      have he : c.q = q := (Finset.mem_filter.mp hc).2
      have hc' : Nat.Coprime c.q r := he.symm ▸ hcop
      have hu : u c = t := by simp [u, t, he]
      have hv : c.val = (c.a : ℝ) / q := by simp [RatCenter.val, he]
      have hcoeff := (numeratorModelCoeff_eq_modelCoeff r b₂ c).symm
      rw [he] at hcoeff
      unfold J V
      rw [norm_sq_modelCoefficient hc', he, hu, hv, hcoeff]
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hqI.1
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hqKr : (q : ℝ) ≤ K := by exact_mod_cast hqI.2.trans hQ
  have hqK₀ : 0 < (q : ℝ) * K := by positivity
  have ht : 1 / m ≤ t := div_le_div_of_nonneg_left (by norm_num) hqK₀
    ((mul_le_mul_of_nonneg_right hqKr (by positivity : (0 : ℝ) ≤ K)).trans_eq (sq _).symm |>.trans hmK)
  have hth : t ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  let g (β : ℝ) := ∑ a ∈ coprimeClasses q, V a β
  have hV (a : ℕ) : Continuous (V a) := by unfold V; fun_prop
  have hg : Continuous g := continuous_finsetSum _ (fun a _ => hV a)
  have hg₀ : ∀ x ∈ Icc (-t) t, 0 ≤ g x := fun x _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hvar (s : ℝ) (hs₁ : 1 / m ≤ s) (hs₂ : s ≤ t) : (∫ β in (-s)..s, g β) ≤ C * q * s := by
    unfold g
    rw [intervalIntegral.integral_finsetSum (fun a _ => (hV a).intervalIntegrable _ _)]
    exact hvariance q hqI.1 hqI.2 s hs₁ (hs₂.trans hth)
  have hk : Continuous (fun x => ‖V₁ x‖ ^ 2) := hV₁.norm.pow 2
  have hb (x : ℝ) (hx : x ∈ Icc (-t) t) : |x| ≤ 1 / 2 := (abs_le.mpr hx).trans hth
  have hbound := majorArc_energy_le_of_cumulative hm ht
      (mul_nonneg hC (Nat.cast_nonneg q)) hA₀ hg₀ (hg.intervalIntegrable _ _)
      ((hk.mul hg).intervalIntegrable _ _) hvar
      (fun x hx => hsmall x (hb x hx)) (fun x hx hne => hlarge x hne (hb x hx))
  have hrew : (∑ a ∈ coprimeClasses q, ∫ β in (-t)..t, ‖V₁ β‖ ^ 2 * V a β) =
        ∫ β in (-t)..t, ‖V₁ β‖ ^ 2 * g β := by
    unfold g
    simp_rw [Finset.mul_sum]
    exact (intervalIntegral.integral_finsetSum (fun a _ => (hk.mul (hV a)).intervalIntegrable _ _)).symm
  rw [hsum, hrew]
  refine (mul_le_mul_of_nonneg_left hbound (by unfold w; positivity)).trans_eq ?_
  unfold w
  ring

end

end FareyGoldbach.APAsymmetricGoldbach

open MeasureTheory Set
open scoped BigOperators Interval

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

private theorem p8_longWeight_le_index (n : ℕ) : |primeWeight n| ≤ (n : ℝ) := by
  rw [abs_of_nonneg (primeWeight_nonneg _)]
  unfold primeWeight
  split
  · rename_i hp
    exact (Real.log_le_sub_one_of_pos (by exact_mod_cast hp.pos)).trans (by linarith)
  · positivity

set_option maxHeartbeats 1200000 in
/-- The major row for the actual damped prime series and lattice poles. The
short kernel cap and reciprocal envelope are one-factor bounds, while the
numerator variance is obtained from the primitive long analytic input. -/
theorem majorMoment_weighted_le {step : SmoothCutoffStep} {bump : SmoothInteriorBump}
    (inp : ShortLongAnalyticInputs step bump) (hGRH : DirichletGRH)
    (P : ReducedPair) {K Q : ℕ} {X M A₀ : ℝ} (range : ProductRange P.r K Q X M)
    (w : ℝ → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) (hA₀ : 0 ≤ A₀)
    (hsmall : ∀ β : ℝ, |β| ≤ 1 / 2 →
      ‖weightedProgression P.r P.b₁ X (fun n => w ((n : ℝ) / M)) β‖ ^ 2 ≤ A₀ * (M / P.r) ^ 2)
    (hlarge : ∀ β : ℝ, β ≠ 0 → |β| ≤ 1 / 2 →
      ‖weightedProgression P.r P.b₁ X (fun n => w ((n : ℝ) / M)) β‖ ^ 2 ≤ A₀ / β ^ 2) :
    let A := weightedProgression P.r P.b₁ X (fun n => primeWeight n * w ((n : ℝ) / M))
    let B := weightedProgression P.r P.b₂ X primeWeight
    let V₁ := weightedProgression P.r P.b₁ X (fun n => w ((n : ℝ) / M))
    let V₂ := weightedProgression P.r P.b₂ X (fun _ => 1)
    let E := 2 * inp.longConstant + 4 * (1 + 2 * (dampedPrimePowerConstant + 8 * (2 : ℝ) ^ 16)) ^ 2
    (∫ α in (0 : ℝ)..1, ‖(actualProductData P.r P.b₁ P.b₂ K Q A B V₁ V₂).majorLong α‖ ^ 2) ≤
      (5 * A₀ * E) * ((P.r : ℝ) / P.r.totient) ^ 2 * X * (Real.log X) ^ 2 * (M / P.r) *
        ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q P.r),
          (q : ℝ) * (ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 := by
  dsimp only
  let m : ℝ := M / P.r
  let E := 2 * inp.longConstant + 4 * (1 + 2 * (dampedPrimePowerConstant + 8 * (2 : ℝ) ^ 16)) ^ 2
  let u : ℕ → ℝ := fun n => w ((n : ℝ) / M)
  let v : ℕ → ℝ := fun _ => 1
  have hX : 0 < X := by linarith [range.Xlarge]
  have hM : 0 < M := by linarith [range.Mpos]
  have hr : (0 : ℝ) < P.r := by exact_mod_cast range.rpos
  have hm : 0 < m := div_pos hM hr
  have hK : 2 ≤ K := range.Qpos.trans range.Qbound
  have hk : (K : ℝ) ≤ Real.sqrt m := range.centerOrder ▸ Nat.floor_le (Real.sqrt_nonneg _)
  have hmK : (K : ℝ) ^ 2 ≤ m :=
    (pow_le_pow_left₀ (Nat.cast_nonneg K) hk 2).trans_eq (Real.sq_sqrt hm.le)
  have hPrime (n : ℕ) (_ : 0 < n) : |primeWeight n| ≤ 1 * (n : ℝ) := by
    rw [one_mul]
    exact p8_longWeight_le_index n
  have hu (n : ℕ) (hn : 0 < n) : |u n| ≤ 1 * (n : ℝ) := by
    have hh := hw ((n : ℝ) / M)
    change |w ((n : ℝ) / M)| ≤ 1 * (n : ℝ)
    rw [abs_of_nonneg hh.1, one_mul]
    exact hh.2.trans (by exact_mod_cast hn)
  have hv (n : ℕ) (hn : 0 < n) : |v n| ≤ 1 * (n : ℝ) := by
    change |(1 : ℝ)| ≤ 1 * (n : ℝ)
    rw [abs_one, one_mul]
    exact_mod_cast hn
  have hC : 0 ≤ E * X * (Real.log X) ^ 2 := by
    have := inp.longConstant_pos
    unfold E
    positivity
  have hvar (q : ℕ) (hq : 1 ≤ q) (hqQ : q ≤ Q) (s : ℝ) (hs : 1 / m ≤ s) (ht : s ≤ 1 / 2) :
      (∑ a ∈ coprimeClasses q, ∫ β in (-s)..s,
        ‖weightedProgression P.r P.b₂ X primeWeight ((a : ℝ) / q + β) -
          numeratorModelCoeff P.r P.b₂ q a * weightedProgression P.r P.b₂ X v β‖ ^ 2) ≤
          (E * X * (Real.log X) ^ 2) * (q : ℝ) * s := by
    have hq₀ : 0 < q := hq
    let : NeZero (P.r * q) := ⟨(Nat.mul_pos range.rpos hq₀).ne'⟩
    have hqK := hqQ.trans range.Qbound
    have hkR : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    have hqm : (q : ℝ) ≤ m := calc
      _ ≤ (K : ℝ) := by exact_mod_cast hqK
      _ ≤ (K : ℝ) ^ 2 := by nlinarith
      _ ≤ m := hmK
    have hrq : ((P.r * q : ℕ) : ℝ) ≤ M := by
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left hqm hr.le).trans_eq (by dsimp [m]; field_simp)
    have hs' : (P.r : ℝ) / M ≤ s := by
      convert hs using 1
      dsimp [m]
      field_simp
    have hin := longNumeratorVariance_actual_le inp hGRH range.rpos hq₀ P.hb₂ P.hc₂
      range.Xlarge range.Mpos range.Mbound range.centerOrder hqK hrq hs' ht
    refine hin.trans_eq ?_
    dsimp [E]
    ring
  have hmain := majorMoment_le_of_numeratorVariance (b₁ := P.b₁) hK range.Qbound hm hmK hA₀ hC
    (weightedProgression P.r P.b₁ X (fun n => primeWeight n * u n))
    (weightedProgression P.r P.b₂ X primeWeight) (weightedProgression P.r P.b₁ X u)
    (weightedProgression P.r P.b₂ X v) (weightedProgression_wrap P.r P.b₁ X u)
    (weightedProgression_wrap P.r P.b₂ X v) (weightedProgression_continuous hX hPrime)
    (weightedProgression_continuous hX hu) (weightedProgression_continuous hX hv)
    (weightedProgression_periodic P.r P.b₂ X primeWeight) (weightedProgression_periodic P.r P.b₁ X u)
    (weightedProgression_periodic P.r P.b₂ X v) (weightedProgression_norm_bound hX hPrime)
    (weightedProgression_norm_bound hX hu) (weightedProgression_norm_bound hX hv) hsmall hlarge hvar
  refine hmain.trans_eq ?_
  ring

end

end FareyGoldbach.APAsymmetricGoldbach

open MeasureTheory
open scoped BigOperators

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

def shortPrimeEndpoint (P : ReducedPair) (X M : ℝ) (w : ℝ → ℝ) : ℝ → ℂ :=
  weightedProgression P.r P.b₁ X (fun n => primeWeight n * w ((n : ℝ) / M))

def longPrimeEndpoint (P : ReducedPair) (X : ℝ) : ℝ → ℂ :=
  weightedProgression P.r P.b₂ X primeWeight

def shortPoleKernel (P : ReducedPair) (X M : ℝ) (w : ℝ → ℝ) : ℝ → ℂ :=
  weightedProgression P.r P.b₁ X (fun n => w ((n : ℝ) / M))

def longPoleKernel (P : ReducedPair) (X : ℝ) : ℝ → ℂ :=
  weightedProgression P.r P.b₂ X (fun _ => 1)

def weightedArcData (P : ReducedPair) (X M : ℝ) (K Q : ℕ) (w : ℝ → ℝ) : ProductArcData :=
  actualProductData P.r P.b₁ P.b₂ K Q
    (shortPrimeEndpoint P X M w) (longPrimeEndpoint P X)
    (shortPoleKernel P X M w) (longPoleKernel P X)

def densitySquare (r : ℕ) : ℝ := ((r : ℝ) / r.totient) ^ 2

private theorem arcPole_meas (r b K Q : ℕ) {V : ℝ → ℂ} (hV : Measurable V) :
    Measurable (arcPole r b K Q V) := by
  unfold arcPole
  apply Finset.measurable_sum
  intro c _
  exact (measurable_const.mul
    (hV.comp (measurable_wrap.comp (measurable_id.sub measurable_const)))).indicator
      (voronoiCell_measurable _ _)

private theorem arcPole_bounded (r b K Q : ℕ) {V : ℝ → ℂ} {B : ℝ}
    (hV : ∀ x, ‖V x‖ ≤ B) :
    ∃ C : ℝ, ∀ x, ‖arcPole r b K Q V x‖ ≤ C := by
  classical
  have hB : 0 ≤ B := (norm_nonneg _).trans (hV 0)
  refine ⟨∑ c ∈ arcCenters K Q, ‖modelCoeff r b c‖ * B, ?_⟩
  intro α
  unfold arcPole
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  by_cases h : α ∈ voronoiCell K c
  · rw [Set.indicator_of_mem h, norm_mul]
    exact mul_le_mul_of_nonneg_left (hV _) (norm_nonneg _)
  · rw [Set.indicator_of_notMem h, norm_zero]
    positivity

private theorem realWeight_bound {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1) :
    ∀ n : ℕ, 0 < n → |a n| ≤ (1 : ℝ) * n := by
  intro n hn
  rw [abs_of_nonneg (ha n).1, one_mul]
  exact (ha n).2.trans (by exact_mod_cast hn)

private theorem primeFactor_bound {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1) :
    ∀ n : ℕ, 0 < n → |primeWeight n * a n| ≤ (1 : ℝ) * n := by
  intro n hn
  rw [abs_of_nonneg (mul_nonneg (primeWeight_nonneg _) (ha n).1), one_mul]
  have hprime : primeWeight n ≤ n := by
    unfold primeWeight
    split
    · exact (Real.log_le_sub_one_of_pos (by exact_mod_cast hn)).trans (by linarith)
    · positivity
  exact (mul_le_of_le_one_right (primeWeight_nonneg _) (ha n).2).trans hprime

private theorem target_above_residues {P : ReducedPair} {X M : ℝ} {K Q N : ℕ}
    (range : ProductRange P.r K Q X M) (hN : N ∈ targets P X) :
    P.b₁ + P.b₂ ≤ N := by
  have hX₀ : 0 ≤ X := by linarith [range.Xlarge]
  have hr : (0 : ℝ) < P.r := by exact_mod_cast P.hr
  have hM : 0 ≤ M := by linarith [range.Mpos]
  have hfloor : (K : ℝ) ≤ Real.sqrt (M / P.r) := by
    rw [range.centerOrder]
    exact Nat.floor_le (by positivity)
  have hK : (2 : ℝ) ≤ K := by exact_mod_cast range.Qpos.trans range.Qbound
  have hm₁ : (2 : ℝ) ≤ Real.sqrt (M / P.r) := hK.trans hfloor
  have hm₂ : 4 ≤ M / (P.r : ℝ) := by
    nlinarith [Real.sq_sqrt (div_nonneg hM hr.le)]
  have hm₃ := (le_div_iff₀ hr).mp hm₂
  have hb₁ : (P.b₁ : ℝ) < P.r := by exact_mod_cast P.hb₁
  have hb₂ : (P.b₂ : ℝ) < P.r := by exact_mod_cast P.hb₂
  have hX := (mem_targets hX₀).mp hN
  have : (P.b₁ : ℝ) + P.b₂ ≤ N := by linarith [range.Mbound, hX.1]
  exact_mod_cast this

private def outputIndex (P : ReducedPair) (N : ℕ) : ℕ :=
  (N - (P.b₁ + P.b₂)) / P.r

private theorem outputIndex_eq {P : ReducedPair} {N : ℕ}
    (hN : P.b₁ + P.b₂ ≤ N) (hmod : N ≡ P.b₁ + P.b₂ [MOD P.r]) :
    P.r * outputIndex P N + P.b₁ + P.b₂ = N := by
  have hd : P.r ∣ N - (P.b₁ + P.b₂) :=
    Nat.modEq_iff_dvd' hN |>.mp hmod.symm
  dsimp [outputIndex]
  rw [Nat.mul_div_cancel' hd]
  omega

private theorem unitCoeff_product_difference (F A B U V : ℝ → ℂ) (k : ℕ)
    (hF : ∀ α, F α = A α * B α - U α * V α)
    (hAB : IntervalIntegrable (fun α => A α * B α * e (-(k : ℝ) * α)) volume 0 1)
    (hUV : IntervalIntegrable (fun α => U α * V α * e (-(k : ℝ) * α)) volume 0 1) :
    (∫ α in (0 : ℝ)..1, F α * e (-(k : ℝ) * α)) =
      (∫ α in (0 : ℝ)..1, A α * B α * e (-(k : ℝ) * α)) -
      (∫ α in (0 : ℝ)..1, U α * V α * e (-(k : ℝ) * α)) := by
  calc
    _ = ∫ α in (0 : ℝ)..1,
        (A α * B α * e (-(k : ℝ) * α)) - (U α * V α * e (-(k : ℝ) * α)) := by
      apply intervalIntegral.integral_congr
      intro α _
      change F α * e (-(k : ℝ) * α) = A α * B α * e (-(k : ℝ) * α) -
        U α * V α * e (-(k : ℝ) * α)
      rw [hF α, sub_mul]
    _ = _ := intervalIntegral.integral_sub hAB hUV

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Completion of the actual two weighted prime factors, with the
integer-frequency orthogonality and the singular truncation evaluated. -/
theorem weightedArcExpansion_of_moments {P : ReducedPair} {X M D C C₁ C₂ : ℝ}
    {K Q : ℕ} {w : ℝ → ℝ}
    (range : ProductRange P.r K Q X M)
    (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hw : ∀ t, 0 ≤ w t ∧ w t ≤ 1)
    (hd₁ : ∀ β : ℝ, β ≠ 0 → |β| ≤ 1 / 2 → ‖shortPoleKernel P X M w β‖ ≤ C₁ / |β|)
    (hd₂ : ∀ β : ℝ, β ≠ 0 → |β| ≤ 1 / 2 → ‖longPoleKernel P X β‖ ≤ C₂ / |β|)
    (hMom : ProductMomentBounds (weightedArcData P X M K Q w) P.r Q X M D C C C C C) :
    ∃ err : ℕ → ℝ,
      (∀ N ∈ targets P X,
        |weightedPrimeCount P M w N -
          densitySquare P.r * arithmeticKernel P M w N * (singularTrunc P.r N Q).re -
          err N| ≤ Real.exp 2 * (48 * C₁ * C₂ * densitySquare P.r * K * Q)) ∧
      (∑ N ∈ targets P X, err N ^ 2) ≤
        Real.exp 4 * (3 * (C * C * majorRow P.r Q X M +
          C * C * (D ^ 2 * mixedRow P.r X M) + C * C * omittedRow P.r Q X)) *
            budgetNormalizer P.r X M := by
  classical
  let A := shortPrimeEndpoint P X M w
  let B := longPrimeEndpoint P X
  let V₁ := shortPoleKernel P X M w
  let V₂ := longPoleKernel P X
  let U₁ := arcPole P.r P.b₁ K Q V₁
  let U₂ := arcPole P.r P.b₂ K Q V₂
  let d := weightedArcData P X M K Q w
  let Ix := targets P X
  let J := Ix.image (outputIndex P)
  let n (k : ℕ) := P.r * k + P.b₁ + P.b₂
  let g (k : ℕ) := ∫ α in (0 : ℝ)..1, A α * B α * e (-(k : ℝ) * α)
  let t (k : ℕ) := ∫ α in (0 : ℝ)..1, U₁ α * U₂ α * e (-(k : ℝ) * α)
  let shape (k : ℕ) := densitySquare P.r * arithmeticKernel P M w (n k) *
    (singularTrunc P.r (n k) Q).re
  have hX : 0 < X := by linarith [range.Xlarge]
  have ha (N : ℕ) (hN : N ∈ Ix) : n (outputIndex P N) = N :=
    outputIndex_eq (target_above_residues range hN)
      ((mem_targets hX.le).mp hN).2.2.2
  have hJ (k : ℕ) (hk : k ∈ J) : n k ∈ Ix := by
    obtain ⟨N, hN, rfl⟩ := Finset.mem_image.mp hk
    rwa [ha N hN]
  have hkn (k : ℕ) : k ≤ n k := by
    have hm : k ≤ P.r * k := by
      simpa using Nat.mul_le_mul_right k (show 1 ≤ P.r from P.hr)
    unfold n
    omega
  have hJrange : J ⊆ Finset.range (⌊2 * X⌋₊ + 1) := by
    intro k hk
    have hn := ((mem_targets hX.le).mp (hJ k hk)).2.1
    have hh : n k ≤ ⌊2 * X⌋₊ := (Nat.le_floor_iff (by positivity)).mpr hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((hkn k).trans hh))
  have hA₀ : Continuous A :=
    weightedProgression_continuous hX (primeFactor_bound (fun _ => hw _))
  have hB₀ : Continuous B := weightedProgression_continuous hX
    (u := primeWeight) (C := 1) (by simpa using primeFactor_bound (a := fun _ => 1) (by simp))
  have hV₁ : Continuous V₁ := weightedProgression_continuous hX (realWeight_bound (fun _ => hw _))
  have hV₂ : Continuous V₂ := weightedProgression_continuous hX (realWeight_bound (a := fun _ => 1) (by simp))
  have hvb₁ := weightedProgression_norm_bound (r := P.r) (b := P.b₁) hX
    (realWeight_bound (a := fun n => w ((n : ℝ) / M)) (fun n => hw ((n : ℝ) / M)))
  have hvb₂ := weightedProgression_norm_bound (r := P.r) (b := P.b₂)
    (u := fun _ => 1) hX (realWeight_bound (by simp))
  have hAb := weightedProgression_norm_bound (r := P.r) (b := P.b₁) hX
    (primeFactor_bound (a := fun n => w ((n : ℝ) / M)) (fun n => hw ((n : ℝ) / M)))
  have hBb := weightedProgression_norm_bound (r := P.r) (b := P.b₂) (u := primeWeight)
    hX (C := 1) (by simpa using primeFactor_bound (a := fun _ => 1) (by simp))
  obtain ⟨BU₁, hU₁⟩ := arcPole_bounded P.r P.b₁ K Q hvb₁
  obtain ⟨BU₂, hU₂⟩ := arcPole_bounded P.r P.b₂ K Q hvb₂
  have hU₁m : Measurable U₁ := arcPole_meas P.r P.b₁ K Q hV₁.measurable
  have hU₂m : Measurable U₂ := arcPole_meas P.r P.b₂ K Q hV₂.measurable
  have hK : 2 ≤ K := range.Qpos.trans range.Qbound
  have hre (α : ℝ) : d.residual α = A α * B α - U₁ α * U₂ α := by
    exact congrArg (fun z => A α * B α - z)
      (retained_product_eq P.r P.b₁ P.b₂ K Q (by omega) range.Qbound A B V₁ V₂ α)
  have hdm : Measurable d.residual := by
    rw [show d.residual = (fun α => A α * B α - U₁ α * U₂ α) from funext hre]
    exact (hA₀.measurable.mul hB₀.measurable).sub (hU₁m.mul hU₂m)
  have hdb : ∃ Cb : ℝ, ∀ α, ‖d.residual α‖ ≤ Cb := by
    refine ⟨(∑' n : ℕ, ‖weightedProgressionTerm P.r P.b₁ X (fun n => primeWeight n * w ((n : ℝ) / M)) n‖) *
      (∑' n : ℕ, ‖weightedProgressionTerm P.r P.b₂ X primeWeight n‖) + BU₁ * BU₂, fun α => ?_⟩
    rw [hre]
    apply (norm_sub_le _ _).trans
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul (hAb α) (hBb α) (norm_nonneg _)
      ((norm_nonneg _).trans (hAb 0)))
      (mul_le_mul (hU₁ α) (hU₂ α) (norm_nonneg _) ((norm_nonneg _).trans (hU₁ 0)))
  have huI (k : ℕ) : IntervalIntegrable (fun α => U₁ α * U₂ α * e (-(k : ℝ) * α))
      volume 0 1 := by
    apply intervalIntegrable_of_measurable_bounded (B := BU₁ * BU₂)
      ((hU₁m.mul hU₂m).mul (continuous_e_mul (-(k : ℝ))).measurable)
    intro α
    change ‖U₁ α * U₂ α * e (-(k : ℝ) * α)‖ ≤ _
    rw [norm_mul, norm_e, mul_one, norm_mul]
    exact mul_le_mul (hU₁ α) (hU₂ α) (norm_nonneg _) ((norm_nonneg _).trans (hU₁ 0))
  have hgEq (k : ℕ) : (g k).re = Real.exp (-(n k : ℝ) / X) *
      weightedPrimeCount P M w (n k) := by
    have he := weightedPrimeCount_coeff P (n k) X M (k : ℤ) hX
      (by push_cast [n]; rfl : (P.r : ℤ) * (k : ℤ) + (P.b₁ : ℤ) + (P.b₂ : ℤ) = n k) w hw
    change g k = _ at he
    rw [he, ← Complex.ofReal_mul, Complex.ofReal_re]
  have htEq (k : ℕ) :
      |(t k).re - Real.exp (-(n k : ℝ) / X) * shape k| ≤
        48 * C₁ * C₂ * densitySquare P.r * K * Q := by
    have hcoord : (P.r : ℤ) * (k : ℤ) + (P.b₁ : ℤ) + (P.b₂ : ℤ) = n k := by
      push_cast [n]
      rfl
    have hb₁ : P.b₁ + P.b₂ ≤ n k := by dsimp [n]; omega
    have hp := retainedPoles_complete P.hr hK range.Qbound hb₁ hcoord
      hV₁.measurable hV₂.measurable hvb₁ hvb₂
      (weightedProgression_periodic _ _ _ _) (weightedProgression_periodic _ _ _ _)
      (weightedProgression_wrap _ _ _ _) (weightedProgression_wrap _ _ _ _)
      hC₁ hC₂ hd₁ hd₂
    have hc := arithmeticKernel_coeff P (n k) X M (k : ℤ) hX hcoord w hw
    change (∫ β in (0 : ℝ)..1, V₁ β * V₂ β * e (-(k : ℝ) * β)) = _ at hc
    simp only [Int.cast_natCast] at hp
    rw [hc] at hp
    change ‖t k - (densitySquare P.r : ℂ) * singularTrunc P.r (n k) Q *
      ((Real.exp (-(n k : ℝ) / X) : ℂ) * (arithmeticKernel P M w (n k) : ℂ))‖ ≤ _ at hp
    have hre' : (t k - (densitySquare P.r : ℂ) * singularTrunc P.r (n k) Q *
      ((Real.exp (-(n k : ℝ) / X) : ℂ) * (arithmeticKernel P M w (n k) : ℂ))).re =
        (t k).re - Real.exp (-(n k : ℝ) / X) * shape k := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, shape]
      ring
    rw [← hre']
    exact (Complex.abs_re_le_norm _).trans hp
  obtain ⟨Cb, hCb⟩ := hdb
  have hFourier (k : ℕ) :
      (∫ α in (0 : ℝ)..1, d.residual α * e (-((k : ℝ) * α))) = g k - t k := by
    simp only [← neg_mul]
    exact unitCoeff_product_difference d.residual A B U₁ U₂ k hre
      (((hA₀.mul hB₀).mul (continuous_e_mul (-(k : ℝ)))).intervalIntegrable 0 1) (huI k)
  obtain ⟨gerr, hcerr, hsum⟩ := completedProduct_error_threeRows d (s := J) hJrange
    (r := P.r) (K := K) (Q := Q) (X := X) (M := M) (D := D)
    range hC hC hC hMom (N := n) (count := fun k => weightedPrimeCount P M w (n k))
    (damped := g) (truncated := t) (main := shape)
    (fun k hk => ((mem_targets hX.le).mp (hJ k hk)).2.1) hdm hCb
    (fun k _ => hgEq k)
    (fun k _ => hFourier k)
    (fun k _ => htEq k)
  refine ⟨fun N => gerr (outputIndex P N), ?_, ?_⟩
  · intro N hN
    have hi := hcerr (outputIndex P N) (Finset.mem_image.mpr ⟨N, hN, rfl⟩)
    simpa only [shape, ha N hN] using hi
  · have hinj : Set.InjOn (outputIndex P) ↑Ix := by
      intro a ha' b hb' he
      rw [← ha a ha', ← ha b hb', he]
    simpa only [J, Finset.sum_image hinj] using hsum

end

end FareyGoldbach.APAsymmetricGoldbach

open scoped BigOperators

namespace FareyGoldbach.APAsymmetricGoldbach

/-- The exact denominator sum in the major row, proved from the existing
squarefree inverse-totient estimate at modulus one. -/
theorem harmonicMoment_le (r Q : ℕ) (hQ : 1 ≤ Q) :
    (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q r),
      (q : ℝ) * (ArithmeticFunction.moebius q : ℝ)^2 / (q.totient : ℝ)^2) ≤
        (72 * 73 : ℝ) * Real.log (2 * Q) := by
  classical
  let S := (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q r)
  let T := (Finset.Icc 1 Q).filter Squarefree
  let Y := max Q (2^72)
  have hSq : (∑ q ∈ S, (q : ℝ) * (ArithmeticFunction.moebius q : ℝ)^2 / (q.totient : ℝ)^2) =
      ∑ q ∈ S.filter Squarefree, (q : ℝ) / (q.totient : ℝ)^2 := by
    rw [Finset.sum_filter (s := S) (p := Squarefree)]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : Squarefree q
    · rw [ite_eq_left hq, ArithmeticFunction.moebius_apply_of_squarefree hq, Int.cast_pow]
      rw [← pow_mul, Nat.mul_comm (ArithmeticFunction.cardFactors q) 2, pow_mul]
      norm_num
    · simp [hq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]
  have hT : S.filter Squarefree ⊆ T := by
    intro q hq
    have h := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h.1).1, h.2⟩
  have hh := FareyGoldbach.sum_coprime_sqfree_div_totient_sq_le
    (r := 1) (Q := Q) (Y := Y) (by decide) (hQ.trans (le_max_left ..))
    (le_max_left ..) (le_max_right ..)
  have hsum : (∑ q ∈ T, (q : ℝ) / (q.totient : ℝ)^2) ≤ 72 * Real.log (2 * (Y : ℝ)) := by
    simpa [T] using hh
  have hY : Y ≤ 2^72 * Q := by
    apply max_le
    · have := Nat.mul_le_mul_right Q (show 1 ≤ 2^72 by decide)
      simpa using this
    · have := Nat.mul_le_mul_left (2^72) hQ
      simpa using this
  have hYr : (Y : ℝ) ≤ (2 : ℝ)^72 * Q := by exact_mod_cast hY
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast (hQ.trans (le_max_left Q (2^72)))
  have hlogQ : Real.log 2 ≤ Real.log (2 * (Q : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog : Real.log (2 * (Y : ℝ)) ≤ 73 * Real.log (2 * (Q : ℝ)) := by
    calc
      _ ≤ Real.log ((2 : ℝ)^72 * (2 * (Q : ℝ))) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = 72 * Real.log 2 + Real.log (2 * (Q : ℝ)) := by
        rw [Real.log_mul (by positivity : (2 : ℝ)^72 ≠ 0) (by positivity), Real.log_pow]
        norm_num
      _ ≤ _ := by linarith
  rw [hSq]
  calc
    _ ≤ ∑ q ∈ T, (q : ℝ) / (q.totient : ℝ)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hT (fun q _ _ => by positivity)
    _ ≤ _ := hsum.trans (by linarith)

end FareyGoldbach.APAsymmetricGoldbach

open scoped BigOperators
open MeasureTheory Set

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

/-- The active cell gives exactly one local pole, with the canonical wrapped displacement. -/
theorem fullArcPole_eq_on_cell {r b K : ℕ} {V : ℝ → ℂ} {α : ℝ} {c : RatCenter}
    (hc : c ∈ centers K) (ha : α ∈ voronoiCell K c) :
    arcPole r b K K V α = modelCoeff r b c * V (wrap (α - c.val)) := by
  classical
  unfold arcPole
  rw [Finset.sum_eq_single c, Set.indicator_of_mem ha]
  · intro y _ hy
    exact Set.indicator_of_notMem
      (fun hn => Set.disjoint_left.mp (voronoiCell_disjoint hy) hn ha) _
  · intro h
    exact (h (Finset.mem_filter.mpr ⟨hc, mem_centers_iff.mp hc⟩)).elim

/-- The short approximation on the complete Farey partition uses the supremum
on the local cells and integer periodicity of the actual endpoint. -/
theorem weightedArcData_shortPointwise_of_local {P : ReducedPair} {X M U : ℝ} {K Q : ℕ}
    {w : ℝ → ℝ} (hK : 0 < K)
    (hlocal : ∀ (c : RatCenter), c.q ≤ K → ∀ β : ℝ,
      |β| ≤ 1 / ((c.q : ℝ) * (K : ℝ)) →
      ‖shortPrimeEndpoint P X M w (c.val + β) -
        modelCoeff P.r P.b₁ c * shortPoleKernel P X M w β‖ ^ 2 ≤ U) :
    ∀ α, ‖(weightedArcData P X M K Q w).shortError α‖ ^ 2 ≤ U := by
  intro α
  obtain ⟨c, hc, ha⟩ := voronoiCell_cover K hK α
  let β := wrap (α - c.val)
  have hroot : shortPrimeEndpoint P X M w (c.val + β) = shortPrimeEndpoint P X M w α := by
    unfold shortPrimeEndpoint
    have h := weightedProgression_add_int P.r P.b₁ X
      (fun n => primeWeight n * w ((n : ℝ) / M)) α (-round (α - c.val))
    have he : c.val + β = α + ((-round (α - c.val) : ℤ) : ℝ) := by
      unfold β wrap
      push_cast
      ring
    simpa only [he] using h
  change ‖shortPrimeEndpoint P X M w α -
    arcPole P.r P.b₁ K K (shortPoleKernel P X M w) α‖ ^ 2 ≤ U
  rw [fullArcPole_eq_on_cell hc ha, ← hroot]
  exact hlocal c (mem_centers_iff.mp hc) β (voronoiCell_outer_radius hK ha)

/-- The omitted-pole supremum uses exactly the reciprocal totient at the
omitted denominators. The guard `q > Q` comes from uniqueness of the active cell. -/
theorem weightedArcData_omittedPointwise_of_totient {P : ReducedPair} {X M H T : ℝ}
    {K Q : ℕ} {w : ℝ → ℝ} (hK : 0 < K) (_hH : 0 ≤ H) (hT : 0 ≤ T)
    (hV : ∀ β : ℝ, |β| ≤ 1 / 2 → ‖shortPoleKernel P X M w β‖ ≤ H * (M / P.r))
    (hφ : ∀ q : ℕ, Q < q → q ≤ K → (1 : ℝ) / q.totient ≤ T) :
    ∀ α, ‖(weightedArcData P X M K Q w).omittedPole α‖ ^ 2 ≤
      (H * (M / P.r.totient) * T) ^ 2 := by
  classical
  intro α
  let S : Set ℝ := {α | ∃ c ∈ arcCenters K Q, α ∈ voronoiCell K c}
  change ‖Sᶜ.indicator (arcPole P.r P.b₁ K K (shortPoleKernel P X M w)) α‖ ^ 2 ≤ _
  by_cases hin : α ∈ S
  · rw [Set.indicator_of_notMem (show α ∉ Sᶜ from fun h => h hin), norm_zero, zero_pow (by decide)]
    positivity
  · obtain ⟨c, hc, ha⟩ := voronoiCell_cover K hK α
    have hcK := mem_centers_iff.mp hc
    have hQ : Q < c.q := by
      by_contra! hn
      exact hin ⟨c, Finset.mem_filter.mpr ⟨hc, hn⟩, ha⟩
    have hM0 : 0 ≤ H * (M / (P.r : ℝ)) := (norm_nonneg _).trans (hV 0 (by norm_num))
    have hr : (0 : ℝ) < P.r := by exact_mod_cast P.hr
    have hφr : (0 : ℝ) < P.r.totient := by exact_mod_cast Nat.totient_pos.mpr P.hr
    rw [Set.indicator_of_mem (show α ∈ Sᶜ from hin), fullArcPole_eq_on_cell hc ha, norm_mul]
    apply pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _ 2
    calc
      ‖modelCoeff P.r P.b₁ c‖ * ‖shortPoleKernel P X M w (wrap (α - c.val))‖ ≤
          (P.r / (P.r.totient : ℝ) * T) * (H * (M / P.r)) := by
        refine mul_le_mul ?_ (hV _ (abs_wrap_le_half _)) (norm_nonneg _) (by positivity)
        have hcoef : ‖modelCoeff P.r P.b₁ c‖ ≤
            (P.r / (P.r.totient : ℝ)) * (1 / (c.q.totient : ℝ)) := by
          unfold modelCoeff
          split_ifs
          · simp only [norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs,
              norm_div, Complex.norm_natCast]
            rw [abs_of_nonneg (show (0 : ℝ) ≤ P.r by positivity),
              abs_of_nonneg (show (0 : ℝ) ≤ P.r.totient by positivity)]
            gcongr
            rw [Complex.norm_intCast]
            exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := c.q))
          · simp only [norm_zero]
            positivity
        exact hcoef.trans (mul_le_mul_of_nonneg_left (hφ c.q hQ hcK) (by positivity))
      _ = H * (M / P.r.totient) * T := by field_simp

private theorem productRange_short_guards {P : ReducedPair} {K Q : ℕ} {X M : ℝ}
    (range : ProductRange P.r K Q X M) :
    2 ≤ K ∧ 4 ≤ M / (P.r : ℝ) ∧ 4 ≤ M ∧
      ∀ q : ℕ, q ≤ K → ((P.r * q : ℕ) : ℝ) ≤ M := by
  have hK := range.Qpos.trans range.Qbound
  have hr : (0 : ℝ) < P.r := by exact_mod_cast P.hr
  have hr1 : (1 : ℝ) ≤ P.r := by exact_mod_cast P.hr
  have hm0 : 0 ≤ M / (P.r : ℝ) := div_nonneg (by linarith [range.Mpos]) hr.le
  have hfloor : (K : ℝ) ≤ Real.sqrt (M / (P.r : ℝ)) := by
    rw [range.centerOrder]
    exact Nat.floor_le (Real.sqrt_nonneg _)
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hroot := hK2.trans hfloor
  have hsq := Real.sq_sqrt hm0
  have hm : 4 ≤ M / (P.r : ℝ) := by nlinarith
  refine ⟨hK, hm, ?_, ?_⟩
  · have hb := (le_div_iff₀ hr).mp hm
    linarith
  · intro q hq
    have hq' : (q : ℝ) ≤ K := by exact_mod_cast hq
    have hs : Real.sqrt (M / (P.r : ℝ)) ≤ M / (P.r : ℝ) := by nlinarith
    push_cast
    rw [mul_comm]
    exact (le_div_iff₀ hr).mp (hq'.trans (hfloor.trans hs))

/-- The two sharp-cutoff brackets satisfy the mixed-row supremum for the
actual full Farey partition. -/
theorem weightedArcData_bracket_shortPointwise
    {step : SmoothCutoffStep} {bump : SmoothInteriorBump} (inp : ShortLongAnalyticInputs step bump)
    (hGRH : DirichletGRH) (upper : Bool) {P : ReducedPair} {X M δ : ℝ} {K Q : ℕ}
    (range : ProductRange P.r K Q X M) (hδ₁ : 1 / M ≤ δ) (hδ₂ : δ ≤ 1 / 4) :
    let D := 1 + Real.log (1 / δ)
    let C' := 1 + 2 * (2 * primePowerChebyshevConstant + 11 * (2 : ℝ)^16)
    ∀ α, ‖(weightedArcData P X M K Q (stepBracketProfile step upper δ)).shortError α‖ ^ 2 ≤
      (144 * inp.shortConstant ^ 2 + 2 * C' ^ 2) *
        (D ^ 2 * M * Real.sqrt (M / (P.r : ℝ)) * (Real.log (2 * (P.r : ℝ) * M)) ^ 2) := by
  obtain ⟨hK, _, hM, hqM⟩ := productRange_short_guards range
  apply weightedArcData_shortPointwise_of_local (by omega : 0 < K)
  intro c hc β hβ
  let : NeZero (P.r * c.q) := ⟨(Nat.mul_pos P.hr c.q_pos).ne'⟩
  have h := shortResidual_bracket_actual_le inp hGRH upper c P.hr P.hb₁ P.hc₁
    hM range.Mbound range.centerOrder hK hc (hqM c.q hc) hβ hδ₁ hδ₂
  dsimp only [shortPrimeEndpoint, shortPoleKernel] at ⊢
  simpa only [mul_assoc] using h

/-- The fixed smooth interior profile satisfies the mixed-row supremum with
constant analytic width. -/
theorem weightedArcData_bump_shortPointwise
    {step : SmoothCutoffStep} {bump : SmoothInteriorBump} (inp : ShortLongAnalyticInputs step bump)
    (hGRH : DirichletGRH) {P : ReducedPair} {X M : ℝ} {K Q : ℕ}
    (range : ProductRange P.r K Q X M) :
    let B := ∫ x in Ioi (0 : ℝ), |deriv bump.weight x|
    let C' := 1 + 2 * (2 * primePowerChebyshevConstant + (8 + 3 * B) * (2 : ℝ)^16)
    ∀ α, ‖(weightedArcData P X M K Q bump.weight).shortError α‖ ^ 2 ≤
      (144 * inp.shortConstant ^ 2 + 2 * C' ^ 2) *
        ((1 + Real.log 4) ^ 2 * M * Real.sqrt (M / (P.r : ℝ)) *
          (Real.log (2 * (P.r : ℝ) * M)) ^ 2) := by
  obtain ⟨hK, _, hM, hqM⟩ := productRange_short_guards range
  apply weightedArcData_shortPointwise_of_local (by omega : 0 < K)
  intro c hc β hβ
  let : NeZero (P.r * c.q) := ⟨(Nat.mul_pos P.hr c.q_pos).ne'⟩
  have h := shortResidual_bump_actual_le inp hGRH c P.hr P.hb₁ P.hc₁
    hM range.Mbound range.centerOrder hK hc (hqM c.q hc) hβ
  dsimp only [shortPrimeEndpoint, shortPoleKernel] at ⊢
  simpa only [mul_assoc] using h

/-- The physical mass envelope for either short cutoff bracket. -/
theorem shortPoleKernel_bracket_mass (step : SmoothCutoffStep) (upper : Bool)
    {P : ReducedPair} {X M δ β : ℝ} {K Q : ℕ} (range : ProductRange P.r K Q X M)
    (hδ₁ : 1 / M ≤ δ) (hδ₂ : δ ≤ 1 / 4) (hβ : |β| ≤ 1 / 2) :
    ‖shortPoleKernel P X M (stepBracketProfile step upper δ) β‖ ≤ 4 * (M / P.r) := by
  obtain ⟨_, hm, hM, _⟩ := productRange_short_guards range
  have hM0 : 0 < M := by linarith
  have hX0 : 0 < X := hM0.trans_le range.Mbound
  have hδ := (one_div_pos.mpr hM0).trans_le hδ₁
  let a : ℝ := if upper then 1 + δ else 1
  have ha : a ≤ 5 / 4 := by cases upper <;> simp [a] <;> linarith
  have h := (weightedProgression_step_bounds (b := P.b₁) step P.hr P.hb₁ hX0 hM0 hδ ha hβ).1
  have h' : (5 / 4 : ℝ) * M / (P.r : ℝ) + 2 ≤ 4 * (M / (P.r : ℝ)) := by
    rw [mul_div_assoc]
    linarith
  cases upper <;> exact h.trans h'

/-- The physical mass envelope for the fixed smooth interior profile. -/
theorem shortPoleKernel_bump_mass (bump : SmoothInteriorBump)
    {P : ReducedPair} {X M β : ℝ} {K Q : ℕ} (range : ProductRange P.r K Q X M)
    (hβ : |β| ≤ 1 / 2) :
    let B := ∫ x in Ioi (0 : ℝ), |deriv bump.weight x|
    ‖shortPoleKernel P X M bump.weight β‖ ≤ (3 + B) * (M / P.r) := by
  let B := ∫ x in Ioi (0 : ℝ), |deriv bump.weight x|
  have hB : 0 ≤ B := integral_nonneg (fun _ => abs_nonneg _)
  obtain ⟨_, hm, hM, _⟩ := productRange_short_guards range
  have hM0 : 0 < M := by linarith
  have hX0 : 0 < X := hM0.trans_le range.Mbound
  have h := (weightedProgression_bump_bounds bump P.hr P.hb₁ hX0 hM0 hβ).1
  refine h.trans ?_
  show (5 / 4 : ℝ) * M / (P.r : ℝ) + (B + 1) ≤ (3 + B) * (M / (P.r : ℝ))
  rw [mul_div_assoc]
  nlinarith [mul_nonneg hB (show 0 ≤ M / (P.r : ℝ) - 1 by linarith)]

end

end FareyGoldbach.APAsymmetricGoldbach

open scoped BigOperators

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

private theorem log_three_gt_one : 1 < Real.log 3 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])

private theorem prime_product_le_mertens :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
      (∏ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1))) ≤
        C * Real.log y := by
  classical
  obtain ⟨C, hC⟩ := Mertens.E₃.abs_le
  have hlog2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  refine ⟨Real.exp (Real.eulerMascheroniConstant + |C| / Real.log 2), Real.exp_pos _, ?_⟩
  intro y hy
  have hy' : 1 < y := by linarith
  have hylog := Real.log_pos hy'
  have hylog2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hy
  have hE : -Mertens.E₃ y ≤ |C| / Real.log 2 := calc
    _ ≤ |Mertens.E₃ y| := neg_le_abs _
    _ ≤ C / Real.log y := hC y hy
    _ ≤ |C| / Real.log y := div_le_div_of_nonneg_right (le_abs_self _) hylog.le
    _ ≤ |C| / Real.log 2 := div_le_div_of_nonneg_left (abs_nonneg _) hlog2 hylog2
  calc
    (∏ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1))) =
        (∏ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / p))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hp' : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have hn : (p : ℝ) ≠ 0 := by linarith
      have hn' : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    _ = Real.exp (Real.eulerMascheroniConstant - Mertens.E₃ y) * Real.log y := by
      rw [Mertens.prod_one_minus_div_prime_eq hy', Real.exp_sub, Real.exp_neg]
      field_simp [Real.exp_ne_zero]
    _ ≤ Real.exp (Real.eulerMascheroniConstant + |C| / Real.log 2) * Real.log y :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hylog.le

private theorem primeFactors_card_mul_log_two_le {q : ℕ} (hq : 0 < q) :
    (q.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log q := by
  have hc : 2 ^ q.primeFactors.card ≤ q := calc
    2 ^ q.primeFactors.card = ∏ _ ∈ q.primeFactors, 2 := (Finset.prod_const 2).symm
    _ ≤ ∏ p ∈ q.primeFactors, p :=
      Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have h₂ : (2 : ℝ) ^ q.primeFactors.card ≤ q := by exact_mod_cast hc
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) h₂

/-- Uniform `q/φ(q) ≪ log log(3q)`, by splitting the Euler product at
`2 log(3q)` and using the existing unconditional Mertens theorem on the small primes. -/
theorem div_totient_le_loglog_three :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q →
      (q : ℝ) / q.totient ≤ C * Real.log (Real.log (3 * (q : ℝ))) := by
  classical
  obtain ⟨C, hC, hMertens⟩ := prime_product_le_mertens
  have hA := Real.log_pos log_three_gt_one
  have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  refine ⟨C * Real.exp (1 / Real.log 2) * (1 + Real.log 2 / Real.log (Real.log 3)),
    by positivity, ?_⟩
  intro q hq
  let L := Real.log (3 * (q : ℝ))
  let y := 2 * L
  let S : Finset ℕ := q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y)
  let T : Finset ℕ := q.primeFactors.filter (fun p : ℕ => y < (p : ℝ))
  let g := fun p : ℕ => (p : ℝ) / ((p : ℝ) - 1)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hL₀ : Real.log 3 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hL : 1 < L := log_three_gt_one.trans_le hL₀
  have hy : 2 ≤ y := by dsimp [y]; linarith
  have hL₂ : Real.log (Real.log 3) ≤ Real.log L := Real.log_le_log (by linarith [log_three_gt_one]) hL₀
  have hlog : Real.log y ≤ (1 + Real.log 2 / Real.log (Real.log 3)) * Real.log L := by
    rw [show Real.log y = Real.log 2 + Real.log L from Real.log_mul (by norm_num) (by linarith)]
    have ha : 1 ≤ Real.log L / Real.log (Real.log 3) :=
      (le_div_iff₀ hA).mpr (by simpa only [one_mul] using hL₂)
    have hb := mul_le_mul_of_nonneg_left ha h2.le
    linarith [show Real.log 2 * (Real.log L / Real.log (Real.log 3)) =
      (Real.log 2 / Real.log (Real.log 3)) * Real.log L by ring]
  have splitProd : (∏ p ∈ q.primeFactors, g p) = (∏ p ∈ T, g p) * (∏ p ∈ S, g p) := by
    have ht : T = q.primeFactors \ S := by
      ext p
      simp only [T, S, Finset.mem_filter, Finset.mem_sdiff, not_and, not_le]
      tauto
    rw [ht, Finset.prod_sdiff (Finset.filter_subset _ _)]
  have hs : (∏ p ∈ S, g p) ≤ C * Real.log y := by
    refine (FareyGoldbach.real_prod_le_prod_of_subset_of_one_le
      (s := S) (t := (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime) ?_ ?_ ?_).trans (hMertens y hy)
    · intro p hp
      obtain ⟨hm, hp'⟩ := Finset.mem_filter.mp hp
      have hprime := Nat.prime_of_mem_primeFactors hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨hprime.pos, (Nat.le_floor_iff (by linarith)).mpr hp'⟩, hprime⟩
    · intro p hp
      have hp' : (2 : ℝ) ≤ p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
      exact div_nonneg (Nat.cast_nonneg _) (by linarith : 0 ≤ (p : ℝ) - 1)
    · intro p hp _
      have hp' : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      show (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1)
      exact (le_div_iff₀ (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith)
  have ht : (∏ p ∈ T, g p) ≤ Real.exp (1 / Real.log 2) := by
    have hV (p : ℕ) (hp : p ∈ T) : 1 / ((p : ℝ) - 1) ≤ 1 / L := by
      have h := (Finset.mem_filter.mp hp).2
      apply one_div_le_one_div_of_le (by linarith : 0 < L)
      dsimp [y] at h
      linarith
    calc
      (∏ p ∈ T, g p) ≤ ∏ p ∈ T, Real.exp (1 / ((p : ℝ) - 1)) := by
        apply Finset.prod_le_prod₀
        · intro p hp
          have hp' : (2 : ℝ) ≤ p := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
          exact div_nonneg (Nat.cast_nonneg _) (by linarith : 0 ≤ (p : ℝ) - 1)
        · intro p hp
          have hp' : (2 : ℝ) ≤ p := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
          have hz : (p : ℝ) - 1 ≠ 0 := by linarith
          have he : g p = 1 + 1 / ((p : ℝ) - 1) := by dsimp [g]; field_simp; ring
          rw [he]
          rw [add_comm]
          exact Real.add_one_le_exp _
      _ = Real.exp (∑ p ∈ T, 1 / ((p : ℝ) - 1)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (1 / Real.log 2) := by
        apply Real.exp_le_exp.mpr
        calc
          (∑ p ∈ T, 1 / ((p : ℝ) - 1)) ≤ ∑ _p ∈ T, 1 / L := Finset.sum_le_sum hV
          _ = (T.card : ℝ) / L := by simp [div_eq_mul_inv]
          _ ≤ (q.primeFactors.card : ℝ) / L := by
            apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ L)
            exact_mod_cast (show T.card ≤ q.primeFactors.card from Finset.card_le_card (Finset.filter_subset _ _))
          _ ≤ 1 / Real.log 2 := by
            rw [div_le_div_iff₀ (by linarith : 0 < L) h2, one_mul]
            exact (primeFactors_card_mul_log_two_le hq).trans
              (Real.log_le_log hqR (by linarith))
  rw [FareyGoldbach.div_totient_eq_prod_primeFactors hq, show
    (∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) = ∏ p ∈ q.primeFactors, g p from rfl, splitProd]
  have hs0 : 0 ≤ ∏ p ∈ S, g p := by
    apply Finset.prod_nonneg
    intro p hp
    have hp' : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
    exact div_nonneg (Nat.cast_nonneg _) (by linarith : 0 ≤ (p : ℝ) - 1)
  calc
    _ ≤ Real.exp (1 / Real.log 2) * (C * Real.log y) :=
      mul_le_mul ht hs hs0 (Real.exp_pos _).le
    _ ≤ Real.exp (1 / Real.log 2) * (C * ((1 + Real.log 2 / Real.log (Real.log 3)) * Real.log L)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hC.le) (Real.exp_pos _).le
    _ = _ := by dsimp [L]; ring

/-- The omitted denominator bound is uniform in all `q ≥ Q`. -/
theorem inv_totient_le_loglog_cutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ Q q : ℕ, 2 ≤ Q → Q ≤ q →
      (1 : ℝ) / q.totient ≤ C * Real.log (Real.log (3 * (Q : ℝ))) / Q := by
  obtain ⟨C, hC, hφ⟩ := div_totient_le_loglog_three
  let A := Real.log (Real.log 3)
  have hA : 0 < A := Real.log_pos log_three_gt_one
  refine ⟨C * (1 + 1 / A), by positivity, ?_⟩
  intro Q q hQ hqQ
  have hQn : 0 < Q := by omega
  have hqn : 0 < q := by omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQn
  have hqr : (0 : ℝ) < q := by exact_mod_cast hqn
  have hQ₁ : (1 : ℝ) ≤ Q := by exact_mod_cast hQn
  have hqQr : (Q : ℝ) ≤ q := by exact_mod_cast hqQ
  let a := Real.log (3 * (Q : ℝ))
  let t := (q : ℝ) / Q
  have ht : 1 ≤ t := (le_div_iff₀ hQr).mpr (by simpa only [one_mul] using hqQr)
  have ht₀ : 0 < t := by linarith
  have ha₀ : Real.log 3 ≤ a := Real.log_le_log (by norm_num) (by linarith)
  have ha : 1 < a := log_three_gt_one.trans_le ha₀
  have ha' : 0 < a := by linarith
  have hAa : A ≤ Real.log a := Real.log_le_log (by linarith [log_three_gt_one]) ha₀
  have hta : 0 ≤ Real.log t / a := div_nonneg (Real.log_nonneg ht) ha'.le
  have haEq : Real.log (3 * (q : ℝ)) = a * (1 + Real.log t / a) := by
    have h := Real.log_mul (x := 3 * (Q : ℝ)) (y := t) (by positivity) ht₀.ne'
    have he : (3 * (Q : ℝ)) * t = 3 * (q : ℝ) := by dsimp [t]; field_simp
    rw [he] at h
    rw [h]
    change a + Real.log t = _
    field_simp
  have hh : Real.log (Real.log (3 * (q : ℝ))) ≤
      (1 + 1 / A) * Real.log a * t := by
    have ht' : Real.log t / a ≤ t - 1 :=
      (div_le_self (Real.log_nonneg ht) ha.le).trans (Real.log_le_sub_one_of_pos ht₀)
    have hta' : 0 < 1 + Real.log t / a := by linarith
    have hlog : Real.log (1 + Real.log t / a) ≤ Real.log t / a := by
      linarith [Real.log_le_sub_one_of_pos hta']
    have hp : 1 ≤ Real.log a / A := (le_div_iff₀ hA).mpr (by simpa only [one_mul] using hAa)
    have h₁ : t - 1 ≤ (Real.log a / A) * t := by
      exact (sub_le_self _ zero_le_one).trans (le_mul_of_one_le_left ht₀.le hp)
    have h₂ : Real.log a ≤ Real.log a * t :=
      le_mul_of_one_le_right (Real.log_nonneg ha.le) ht
    rw [haEq, Real.log_mul ha'.ne' hta'.ne']
    calc
      _ ≤ Real.log a * t + (Real.log a / A) * t := add_le_add h₂ (hlog.trans (ht'.trans h₁))
      _ = _ := by ring
  calc
    (1 : ℝ) / q.totient = ((q : ℝ) / q.totient) / q := by
      have hφq : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hqn
      field_simp
    _ ≤ (C * Real.log (Real.log (3 * (q : ℝ)))) / q :=
      div_le_div_of_nonneg_right (hφ q hqn) hqr.le
    _ ≤ (C * ((1 + 1 / A) * Real.log a * t)) / q :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC.le) hqr.le
    _ = _ := by dsimp [t, a]; field_simp

end

end FareyGoldbach.APAsymmetricGoldbach

open scoped BigOperators
open MeasureTheory Set

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

private theorem boundedPole_of_bounded {V : ℝ → ℂ} {B : ℝ} (hB : ∀ x, ‖V x‖ ≤ B)
    (r b K Q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖arcPole r b K Q V x‖ ≤ C := by
  classical
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨∑ c ∈ arcCenters K Q, ‖modelCoeff r b c‖ * B, by positivity, ?_⟩
  intro x
  unfold arcPole
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  by_cases h : x ∈ voronoiCell K c
  · rw [Set.indicator_of_mem h, norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  · rw [Set.indicator_of_notMem h, norm_zero]
    positivity

private theorem measurablePole_of_measurable {V : ℝ → ℂ} (hV : Measurable V) (r b K Q : ℕ) :
    Measurable (arcPole r b K Q V) := by
  unfold arcPole
  apply Finset.measurable_sum
  intro c _
  exact (measurable_const.mul
    (hV.comp (measurable_wrap.comp (measurable_id.sub measurable_const)))).indicator
      (voronoiCell_measurable _ _)

private theorem measure_square_integrable_of_bounded {F : ℝ → ℂ} (hF : Measurable F)
    {B : ℝ} (hB : ∀ α, ‖F α‖ ≤ B) :
    Integrable (fun α => ‖F α‖ ^ 2) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hI : IntervalIntegrable (fun α => ‖F α‖ ^ 2) volume (0 : ℝ) 1 := by
    apply intervalIntegrable_of_measurable_bounded (hF.norm.pow_const 2)
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB x) 2
  exact hI.1

/-- All three integrability guards in the product moment structure follow
from measurability and pointwise boundedness of the concrete Fourier factors. -/
theorem weightedArcData_integrable (P : ReducedPair) {X M : ℝ} {K Q : ℕ} {w : ℝ → ℝ}
    (hX : 0 < X) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    let d := weightedArcData P X M K Q w
    let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    Integrable (fun α => ‖d.residual α‖ ^ 2) μ ∧
    Integrable (fun α => ‖d.majorLong α‖ ^ 2) μ ∧
    Integrable (fun α => ‖d.long α‖ ^ 2) μ := by
  classical
  let A := shortPrimeEndpoint P X M w
  let B := longPrimeEndpoint P X
  let V₁ := shortPoleKernel P X M w
  let V₂ := longPoleKernel P X
  let U₁ := arcPole P.r P.b₁ K K V₁
  let U₂ := arcPole P.r P.b₂ K K V₂
  let S : Set ℝ := {x | ∃ c ∈ arcCenters K Q, x ∈ voronoiCell K c}
  have hS : MeasurableSet S := by
    have hU : S = ⋃ c ∈ (arcCenters K Q : Set RatCenter), voronoiCell K c := by
      ext x
      simp [S]
    rw [hU]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun c _ => voronoiCell_measurable _ _)
  have hu (n : ℕ) (_ : 0 < n) : |primeWeight n| ≤ 1 * (n : ℝ) := by
    rw [abs_of_nonneg (primeWeight_nonneg _), one_mul]
    unfold primeWeight
    split
    · rename_i hn
      exact (Real.log_le_sub_one_of_pos (by exact_mod_cast hn.pos)).trans (by linarith)
    · positivity
  have hAu (n : ℕ) (hn : 0 < n) : |primeWeight n * w ((n : ℝ) / M)| ≤ 1 * (n : ℝ) := by
    rw [abs_of_nonneg (mul_nonneg (primeWeight_nonneg _) (hw _).1)]
    exact (mul_le_of_le_one_right (primeWeight_nonneg _) (hw _).2).trans
      (by simpa only [abs_of_nonneg (primeWeight_nonneg _)] using hu n hn)
  have hV₁u (n : ℕ) (hn : 0 < n) : |w ((n : ℝ) / M)| ≤ 1 * (n : ℝ) := by
    rw [abs_of_nonneg (hw _).1, one_mul]
    exact (hw _).2.trans (by exact_mod_cast hn)
  have hV₂u (n : ℕ) (hn : 0 < n) : |(1 : ℝ)| ≤ 1 * (n : ℝ) := by
    rw [abs_one, one_mul]
    exact_mod_cast hn
  have hA : Measurable A := (weightedProgression_continuous (r := P.r) (b := P.b₁) hX hAu).measurable
  have hB : Measurable B := (weightedProgression_continuous (r := P.r) (b := P.b₂) hX hu).measurable
  have hV₁ : Measurable V₁ := (weightedProgression_continuous (r := P.r) (b := P.b₁) hX hV₁u).measurable
  have hV₂ : Measurable V₂ := (weightedProgression_continuous (r := P.r) (b := P.b₂) hX hV₂u).measurable
  have hU₁ : Measurable U₁ := measurablePole_of_measurable hV₁ _ _ _ _
  have hU₂ : Measurable U₂ := measurablePole_of_measurable hV₂ _ _ _ _
  let a := ∑' n : ℕ, ‖weightedProgressionTerm P.r P.b₁ X (fun n => primeWeight n * w ((n : ℝ) / M)) n‖
  let b := ∑' n : ℕ, ‖weightedProgressionTerm P.r P.b₂ X primeWeight n‖
  have ha (α : ℝ) : ‖A α‖ ≤ a := weightedProgression_norm_bound hX hAu α
  have hb (α : ℝ) : ‖B α‖ ≤ b := weightedProgression_norm_bound hX hu α
  have ha₀ : 0 ≤ a := (norm_nonneg _).trans (ha 0)
  have hb₀ : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  obtain ⟨u, hu₀, hU₁b⟩ := boundedPole_of_bounded
    (weightedProgression_norm_bound (r := P.r) (b := P.b₁) hX hV₁u) P.r P.b₁ K K
  obtain ⟨v, hv₀, hU₂b⟩ := boundedPole_of_bounded
    (weightedProgression_norm_bound (r := P.r) (b := P.b₂) hX hV₂u) P.r P.b₂ K K
  change Integrable (fun α => ‖A α * B α - S.indicator (fun x => U₁ x * U₂ x) α‖ ^ 2) _ ∧
    Integrable (fun α => ‖S.indicator (fun x => U₁ x * (B x - U₂ x)) α‖ ^ 2) _ ∧
    Integrable (fun α => ‖B α‖ ^ 2) _
  refine ⟨?_, ?_, measure_square_integrable_of_bounded hB hb⟩
  · apply measure_square_integrable_of_bounded ((hA.mul hB).sub ((hU₁.mul hU₂).indicator hS))
      (B := a * b + u * v)
    intro α
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul (ha α) (hb α) (norm_nonneg _) ha₀
    · by_cases hα : α ∈ S
      · rw [Set.indicator_of_mem hα, Pi.mul_apply, norm_mul]
        exact mul_le_mul (hU₁b α) (hU₂b α) (norm_nonneg _) hu₀
      · rw [Set.indicator_of_notMem hα, norm_zero]
        positivity
  · apply measure_square_integrable_of_bounded ((hU₁.mul (hB.sub hU₂)).indicator hS)
      (B := u * (b + v))
    intro α
    by_cases hα : α ∈ S
    · rw [Set.indicator_of_mem hα, Pi.mul_apply, Pi.sub_apply, norm_mul]
      exact mul_le_mul (hU₁b α) ((norm_sub_le _ _).trans (add_le_add (hb α) (hU₂b α)))
        (norm_nonneg _) hu₀
    · rw [Set.indicator_of_notMem hα, norm_zero]
      positivity

/-- Assemble the normalized Fourier inputs from their individual endpoint,
local-cell, and arithmetic estimates. -/
theorem weightedArcData_moments_of_bounds {P : ReducedPair} {X M D C₁ C₂ C₃ C₄ C₅ : ℝ}
    {K Q : ℕ} {w : ℝ → ℝ} (hX : 0 < X) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (hMajor : let d := weightedArcData P X M K Q w
      (∫ α in (0 : ℝ)..1, ‖d.majorLong α‖ ^ 2) ≤
        C₁ * ((P.r : ℝ) / P.r.totient) ^ 2 * X * (Real.log X) ^ 2 * (M / P.r) *
          ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q P.r),
            (q : ℝ) * (ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2)
    (hHarmonic :
      (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q P.r),
          (q : ℝ) * (ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) ≤
        C₂ * Real.log (2 * Q))
    (hLong : (∫ α in (0 : ℝ)..1, ‖longPrimeEndpoint P X α‖ ^ 2) ≤
      C₃ * (X * Real.log X / P.r.totient))
    (hShort : ∀ α, ‖(weightedArcData P X M K Q w).shortError α‖ ^ 2 ≤
      C₄ * (D ^ 2 * M * Real.sqrt (M / P.r) * (Real.log (2 * (P.r : ℝ) * M)) ^ 2))
    (hOmitted : ∀ α, ‖(weightedArcData P X M K Q w).omittedPole α‖ ^ 2 ≤
      C₅ * ((M / P.r.totient) ^ 2 * (Real.log (Real.log (3 * (Q : ℝ)))) ^ 2 / (Q : ℝ) ^ 2)) :
    ProductMomentBounds (weightedArcData P X M K Q w) P.r Q X M D C₁ C₂ C₃ C₄ C₅ := by
  obtain ⟨hR, hA, hB⟩ := weightedArcData_integrable P (K := K) (Q := Q) (M := M) hX hw
  dsimp only at hMajor
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hMajor hLong
  exact ⟨hR, hA, hB, hMajor, hHarmonic, hLong, hShort, hOmitted⟩

end

end FareyGoldbach.APAsymmetricGoldbach

open scoped BigOperators
open MeasureTheory

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

/-- Derived moment estimates for the actual progression Fourier factors,
uniform over the guarded moduli, real cutoffs, and Farey orders. -/
structure Paper8ArcInputs (step : SmoothCutoffStep) (bump : SmoothInteriorBump) where
  C : ℝ
  one_le_C : 1 ≤ C
  bumpMoments : DirichletGRH → ∀ (P : ReducedPair) (X M : ℝ) (K Q : ℕ),
    ProductRange P.r K Q X M →
      ProductMomentBounds (weightedArcData P X M K Q bump.weight) P.r Q X M 1 C C C C C
  lowerMoments : DirichletGRH → ∀ (P : ReducedPair) (X M : ℝ) (K Q : ℕ),
    ProductRange P.r K Q X M → ∀ δ : ℝ, 1 / M ≤ δ → δ ≤ 1 / 4 →
      ProductMomentBounds (weightedArcData P X M K Q (lowerBracket step δ)) P.r Q X M
        (1 + Real.log (1 / δ)) C C C C C
  upperMoments : DirichletGRH → ∀ (P : ReducedPair) (X M : ℝ) (K Q : ℕ),
    ProductRange P.r K Q X M → ∀ δ : ℝ, 1 / M ≤ δ → δ ≤ 1 / 4 →
      ProductMomentBounds (weightedArcData P X M K Q (upperBracket step δ)) P.r Q X M
        (1 + Real.log (1 / δ)) C C C C C

def Paper8ArcInputs.Ck {step bump} (_ : Paper8ArcInputs step bump) : ℝ :=
  paper8KernelDecayConstant bump

theorem Paper8ArcInputs.one_le_Ck {step bump} (input : Paper8ArcInputs step bump) :
    1 ≤ input.Ck := one_le_paper8KernelDecayConstant bump

theorem Paper8ArcInputs.longKernelDecay {step bump} (input : Paper8ArcInputs step bump)
    (P : ReducedPair) (X : ℝ) (hX : 2 ≤ X) (β : ℝ) (hβ : β ≠ 0) (hβ' : |β| ≤ 1 / 2) :
    ‖longPoleKernel P X β‖ ≤ input.Ck / |β| :=
  weightedProgression_long_kernel_decay bump P (by linarith) hβ hβ'

theorem Paper8ArcInputs.bumpKernelDecay {step bump} (input : Paper8ArcInputs step bump)
    (P : ReducedPair) (X M : ℝ) (K Q : ℕ) (R : ProductRange P.r K Q X M)
    (β : ℝ) (hβ : β ≠ 0) (hβ' : |β| ≤ 1 / 2) :
    ‖shortPoleKernel P X M bump.weight β‖ ≤ input.Ck / |β| :=
  weightedProgression_bump_kernel_decay bump P (by linarith [R.Xlarge]) (by linarith [R.Mpos]) hβ hβ'

theorem Paper8ArcInputs.lowerKernelDecay {step bump} (input : Paper8ArcInputs step bump)
    (P : ReducedPair) (X M : ℝ) (K Q : ℕ) (R : ProductRange P.r K Q X M)
    (δ : ℝ) (hδ : 1 / M ≤ δ) (_ : δ ≤ 1 / 4) (β : ℝ) (hβ : β ≠ 0) (hβ' : |β| ≤ 1 / 2) :
    ‖shortPoleKernel P X M (lowerBracket step δ) β‖ ≤ input.Ck / |β| :=
  weightedProgression_lower_kernel_decay step bump P (by linarith [R.Xlarge]) (by linarith [R.Mpos])
    ((one_div_pos.mpr (by linarith [R.Mpos])).trans_le hδ) hβ hβ'

theorem Paper8ArcInputs.upperKernelDecay {step bump} (input : Paper8ArcInputs step bump)
    (P : ReducedPair) (X M : ℝ) (K Q : ℕ) (R : ProductRange P.r K Q X M)
    (δ : ℝ) (hδ : 1 / M ≤ δ) (hδ₁ : δ ≤ 1 / 4) (β : ℝ) (hβ : β ≠ 0) (hβ' : |β| ≤ 1 / 2) :
    ‖shortPoleKernel P X M (upperBracket step δ) β‖ ≤ input.Ck / |β| :=
  weightedProgression_upper_kernel_decay step bump P (by linarith [R.Xlarge]) (by linarith [R.Mpos])
    ((one_div_pos.mpr (by linarith [R.Mpos])).trans_le hδ) hδ₁ hβ hβ'

/-- The progression density times its physical lattice length gives the
main-term normalization from Appendix A.4. -/
theorem densitySquare_mul_length_eq_scale (P : ReducedPair) (M : ℝ) :
    densitySquare P.r * (M / (P.r : ℝ)) = expectedScale P M := by
  have hr : (0 : ℝ) < P.r := by exact_mod_cast P.hr
  have hφ : (0 : ℝ) < P.r.totient := by exact_mod_cast Nat.totient_pos.mpr P.hr
  unfold densitySquare expectedScale scaleCore
  field_simp

private theorem fixedMixedRow_eq_dominantRow (P : ReducedPair) (X M : ℝ) :
    mixedRow P.r X M = dominantRow P X M := by
  have hr : (0 : ℝ) < P.r := by exact_mod_cast P.hr
  have hpow : (P.r : ℝ) ^ (3 / 2 : ℝ) = (P.r : ℝ) * Real.sqrt P.r := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hr, Real.rpow_one]
  unfold mixedRow dominantRow dominantRowCore totientRatio
  rw [hpow]

private theorem fixedBudget_nonneg (P : ReducedPair) {X M : ℝ} {Q : ℕ}
    (hX : 2 ≤ X) (hM : 1 ≤ M) (hQ : 2 ≤ Q) : 0 ≤ budget P X M Q := by
  have hL : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hlogQ : 0 ≤ Real.log (2 * (Q : ℝ)) := Real.log_nonneg (by linarith)
  unfold budget majorRow dominantRow dominantRowCore omittedRow totientRatio
  positivity

/-- Insert an actual completed interior bump, the normalized product budget,
and the absolute series-tail moment into the fixed-cutoff exception argument. -/
private theorem existenceExceptions_budget_of_bump_data (P : ReducedPair)
    (X M : ℝ) (Q : ℕ) (hX : 2 ≤ X) (hM : 1 ≤ M) (hQ : 1 ≤ Q)
    {γ C₁ C₂ : ℝ} (hγ : 0 < γ)
    (hB : 0 ≤ budget P X M Q)
    {weighted shape err : ℕ → ℝ}
    (hweight : ∀ N ∈ targets P X, weighted N ≤ sharpCount P M N)
    (hshape : ∀ N ∈ targets P X, γ * expectedScale P M ≤ shape N)
    (hcomplete : ∀ N ∈ targets P X,
      |weighted N - shape N * (singularTrunc P.r N Q).re - err N| ≤
        γ * expectedScale P M / 16)
    (herror : (∑ N ∈ targets P X, err N ^ 2) ≤
      C₁ * (X / (P.r : ℝ)) * expectedScale P M ^ 2 * budget P X M Q)
    (htail : (∑ N ∈ targets P X, absTail P.r N Q ^ 2) ≤
      C₂ * ((X / (P.r : ℝ)) / (Q : ℝ) + Real.log X ^ 2)) :
    (existenceExceptions P X M : ℝ) ≤
      max (C₁ / (γ / 16) ^ 2) (16 * C₂) * (X / (P.r : ℝ)) *
        (budget P X M Q + 1 / (Q : ℝ) + (P.r : ℝ) * Real.log X ^ 2 / X) := by
  let A := expectedScale P M
  let Z := X / (P.r : ℝ)
  let B := budget P X M Q
  have hX0 : 0 < X := by linarith
  have hM0 : 0 < M := by linarith
  have hr : (0 : ℝ) < P.r := by exact_mod_cast P.hr
  have hφ : (0 : ℝ) < P.r.totient := by exact_mod_cast Nat.totient_pos.mpr P.hr
  have hA : 0 < A := by unfold A expectedScale scaleCore; positivity
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hγA : 0 < γ * A := mul_pos hγ hA
  have hm := existenceExceptions_le_of_bumpExpansion P X M Q hX hγA hweight hshape hcomplete
  have he : (∑ N ∈ targets P X, err N ^ 2) / (γ * A / 16) ^ 2 ≤
      (C₁ / (γ / 16) ^ 2) * Z * B := by
    calc
      _ ≤ (C₁ * Z * A ^ 2 * B) / (γ * A / 16) ^ 2 :=
        div_le_div_of_nonneg_right herror (by positivity)
      _ = _ := by field_simp [hA.ne', hγ.ne']
  have ht : (∑ N ∈ targets P X, absTail P.r N Q ^ 2) / (1 / 4 : ℝ) ^ 2 ≤
      (16 * C₂) * Z * (1 / (Q : ℝ) + (P.r : ℝ) * Real.log X ^ 2 / X) := by
    calc
      _ ≤ (C₂ * (Z / (Q : ℝ) + Real.log X ^ 2)) / (1 / 4 : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right htail (by positivity)
      _ = _ := by
        unfold Z
        have hq : (Q : ℝ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
        field_simp [hX0.ne', hr.ne', hq]
        ring
  have hu : 0 ≤ 1 / (Q : ℝ) + (P.r : ℝ) * Real.log X ^ 2 / X := by positivity
  have he' : (C₁ / (γ / 16) ^ 2) * Z * B ≤
      max (C₁ / (γ / 16) ^ 2) (16 * C₂) * Z * B :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hZ) hB
  have ht' : (16 * C₂) * Z * (1 / (Q : ℝ) + (P.r : ℝ) * Real.log X ^ 2 / X) ≤
      max (C₁ / (γ / 16) ^ 2) (16 * C₂) * Z *
        (1 / (Q : ℝ) + (P.r : ℝ) * Real.log X ^ 2 / X) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hZ) hu
  calc
    _ ≤ _ := hm.trans (add_le_add (he.trans he') (ht.trans ht'))
    _ = _ := by unfold B Z; ring

set_option maxHeartbeats 1000000 in
/-- Fixed-cutoff existence with the three progression-normalized budget rows.
The compact bump is chosen before the absolute Farey ratio, so completing all
retained arcs uses only a fixed fraction of its positive main term. -/
theorem existenceExceptions_three_rows_of_arcInputs {step : SmoothCutoffStep}
    {bump : SmoothInteriorBump} (input : Paper8ArcInputs step bump) :
    FixedExistenceThreeRowsStatement := by
  intro hGRH
  obtain ⟨γ, R, hγ, hR, hmass⟩ := arithmeticKernel_bump_lower bump
  obtain ⟨Ct, hCt, htail⟩ := absTail_sq_sum_le_targets
  have hC : 0 < input.C := by linarith [input.one_le_C]
  have hCk : 0 < input.Ck := by linarith [input.one_le_Ck]
  let E := Real.exp 2 * (48 * input.Ck * input.Ck)
  have hE : 0 < E := by dsimp [E]; positivity
  let Ce := Real.exp 4 * (3 * (input.C * input.C))
  let c : ℝ := min 1 (min (γ / (16 * E)) (1 / (R + 1)))
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hc₁ : c ≤ 1 := min_le_left _ _
  have hcE : E * c ≤ γ / 16 := by
    have hle : c ≤ γ / (16 * E) := (min_le_right _ _).trans (min_le_left _ _)
    calc
      E * c ≤ E * (γ / (16 * E)) := mul_le_mul_of_nonneg_left hle hE.le
      _ = _ := by field_simp
  have hcR : c ≤ 1 / (R + 1) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨max (Ce / (γ / 16) ^ 2) (16 * Ct), 2, c,
    (show 0 < 16 * Ct by positivity).trans_le (le_max_right _ _), le_rfl, hc, hc₁, ?_⟩
  intro P X M K Q hX hM hMX hrX hK hQ hQ₂
  have hM₀ : 0 < M := by linarith
  have hX₀ : 0 ≤ X := by linarith
  have hr : (0 : ℝ) < P.r := by exact_mod_cast P.hr
  have hK₀ : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hQ' : (Q : ℝ) ≤ c * (K : ℝ) := by
    rw [hQ]
    exact Nat.floor_le (by positivity)
  have hQK : Q ≤ K := by
    exact_mod_cast hQ'.trans (mul_le_of_le_one_left hK₀ hc₁)
  have range : ProductRange P.r K Q X M := ⟨hX, P.hr, hrX, hM, hMX, hK, hQ₂, hQK⟩
  have hQ₂' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ₂
  have hKsq : (K : ℝ) ^ 2 ≤ M / (P.r : ℝ) := by
    have hm : 0 ≤ M / (P.r : ℝ) := by positivity
    have hk : (K : ℝ) ≤ Real.sqrt (M / (P.r : ℝ)) := by
      rw [hK]
      exact Nat.floor_le (Real.sqrt_nonneg _)
    have h := pow_le_pow_left₀ hK₀ hk 2
    rwa [Real.sq_sqrt hm] at h
  have hRlength : R ≤ M / (P.r : ℝ) := by
    have hh := hQ₂'.trans (hQ'.trans (mul_le_mul_of_nonneg_right hcR hK₀))
    rw [div_mul_eq_mul_div, one_mul] at hh
    have hs := (le_div_iff₀ (show 0 < R + 1 by positivity)).mp hh
    nlinarith [sq_nonneg ((K : ℝ) - 1), hKsq]
  have hKQ : (K : ℝ) * (Q : ℝ) ≤ c * (M / (P.r : ℝ)) := by
    calc
      _ ≤ (K : ℝ) * (c * (K : ℝ)) := mul_le_mul_of_nonneg_left hQ' hK₀
      _ = c * (K : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hKsq hc.le
  obtain ⟨err, hcomplete₀, herror₀⟩ := weightedArcExpansion_of_moments range
    hC.le hCk.le hCk.le bump.range
    (input.bumpKernelDecay P X M K Q range) (input.longKernelDecay P X hX)
    (input.bumpMoments hGRH P X M K Q range)
  have hcomplete (N : ℕ) (hN : N ∈ targets P X) :
      |weightedPrimeCount P M bump.weight N -
        densitySquare P.r * arithmeticKernel P M bump.weight N * (singularTrunc P.r N Q).re - err N| ≤
        γ * expectedScale P M / 16 := by
    have hρ : 0 ≤ densitySquare P.r := by unfold densitySquare; positivity
    calc
      _ ≤ Real.exp 2 * (48 * input.Ck * input.Ck * densitySquare P.r * K * Q) :=
        hcomplete₀ N hN
      _ = (E * densitySquare P.r) * ((K : ℝ) * Q) := by unfold E; ring
      _ ≤ (E * densitySquare P.r) * (c * (M / (P.r : ℝ))) :=
        mul_le_mul_of_nonneg_left hKQ (mul_nonneg hE.le hρ)
      _ = (E * c) * (densitySquare P.r * (M / (P.r : ℝ))) := by ring
      _ ≤ (γ / 16) * (densitySquare P.r * (M / (P.r : ℝ))) :=
        mul_le_mul_of_nonneg_right hcE (by positivity)
      _ = _ := by rw [densitySquare_mul_length_eq_scale]; ring
  have hshape (N : ℕ) (hN : N ∈ targets P X) :
      γ * expectedScale P M ≤ densitySquare P.r * arithmeticKernel P M bump.weight N := by
    have htarget := (mem_targets hX₀).mp hN
    have hNmass := hmass P N M hM₀ (hMX.trans htarget.1) htarget.2.2.2 hRlength
    calc
      _ = densitySquare P.r * (γ * (M / (P.r : ℝ))) := by
        rw [← densitySquare_mul_length_eq_scale P M]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hNmass (by unfold densitySquare; positivity)
  have herror : (∑ N ∈ targets P X, err N ^ 2) ≤
      Ce * (X / (P.r : ℝ)) * expectedScale P M ^ 2 * budget P X M Q := by
    refine herror₀.trans_eq ?_
    simp only [one_pow, one_mul]
    rw [fixedMixedRow_eq_dominantRow P X M]
    unfold Ce budgetNormalizer budget expectedScale
    ring
  exact existenceExceptions_budget_of_bump_data P X M Q hX hM (by omega)
    hγ (fixedBudget_nonneg P hX hM hQ₂)
    (fun N _ => bumpWeightedPrimeCount_le_sharpCount P hM₀ bump N)
    hshape hcomplete herror (htail P X Q hX (by omega))

/-- Uniform fixed-cutoff existence, in the precise quantifier order of
`FixedExistenceStatement`. -/
theorem existenceExceptions_le_of_arcInputs {step : SmoothCutoffStep}
    {bump : SmoothInteriorBump} (input : Paper8ArcInputs step bump) :
    FixedExistenceStatement :=
  fixedExistence_of_threeRows (existenceExceptions_three_rows_of_arcInputs input)

end

end FareyGoldbach.APAsymmetricGoldbach

open MeasureTheory Set
open scoped BigOperators

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

/-- The smooth explicit formula, damped single-character variance, and
full-circle true-prime energy are the analytic inputs for the two endpoints. -/
structure Paper8AnalyticInputs (step : SmoothCutoffStep) (bump : SmoothInteriorBump) where
  characters : ShortLongAnalyticInputs step bump
  energyConstant : ℝ
  energyConstant_nonneg : 0 ≤ energyConstant
  longPrimeEnergy : DirichletGRH → ∀ (P : ReducedPair) (X : ℝ), 2 ≤ X →
    (P.r : ℝ) ≤ X ^ (2 / 5 : ℝ) →
    (∫ α in (0 : ℝ)..1, ‖longPrimeEndpoint P X α‖ ^ 2) ≤
      energyConstant * (X * Real.log X / (P.r.totient : ℝ))

private theorem productRange_mass_ge_one {P : ReducedPair} {K Q : ℕ} {X M : ℝ}
    (R : ProductRange P.r K Q X M) : 1 ≤ M / (P.r : ℝ) := by
  have hM : 0 ≤ M := by linarith [R.Mpos]
  have hK : (2 : ℝ) ≤ K := by exact_mod_cast R.Qpos.trans R.Qbound
  have hf : (K : ℝ) ≤ Real.sqrt (M / (P.r : ℝ)) := by
    rw [R.centerOrder]
    exact Nat.floor_le (Real.sqrt_nonneg _)
  have hs := Real.sq_sqrt (show 0 ≤ M / (P.r : ℝ) by positivity)
  nlinarith [hK.trans hf]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- Derive all product moment inputs from the three scalar analytic inputs. -/
def Paper8AnalyticInputs.toArcInputs {step : SmoothCutoffStep} {bump : SmoothInteriorBump}
    (input : Paper8AnalyticInputs step bump) : Paper8ArcInputs step bump := by
  classical
  let I := input.characters
  let B := ∫ x in Ioi (0 : ℝ), |deriv bump.weight x|
  let H := shortKernelEnvelope bump
  let T := Classical.choose inv_totient_le_loglog_cutoff
  have hT := Classical.choose_spec inv_totient_le_loglog_cutoff
  let E := 2 * I.longConstant + 4 * (1 + 2 * (dampedPrimePowerConstant + 8 * (2 : ℝ) ^ 16)) ^ 2
  let CA := 5 * H^2 * E
  let CL := input.energyConstant
  let SB := 144 * I.shortConstant ^ 2 +
    2 * (1 + 2 * (2 * primePowerChebyshevConstant + 11 * (2 : ℝ)^16)) ^ 2
  let SI := (144 * I.shortConstant ^ 2 +
    2 * (1 + 2 * (2 * primePowerChebyshevConstant + (8 + 3 * B) * (2 : ℝ)^16)) ^ 2) *
    (1 + Real.log 4) ^ 2
  let CO := H^2 * T^2
  let C := 1 + CA + (72 * 73 : ℝ) + CL + SB + SI + CO
  have hB : 0 ≤ B := integral_nonneg (fun _ => abs_nonneg _)
  have hH : 0 ≤ H := by
    change 0 ≤ 5 + B
    linarith
  have hCA : 0 ≤ CA := by
    have hI := I.longConstant_pos
    dsimp [CA, E]
    positivity
  have hCL : 0 ≤ CL := input.energyConstant_nonneg
  have hSB : 0 ≤ SB := by dsimp [SB]; positivity
  have hSI : 0 ≤ SI := by dsimp [SI]; positivity
  have hCO : 0 ≤ CO := by dsimp [CO]; positivity
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hCA' : CA ≤ C := by dsimp [C]; linarith
  have hCH' : (72 * 73 : ℝ) ≤ C := by dsimp [C]; linarith
  have hCL' : CL ≤ C := by dsimp [C]; linarith
  have hSB' : SB ≤ C := by dsimp [C]; linarith
  have hSI' : SI ≤ C := by dsimp [C]; linarith
  have hCO' : CO ≤ C := by dsimp [C]; linarith
  have hEnergy (hGRH : DirichletGRH) (P : ReducedPair) (X : ℝ) (hX : 2 ≤ X)
      (hr : (P.r : ℝ) ≤ X ^ (2 / 5 : ℝ)) :
      (∫ α in (0 : ℝ)..1, ‖longPrimeEndpoint P X α‖ ^ 2) ≤
        C * (X * Real.log X / (P.r.totient : ℝ)) := by
    have hL : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    exact (input.longPrimeEnergy hGRH P X hX hr).trans (mul_le_mul_of_nonneg_right hCL' (by positivity))
  have produce (hGRH : DirichletGRH) (P : ReducedPair) (X M : ℝ) (K Q : ℕ)
      (R : ProductRange P.r K Q X M) (w : ℝ → ℝ) (D : ℝ)
      (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
      (henv : ∀ β, |β| ≤ 1 / 2 → ‖shortPoleKernel P X M w β‖ ≤ H * (M / (P.r : ℝ)) ∧
        (β ≠ 0 → ‖shortPoleKernel P X M w β‖ ≤ H / |β|))
      (hshort : ∀ α, ‖(weightedArcData P X M K Q w).shortError α‖ ^ 2 ≤
        C * (D ^ 2 * M * Real.sqrt (M / (P.r : ℝ)) * (Real.log (2 * (P.r : ℝ) * M)) ^ 2)) :
      ProductMomentBounds (weightedArcData P X M K Q w) P.r Q X M D C C C C C := by
    have hX : 0 < X := by linarith [R.Xlarge]
    have hM : 0 < M := by linarith [R.Mpos]
    have hK : 0 < K := (by decide : 0 < 2).trans_le (R.Qpos.trans R.Qbound)
    have hlow (β : ℝ) (hβ : |β| ≤ 1 / 2) :
        ‖shortPoleKernel P X M w β‖ ^ 2 ≤ H^2 * (M / (P.r : ℝ))^2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (henv β hβ).1 2).trans_eq (mul_pow _ _ _)
    have hfar (β : ℝ) (hβ : β ≠ 0) (hβ' : |β| ≤ 1 / 2) :
        ‖shortPoleKernel P X M w β‖ ^ 2 ≤ H^2 / β^2 :=
      (pow_le_pow_left₀ (norm_nonneg _) ((henv β hβ').2 hβ) 2).trans_eq (by rw [div_pow, sq_abs])
    have hMajor := majorMoment_weighted_le I hGRH P R w hw (sq_nonneg H) hlow hfar
    have hSum : 0 ≤ ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q P.r),
        (q : ℝ) * (ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have hHarm := harmonicMoment_le P.r Q ((by decide : 1 ≤ 2).trans R.Qpos)
    have hQlog : 0 ≤ Real.log (2 * (Q : ℝ)) := Real.log_nonneg (by
      have hQ : (2 : ℝ) ≤ Q := by exact_mod_cast R.Qpos
      linarith)
    let L := Real.log (Real.log (3 * (Q : ℝ)))
    have hTQ : 0 ≤ T * L / (Q : ℝ) :=
      (show (0 : ℝ) ≤ 1 / Q.totient by positivity).trans (hT.2 Q Q R.Qpos le_rfl)
    have hOmit := weightedArcData_omittedPointwise_of_totient (w := w) (Q := Q) hK hH hTQ
      (fun β hβ => (henv β hβ).1) (fun q hq _ => hT.2 Q q R.Qpos hq.le)
    have hOmit' (α : ℝ) : ‖(weightedArcData P X M K Q w).omittedPole α‖ ^ 2 ≤
        C * ((M / P.r.totient) ^ 2 * L ^ 2 / (Q : ℝ) ^ 2) := by
      calc
        _ ≤ (H * (M / P.r.totient) * (T * L / (Q : ℝ))) ^ 2 := hOmit α
        _ = CO * ((M / P.r.totient) ^ 2 * L ^ 2 / (Q : ℝ) ^ 2) := by dsimp [CO]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCO' (by positivity)
    refine weightedArcData_moments_of_bounds hX hw ?_ (hHarm.trans (mul_le_mul_of_nonneg_right hCH' hQlog))
      (hEnergy hGRH P X R.Xlarge R.rBound) hshort hOmit'
    exact hMajor.trans (by gcongr)
  have brackets (hGRH : DirichletGRH) (P : ReducedPair) (X M : ℝ) (K Q : ℕ)
      (R : ProductRange P.r K Q X M) (upper : Bool) (δ : ℝ) (hδ₁ : 1 / M ≤ δ) (hδ₂ : δ ≤ 1 / 4) :
      ProductMomentBounds (weightedArcData P X M K Q (stepBracketProfile step upper δ)) P.r Q X M
        (1 + Real.log (1 / δ)) C C C C C := by
    have hM : 0 < M := by linarith [R.Mpos]
    have hX : 0 < X := by linarith [R.Xlarge]
    have hδ : 0 < δ := (one_div_pos.mpr hM).trans_le hδ₁
    refine produce hGRH P X M K Q R _ _ (fun x => ?_) ?_ ?_
    · cases upper <;> exact step.range _
    · intro β hβ
      exact shortKernel_bracket_envelope step bump P.hr P.hb₁ upper hX hM
        (productRange_mass_ge_one R) hδ hδ₂ hβ
    · intro α
      exact (weightedArcData_bracket_shortPointwise I hGRH upper R hδ₁ hδ₂ α).trans
        (mul_le_mul_of_nonneg_right hSB' (by positivity))
  refine ⟨C, hC, ?_, fun hG P X M K Q R => brackets hG P X M K Q R false,
    fun hG P X M K Q R => brackets hG P X M K Q R true⟩
  intro hGRH P X M K Q R
  have hM : 0 < M := by linarith [R.Mpos]
  have hX : 0 < X := by linarith [R.Xlarge]
  refine produce hGRH P X M K Q R bump.weight 1 bump.range ?_ ?_
  · intro β hβ
    exact shortKernel_bump_envelope bump P.hr P.hb₁ hX hM (productRange_mass_ge_one R) hβ
  · intro α
    have hh := weightedArcData_bump_shortPointwise I hGRH R α
    calc
      _ ≤ SI * ((1 : ℝ) ^ 2 * M * Real.sqrt (M / (P.r : ℝ)) * (Real.log (2 * (P.r : ℝ) * M)) ^ 2) :=
        hh.trans_eq (by dsimp [SI, B]; ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right hSI' (by positivity)

end

end FareyGoldbach.APAsymmetricGoldbach

open Filter
open scoped Topology BigOperators

namespace FareyGoldbach.APAsymmetricGoldbach

theorem geometricGrid_covers {M₀ X τ : ℝ}
    (hM₀ : 0 < M₀) (hM₀X : M₀ ≤ X) (hτ : 0 < τ) :
    ∃ n : ℕ, ∀ M : ℝ, M₀ ≤ M → M ≤ X →
      ∃ A B : ℝ, B ∈ insert X (((Finset.range n).filter
        (fun j => M₀ * (1 + τ)^j < X)).image (fun j => M₀ * (1 + τ)^j)) ∧
        A ∈ insert X (((Finset.range n).filter (fun j => M₀ * (1 + τ)^j < X)).image
          (fun j => M₀ * (1 + τ)^j)) ∧
          A ≤ M ∧ M ≤ B ∧ B ≤ (1 + τ) * A := by
  classical
  let raw : ℕ → ℝ := fun j => M₀ * (1 + τ)^j
  have hraw : Tendsto raw atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < 1 + τ by linarith)).const_mul_atTop hM₀
  obtain ⟨n₀, hn₀⟩ := (hraw.eventually_ge_atTop X).exists
  let G := insert X (((Finset.range n₀).filter (fun j => raw j < X)).image raw)
  have hXG : X ∈ G := Finset.mem_insert_self _ _
  have hrawG {j : ℕ} (hj : j < n₀) (hsize : raw j < X) : raw j ∈ G := by
    exact Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hsize⟩, rfl⟩)
  have h₀G : M₀ ∈ G := by
    rcases eq_or_lt_of_le hM₀X with hEq | hLt
    · rwa [hEq]
    · have hn : 0 < n₀ := by
        by_contra h
        have hn₀z : n₀ = 0 := by omega
        have hbad : X ≤ M₀ := by simpa [hn₀z, raw] using hn₀
        exact (not_le_of_gt hLt) hbad
      have hm : raw 0 < X := by simpa [raw] using hLt
      simpa [raw] using hrawG hn hm
  refine ⟨n₀, fun M h₀ hMX => ?_⟩
  have hhit : ∃ j : ℕ, M ≤ raw j := ⟨n₀, hMX.trans hn₀⟩
  let k := Nat.find hhit
  have hk : k ≤ n₀ := Nat.find_min' hhit (hMX.trans hn₀)
  have hMhit : M ≤ raw k := Nat.find_spec hhit
  change ∃ A B : ℝ, B ∈ G ∧ A ∈ G ∧ A ≤ M ∧ M ≤ B ∧ B ≤ (1 + τ) * A
  cases hval : k with
  | zero =>
      have hM₁ : M ≤ M₀ := by simpa [hval, raw] using hMhit
      refine ⟨M₀, M₀, h₀G, h₀G, h₀, hM₁, ?_⟩
      exact le_mul_of_one_le_left hM₀.le (by linarith)
  | succ j =>
      have hj : j < n₀ := by omega
      have hjk : j < Nat.find hhit := by change j < k; omega
      have hleft : raw j < M := lt_of_not_ge (Nat.find_min hhit hjk)
      have hright : M ≤ raw (j + 1) := by simpa [hval] using hMhit
      refine ⟨raw j, min X (raw (j + 1)), ?_, hrawG hj (hleft.trans_le hMX),
        hleft.le, le_min hMX hright, ?_⟩
      · rcases le_total X (raw (j + 1)) with h | h
        · rwa [min_eq_left h]
        · by_cases heq : raw (j + 1) = X
          · simpa [heq] using hXG
          · have hlt : raw (j + 1) < X := lt_of_le_of_ne h heq
            have hj₁ : j + 1 < n₀ := by
              have hno : j + 1 ≠ n₀ := by
                intro hEq
                rw [hEq] at hlt
                exact (not_le_of_gt hlt) hn₀
              omega
            rw [min_eq_right h]
            exact hrawG hj₁ hlt
      · calc
          min X (raw (j + 1)) ≤ raw (j + 1) := min_le_right _ _
          _ = (1 + τ) * raw j := by dsimp [raw]; rw [pow_succ]; ring

end FareyGoldbach.APAsymmetricGoldbach

open scoped BigOperators Topology
open Filter

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

private theorem cutoffScale_pos (P : ReducedPair) {M : ℝ} (hM : 0 < M) :
    0 < expectedScale P M := by
  have hr : (0 : ℝ) < P.r := by exact_mod_cast P.hr
  have hφ : (0 : ℝ) < P.r.totient := by exact_mod_cast Nat.totient_pos.mpr P.hr
  unfold expectedScale scaleCore
  positivity

private theorem grid_bad_card (S : Finset ℕ) (f : ℕ → ℝ) {η : ℝ}
    (hη : 0 < η) :
    (((S.filter fun N => η < |f N|).card : ℕ) : ℝ) ≤
      (∑ N ∈ S, (f N) ^ 2) / η ^ 2 := by
  classical
  apply (le_div_iff₀ (sq_pos_of_pos hη)).mpr
  have hA (N : ℕ) (hN : N ∈ S.filter fun N => η < |f N|) : η ≤ ‖(f N : ℂ)‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using (Finset.mem_filter.mp hN).2.le
  have h := card_mul_sq_le_sum (Finset.filter_subset _ S) (fun N => (f N : ℂ)) hη.le hA
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

private theorem grid_two_bad_card (G : Finset ℝ) (S : Finset ℕ)
    (f : ℝ → ℕ → ℝ) {η U : ℝ} (hη : 0 < η)
    (he : (∑ m ∈ G, ∑ N ∈ S, (f m N) ^ 2) ≤ U) :
    ((G.biUnion fun m => S.filter fun N => η < |f m N|).card : ℝ) ≤ U / η ^ 2 := by
  classical
  let Z (m : ℝ) := S.filter fun N => η < |f m N|
  calc
    _ ≤ ∑ m ∈ G, ((Z m).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := G) (t := Z))
    _ ≤ ∑ m ∈ G, (∑ N ∈ S, (f m N) ^ 2) / η ^ 2 :=
      Finset.sum_le_sum fun m _ => grid_bad_card S (f m) hη
    _ ≤ _ := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right he (sq_nonneg _)

/-- Simultaneous sharp interpolation with one tail test and one series cap.
Only the two Fourier residual energies are summed over the cutoff grid. -/
theorem simultaneous_from_bracket_grid
    (P : ReducedPair) {X M₀ τ η H Δ clip comp U₁ U₂ U₃ V : ℝ}
    (hX : 2 ≤ X) (hM₀ : 1 ≤ M₀) (hτ : 0 ≤ τ) (hη : 0 < η) (hH : 0 < H)
    (hΔ : 0 < Δ) (hclip : 0 ≤ clip) (hcomp : 0 ≤ comp)
    (step : SmoothCutoffStep) (G : Finset ℝ) (Q : ℝ → ℕ) (Q₀ : ℕ)
    (shape₁ shape₂ err₁ err₂ : ℝ → ℕ → ℝ)
    (hG : ∀ m ∈ G, M₀ ≤ m)
    (hQ : ∀ m ∈ G, Q₀ ≤ Q m)
    (hcover : ∀ M : ℝ, M₀ ≤ M → M ≤ X →
      ∃ a ∈ G, ∃ b ∈ G, a ≤ M ∧ M ≤ b ∧ b ≤ (1 + τ) * a)
    (hw₁ : ∀ m ∈ G, ∀ N ∈ targets P X,
      0 ≤ shape₁ m N ∧ |shape₁ m N - expectedScale P m| ≤ clip * expectedScale P m ∧
      |weightedPrimeCount P m (lowerBracket step Δ) N -
        shape₁ m N * (singularTrunc P.r N (Q m)).re - err₁ m N| ≤ comp * expectedScale P m)
    (hw₂ : ∀ m ∈ G, ∀ N ∈ targets P X,
      0 ≤ shape₂ m N ∧ |shape₂ m N - expectedScale P m| ≤ clip * expectedScale P m ∧
      |weightedPrimeCount P m (upperBracket step Δ) N -
        shape₂ m N * (singularTrunc P.r N (Q m)).re - err₂ m N| ≤ comp * expectedScale P m)
    (he₁ : (∑ m ∈ G, ∑ N ∈ targets P X, (err₁ m N / expectedScale P m) ^ 2) ≤ U₁)
    (he₂ : (∑ m ∈ G, ∑ N ∈ targets P X, (err₂ m N / expectedScale P m) ^ 2) ≤ U₂)
    (he₃ : (∑ N ∈ targets P X, absTail P.r N Q₀ ^ 2) ≤ U₃)
    (hserie : (∑ N ∈ targets P X, series P.r N ^ 2) ≤ V) :
    ∃ E : Finset ℕ, E ⊆ targets P X ∧
      (E.card : ℝ) ≤ U₁ / η ^ 2 + U₂ / η ^ 2 + U₃ / η ^ 2 + V / H ^ 2 ∧
      ∀ N ∈ targets P X, N ∉ E → ∀ M : ℝ, M₀ ≤ M → M ≤ X →
        |sharpCount P M N - expectedScale P M * series P.r N| ≤
          ((clip * H + (2 + clip) * η + comp) * (1 + τ) + τ * H) *
            expectedScale P M := by
  classical
  let S := targets P X
  let bad₁ := G.biUnion fun m => S.filter fun N => η < |err₁ m N / expectedScale P m|
  let bad₂ := G.biUnion fun m => S.filter fun N => η < |err₂ m N / expectedScale P m|
  let bad₃ := S.filter fun N => η < |absTail P.r N Q₀|
  let bad₄ := S.filter fun N => H < |series P.r N|
  let E := bad₁ ∪ bad₂ ∪ bad₃ ∪ bad₄
  let ε := clip * H + (2 + clip) * η + comp
  have hf {f : ℝ → ℕ → ℝ} : G.biUnion (fun m => S.filter fun N => η < |f m N|) ⊆ S := by
    intro N hN
    obtain ⟨m, _, h⟩ := Finset.mem_biUnion.mp hN
    exact (Finset.mem_filter.mp h).1
  have he' : E ⊆ S := Finset.union_subset
    (Finset.union_subset (Finset.union_subset hf hf) (Finset.filter_subset _ _))
    (Finset.filter_subset _ _)
  refine ⟨E, he', ?_, ?_⟩
  · have hc₁ := grid_two_bad_card G S (fun m N => err₁ m N / expectedScale P m) hη he₁
    have hc₂ := grid_two_bad_card G S (fun m N => err₂ m N / expectedScale P m) hη he₂
    have hc₃ := (grid_bad_card S (fun N => absTail P.r N Q₀) hη).trans
      (div_le_div_of_nonneg_right he₃ (sq_nonneg η))
    have hc₄ := (grid_bad_card S (series P.r) hH).trans
      (div_le_div_of_nonneg_right hserie (sq_nonneg H))
    have hcard (a b : Finset ℕ) : ((a ∪ b).card : ℝ) ≤ (a.card : ℝ) + b.card := by
      exact_mod_cast Finset.card_union_le a b
    change ((bad₁ ∪ bad₂ ∪ bad₃ ∪ bad₄).card : ℝ) ≤ _
    exact (hcard (bad₁ ∪ bad₂ ∪ bad₃) bad₄).trans
      (add_le_add ((hcard (bad₁ ∪ bad₂) bad₃).trans
        (add_le_add ((hcard bad₁ bad₂).trans (add_le_add hc₁ hc₂)) hc₃)) hc₄)
  · intro N hN hnE M hM hMX
    have hN' := (mem_targets (by linarith : 0 ≤ X)).mp hN
    have hn : 0 < N := by
      have : (0 : ℝ) < N := by linarith [hN'.1]
      exact_mod_cast this
    have hs := (series_even_lower P.r N hn hN'.2.2.1).1
    have hseries₀ : 0 ≤ series P.r N := by linarith
    have hnot₁ : N ∉ bad₁ := fun h => hnE
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    have hnot₂ : N ∉ bad₂ := fun h => hnE
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    have hnot₃ : N ∉ bad₃ := fun h => hnE (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hnot₄ : N ∉ bad₄ := fun h => hnE (Finset.mem_union_right _ h)
    have htail : absTail P.r N Q₀ ≤ η := le_trans (le_abs_self _)
      (le_of_not_gt (fun h => hnot₃ (Finset.mem_filter.mpr ⟨hN, h⟩)))
    have hcap : series P.r N ≤ H := le_trans (le_abs_self _)
      (le_of_not_gt (fun h => hnot₄ (Finset.mem_filter.mpr ⟨hN, h⟩)))
    have hε : 0 ≤ ε := by
      dsimp [ε]
      positivity
    have hg (m : ℝ) (hm : m ∈ G) :
        |sharpCount P m N - expectedScale P m * series P.r N| ≤ ε * expectedScale P m := by
      have hm₀ : 0 < m := by linarith [hG m hm]
      have hA := cutoffScale_pos P hm₀
      have he₁' : |err₁ m N / expectedScale P m| ≤ η := le_of_not_gt (fun ht =>
        hnot₁ (Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_filter.mpr ⟨hN, ht⟩⟩))
      have he₂' : |err₂ m N / expectedScale P m| ≤ η := le_of_not_gt (fun ht =>
        hnot₂ (Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_filter.mpr ⟨hN, ht⟩⟩))
      have hErr (z : ℝ) (hz : |z / expectedScale P m| ≤ η) :
          |z| ≤ η * expectedScale P m := by
        rw [abs_div, abs_of_pos hA] at hz
        exact (div_le_iff₀ hA).mp hz
      have htr : |(singularTrunc P.r N (Q m)).re - series P.r N| ≤ η := by
        rw [abs_sub_comm]
        exact (series_sub_trunc_le_absTail _ _ _ hn).trans
          ((absTail_antitone P.r N hn (hQ m hm)).trans htail)
      obtain ⟨ha₁, hb₁, hc₁⟩ := hw₁ m hm N hN
      obtain ⟨ha₂, hb₂, hc₂⟩ := hw₂ m hm N hN
      obtain ⟨hl, hu⟩ := weightedPrimeCount_brackets P N hm₀ hΔ step
      have hw := sharpBracket_error_of_expansion hseries₀ htr hl hu ha₁ ha₂ hb₁ hb₂ hc₁ hc₂
      have hh₁ := hErr _ he₁'
      have hh₂ := hErr _ he₂'
      have hcap' := mul_le_mul_of_nonneg_left hcap hclip
      have hmCap := mul_le_mul_of_nonneg_left hcap' hA.le
      dsimp [ε]
      nlinarith [hw, max_le hh₁ hh₂]
    obtain ⟨a, ha, b, hb, hAM, hMB, hBA⟩ := hcover M hM hMX
    have h := sharpCount_grid_interpolate P N
      (show 0 ≤ a by linarith [hG a ha]) hAM hMB hBA hτ hε hseries₀ (hg a ha) (hg b hb)
    exact h.trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hcap hτ) _)
      (cutoffScale_pos P (by linarith)).le)

end

end FareyGoldbach.APAsymmetricGoldbach

open Filter Set
open scoped Topology

namespace FareyGoldbach.APAsymmetricGoldbach

/-- A fixed-tolerance statement for every positive tolerance yields one set
and one error sequence, with both normalized errors tending to zero. -/
theorem simultaneousSharp_of_eventually_tolerant
    {X M₀ : ℕ → ℝ} {P : ℕ → ReducedPair}
    (hX : ∀ᶠ j in atTop, 0 ≤ X j)
    (htol : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∃ E : Finset ℕ,
      E ⊆ targets (P j) (X j) ∧
      (E.card : ℝ) / (X j / ((P j).r : ℝ)) ≤ ε ∧
      ∀ N ∈ targets (P j) (X j), N ∉ E →
        ∀ M, M₀ j ≤ M → M ≤ X j →
          |sharpCount (P j) M N - expectedScale (P j) M * series (P j).r N| ≤
            ε * expectedScale (P j) M) : SimultaneousSharpConclusion X M₀ P := by
  classical
  let Good (j : ℕ) (ε : ℝ) (E : Finset ℕ) : Prop :=
    E ⊆ targets (P j) (X j) ∧
      (E.card : ℝ) / (X j / ((P j).r : ℝ)) ≤ ε ∧
      ∀ N ∈ targets (P j) (X j), N ∉ E →
        ∀ M, M₀ j ≤ M → M ≤ X j →
          |sharpCount (P j) M N - expectedScale (P j) M * series (P j).r N| ≤
            ε * expectedScale (P j) M
  let S (j : ℕ) : Finset ℕ := insert 0 ((Finset.range (j+1)).filter
    (fun k => ∃ E : Finset ℕ, Good j ((k : ℝ)⁻¹) E))
  have hSne (j : ℕ) : (S j).Nonempty := ⟨0, Finset.mem_insert_self ..⟩
  let K (j : ℕ) := (S j).max' (hSne j)
  have hgood (j : ℕ) (hj : 0 < K j) : ∃ E, Good j (((K j) : ℝ)⁻¹) E := by
    have hm : K j ∈ S j := Finset.max'_mem _ _
    exact (Finset.mem_filter.mp ((Finset.mem_insert.mp hm).resolve_left hj.ne')).2
  have hK : Tendsto K atTop atTop := by
    apply tendsto_atTop.2
    intro k
    by_cases hk : k = 0
    · subst k
      exact Eventually.of_forall fun j => Nat.zero_le (K j)
    · have hkr : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      filter_upwards [htol ((k : ℝ)⁻¹) (inv_pos.mpr hkr), eventually_ge_atTop k] with j hj hkj
      apply Finset.le_max' _ _
      apply Finset.mem_insert_of_mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkj), hj⟩
  let ε (j : ℕ) := (((K j):ℝ)⁻¹)
  let E (j : ℕ) : Finset ℕ := if h : 0 < K j then (hgood j h).choose else ∅
  have hgoodE (j : ℕ) (hj : 0 < K j) : Good j (ε j) (E j) := by
    dsimp [E, ε]
    rw [dite_eq_left hj]
    exact (hgood j hj).choose_spec
  have hKpos : ∀ᶠ j in atTop, 0 < K j := hK.eventually_gt_atTop 0
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp hK)
  refine ⟨E, ε, ?_, ?_, hε, ?_⟩
  · intro j
    by_cases hj : 0 < K j
    · exact (hgoodE j hj).1
    · simp [E, hj]
  · apply squeeze_zero' _ _ hε
    · exact hX.mono fun j hj => div_nonneg (Nat.cast_nonneg _) (div_nonneg hj (Nat.cast_nonneg _))
    · exact hKpos.mono fun j hj => (hgoodE j hj).2.1
  · exact hKpos.mono fun j hj => ⟨inv_nonneg.mpr (Nat.cast_nonneg _), (hgoodE j hj).2.2⟩

end FareyGoldbach.APAsymmetricGoldbach

open scoped BigOperators Topology
open Filter

namespace FareyGoldbach.APAsymmetricGoldbach

noncomputable section

private theorem sameMixedRow (P : ReducedPair) (X M : ℝ) :
    mixedRow P.r X M = dominantRow P X M := by
  have hr : (0 : ℝ) < P.r := by exact_mod_cast P.hr
  have hpow : (P.r : ℝ) ^ (3 / 2 : ℝ) = (P.r : ℝ) * Real.sqrt P.r := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hr, Real.rpow_one]
  unfold mixedRow dominantRow dominantRowCore totientRatio
  rw [hpow]

private theorem scale_eq_density_mul (P : ReducedPair) (M : ℝ) :
    expectedScale P M = densitySquare P.r * (M / (P.r : ℝ)) := by
  have hr : (P.r : ℝ) ≠ 0 := by exact_mod_cast P.hr.ne'
  have hp : (P.r.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr P.hr).ne'
  unfold expectedScale scaleCore densitySquare
  field_simp

private theorem log_over_sqrt_le_two {X : ℝ} (hX : 0 < X) :
    Real.log X / Real.sqrt X ≤ 2 := by
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.2 hX
  have hlog : Real.log X = 2 * Real.log (Real.sqrt X) := by
    rw [← Real.sq_sqrt hX.le, Real.log_pow]
    norm_num
  apply (div_le_iff₀ hs).2
  linarith [Real.log_le_sub_one_of_pos hs]

private theorem positive_expected (P : ReducedPair) {M : ℝ} (hM : 0 < M) :
    0 < expectedScale P M := by
  have hr : (0 : ℝ) < P.r := by exact_mod_cast P.hr
  have hφ : (0 : ℝ) < P.r.totient := by exact_mod_cast Nat.totient_pos.mpr P.hr
  unfold expectedScale scaleCore
  positivity

private theorem densityShape_nonneg (P : ReducedPair) (M : ℝ) (w : ℝ → ℝ) (N : ℕ)
    (hw : ∀ t, 0 ≤ w t) :
    0 ≤ densitySquare P.r * arithmeticKernel P M w N := by
  apply mul_nonneg (sq_nonneg _)
  unfold arithmeticKernel weightedConv
  exact Finset.sum_nonneg (fun n _ => mul_nonneg (hw _) (by norm_num))

private theorem errorSums_div_scale {P : ReducedPair} {T : Finset ℕ}
    {M X A : ℝ} {e : ℕ → ℝ} (hM : 0 < M)
    (he : (∑ N ∈ T, e N ^ 2) ≤ A * budgetNormalizer P.r X M) :
    (∑ N ∈ T, (e N / expectedScale P M) ^ 2) ≤ A * (X / (P.r : ℝ)) := by
  have hS := positive_expected P hM
  simp only [div_pow, ← Finset.sum_div]
  apply (div_le_iff₀ (sq_pos_of_pos hS)).2
  exact he.trans_eq (by unfold budgetNormalizer expectedScale; ring)

private theorem capped_grid_budget (P : ReducedPair) {X M₀ τ : ℝ} {n : ℕ}
    (hX : 1 ≤ X) (hM₀ : 0 < M₀) (hMX : M₀ ≤ X) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hT : 8 ≤ Real.log (2 * (P.r : ℝ) * M₀)) :
    let G := insert X (((Finset.range n).filter (fun j => M₀ * (1 + τ)^j < X)).image
      (fun j => M₀ * (1 + τ)^j))
    (∑ m ∈ G, dominantRow P X m) ≤ (10 / τ) * dominantRow P X M₀ := by
  classical
  let T := (Finset.range n).filter (fun j => M₀ * (1 + τ)^j < X)
  let m (j : ℕ) := M₀ * (1 + τ)^j
  have hmono : StrictMono m := by
    intro i j hi
    exact mul_lt_mul_of_pos_left
      (pow_lt_pow_right₀ (show 1 < 1 + τ by linarith) hi) hM₀
  have hnot : X ∉ T.image m := by
    rintro h
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
    exact (not_lt_of_ge he.ge) (Finset.mem_filter.mp hj).2
  change (∑ u ∈ insert X (T.image m), dominantRow P X u) ≤ _
  rw [Finset.sum_insert hnot, Finset.sum_image hmono.injective.injOn, add_comm]
  exact geometricGrid_decreasing_sum P.hr hX hM₀ hMX hτ hτ' hT

private theorem grid_member_bounds {X M₀ τ : ℝ} {n : ℕ} (h₀ : 0 ≤ M₀)
    (hτ : 0 ≤ τ) (hX : M₀ ≤ X) {m : ℝ}
    (hm : m ∈ insert X (((Finset.range n).filter (fun j => M₀ * (1 + τ)^j < X)).image
      (fun j => M₀ * (1 + τ)^j))) :
    M₀ ≤ m ∧ m ≤ X := by
  classical
  rcases Finset.mem_insert.mp hm with he | hm
  · subst m
    exact ⟨hX, le_rfl⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    refine ⟨le_mul_of_one_le_right h₀ (one_le_pow₀ (by linarith)), ?_⟩
    exact (Finset.mem_filter.mp hj).2.le

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- For each fixed tolerance, the actual bracket expansions give a single
exception set for the entire interval once the first cutoff budget is small. -/
theorem tolerantCutoff_of_small_row {step : SmoothCutoffStep} {bump : SmoothInteriorBump}
    (inputs : Paper8ArcInputs step bump) (hGRH : DirichletGRH)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Xstar u : ℝ, 2 ≤ Xstar ∧ 0 < u ∧
      ∀ (P : ReducedPair) (X M₀ : ℝ), Xstar ≤ X → 1 ≤ M₀ → M₀ ≤ X →
        dominantRow P X M₀ ≤ u →
        ∃ E : Finset ℕ, E ⊆ targets P X ∧
          (E.card : ℝ) / (X / (P.r : ℝ)) ≤ ε ∧
          ∀ N ∈ targets P X, N ∉ E → ∀ M : ℝ, M₀ ≤ M → M ≤ X →
            |sharpCount P M N - expectedScale P M * series P.r N| ≤ ε * expectedScale P M := by
  classical
  obtain ⟨Ct, hCt, htail⟩ := absTail_sq_sum_le_targets
  obtain ⟨Cs, hCs, hseries⟩ := series_sq_sum_le_targets
  let η := min 1 (ε / 64)
  let H := 1 + 8 * Cs / ε
  let τ := η / (H + 1)
  let δ := τ / 2
  let Cc := Real.exp 2 * (48 * inputs.Ck * inputs.Ck)
  let c := min 1 (η / Cc)
  let Dt := budgetTotientConstant
  let D := 1 + Real.log (1 / δ)
  let W := Real.exp 4 * (3 * (inputs.C * inputs.C) *
    (Dt ^ 4 + D ^ 2 + 64 * Dt ^ 5 / c ^ 2))
  let T := Ct * (4 * Dt ^ 3 / c + 2 * Dt ^ 3)
  let J := 2 * W * (10 / τ) + T
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hH : 1 ≤ H := by dsimp [H]; linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hCs.le) hε.le]
  have hH' : 0 < H := by linarith
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ₁ : τ ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < H + 1)).2
    linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 / 4 := by dsimp [δ]; linarith
  have hCk : 0 ≤ inputs.Ck := by linarith [inputs.one_le_Ck]
  have hC : 0 ≤ inputs.C := by linarith [inputs.one_le_C]
  have hCc : 0 < Cc := by
    dsimp [Cc]
    have : 0 < inputs.Ck := by linarith [inputs.one_le_Ck]
    positivity
  have hc : 0 < c := lt_min one_pos (by positivity)
  have hc₁ : c ≤ 1 := min_le_left _ _
  have hCcBound : Cc * c ≤ η := by
    calc
      Cc * c ≤ Cc * (η / Cc) := mul_le_mul_of_nonneg_left (min_le_right _ _) hCc.le
      _ = η := by field_simp
  have hDt : 0 < Dt := by norm_num [Dt, budgetTotientConstant]
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hJ₀ : 0 ≤ J := by dsimp [J]; positivity
  let u := min (τ / 10) (min (1 / (2 * Dt ^ 3)) (ε * η ^ 2 / (2 * (J + 1))))
  have hu : 0 < u := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨Xg, hXg, hguard⟩ := dominantRowCore_small_guards c hc
  let Xstar := max Xg (Real.exp (1 + (2 : ℝ)^100 / δ))
  refine ⟨Xstar, u, hXg.trans (le_max_left _ _), hu, ?_⟩
  intro P X M₀ hXstar hM₀ hMX hF₀
  let F₀ := dominantRow P X M₀
  let Z := X / (P.r : ℝ)
  have hX₂ : 2 ≤ X := hXg.trans ((le_max_left _ _).trans hXstar)
  have hX₀ : 0 < X := by linarith
  have hr : (0 : ℝ) < P.r := by exact_mod_cast P.hr
  have hr₁ : (1 : ℝ) ≤ P.r := by exact_mod_cast P.hr
  have hZ : 0 < Z := div_pos hX₀ hr
  have hlog : 1 + (2 : ℝ)^100 / δ ≤ Real.log X :=
    (Real.le_log_iff_exp_le hX₀).2 ((le_max_right _ _).trans hXstar)
  have hlog₁ : 1 ≤ Real.log X := by linarith [div_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)^100) hδ.le]
  have hXexp : Real.exp 1 ≤ X := (Real.le_log_iff_exp_le hX₀).1 hlog₁
  have hFu₁ : F₀ ≤ τ / 10 := hF₀.trans (min_le_left _ _)
  have hFu₂ : F₀ ≤ 1 / (2 * Dt^3) := hF₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hFu₃ : F₀ ≤ ε * η^2 / (2 * (J + 1)) :=
    hF₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hFsmall : F₀ < 1 := by linarith
  have hFpos : 0 ≤ F₀ := by unfold F₀ dominantRow dominantRowCore totientRatio; positivity
  obtain ⟨hSmallM, hQ₀, hR, hT₀⟩ := hguard ((le_max_left _ _).trans hXstar)
    P.hr hM₀ hMX hFsmall
  have hR_X : (P.r : ℝ) ≤ X := by
    have he := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ X by linarith) (show (2 / 5 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at he
    exact hR.trans he
  have hlogS : (2 : ℝ)^100 / δ ≤ Real.log X ^ 2 := by nlinarith [sq_nonneg (Real.log X - 1)]
  have hmLarge : 1 / δ ≤ M₀ / (P.r : ℝ) := by
    have hD := div_le_div_of_nonneg_right hlogS (show (0 : ℝ) ≤ (2 : ℝ)^100 by positivity)
    have he : ((2 : ℝ)^100 / δ) / (2 : ℝ)^100 = 1 / δ := by field_simp
    calc
      1 / δ = ((2 : ℝ)^100 / δ) / (2 : ℝ)^100 := he.symm
      _ ≤ Real.log X^2 / (2 : ℝ)^100 := hD
      _ ≤ _ := hSmallM.le
  let K (m : ℝ) := ⌊Real.sqrt (m / (P.r : ℝ))⌋₊
  let Q (m : ℝ) := ⌊c * (K m : ℝ)⌋₊
  have hkm : Monotone K := fun x y h =>
    Nat.floor_mono (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h hr.le))
  have hqm : Monotone Q := fun x y h =>
    Nat.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast hkm h) hc.le)
  obtain ⟨n, hcover⟩ := geometricGrid_covers (show 0 < M₀ by linarith) hMX hτ
  let G := insert X (((Finset.range n).filter (fun j => M₀ * (1 + τ)^j < X)).image
    (fun j => M₀ * (1 + τ)^j))
  have hG (m : ℝ) (hm : m ∈ G) : M₀ ≤ m ∧ m ≤ X :=
    grid_member_bounds (by linarith) hτ.le hMX hm
  have hGridSum : (∑ m ∈ G, dominantRow P X m) ≤ (10 / τ) * F₀ :=
    capped_grid_budget P (by linarith) (by linarith) hMX hτ (by linarith) hT₀
  have hFnon (m : ℝ) : 0 ≤ dominantRow P X m := by
    unfold dominantRow dominantRowCore totientRatio
    positivity
  have hFm₁ (m : ℝ) (hm : m ∈ G) : dominantRow P X m ≤ 1 := by
    apply (Finset.single_le_sum (f := fun m => dominantRow P X m) (fun m _ => hFnon _) hm).trans
    refine hGridSum.trans ?_
    have h := mul_le_mul_of_nonneg_left hFu₁ (show 0 ≤ 10 / τ by positivity)
    refine h.trans_eq ?_
    field_simp
  have hrange (m : ℝ) (hm : m ∈ G) : ProductRange P.r (K m) (Q m) X m := by
    refine ⟨hX₂, P.hr, hR, hM₀.trans (hG m hm).1, (hG m hm).2, rfl,
      hQ₀.trans (hqm (hG m hm).1), ?_⟩
    have h : (Q m : ℝ) ≤ c * K m := Nat.floor_le (by positivity)
    exact_mod_cast h.trans (mul_le_of_le_one_left (by positivity) hc₁)
  have hδM (m : ℝ) (hm : m ∈ G) : 1 / m ≤ δ := by
    have hM := hmLarge.trans ((div_le_self (by linarith) hr₁).trans (hG m hm).1)
    apply (div_le_iff₀ (by linarith [(hG m hm).1])).2
    linarith [(div_le_iff₀ hδ).1 hM]
  have hmδ (m : ℝ) (hm : m ∈ G) : 1 ≤ δ * (m / (P.r : ℝ)) := by
    have hg := div_le_div_of_nonneg_right (hG m hm).1 hr.le
    have h := (div_le_iff₀ hδ).1 (hmLarge.trans hg)
    linarith
  have hKcomp (m : ℝ) (hm : m ∈ G) :
      Real.exp 2 * (48 * inputs.Ck * inputs.Ck * densitySquare P.r * K m * Q m) ≤
        η * expectedScale P m := by
    have hm_nonneg : 0 ≤ m := by linarith [(hG m hm).1]
    have hq : (Q m : ℝ) ≤ c * K m := Nat.floor_le (by positivity)
    have hk : (K m : ℝ) ≤ Real.sqrt (m / (P.r : ℝ)) := Nat.floor_le (by positivity)
    have hk₂ : (K m : ℝ)^2 ≤ m / (P.r : ℝ) :=
      (pow_le_pow_left₀ (by positivity) hk 2).trans_eq (Real.sq_sqrt (by positivity))
    have hv : (K m : ℝ) * Q m ≤ c * (m / (P.r : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hq (show 0 ≤ (K m : ℝ) by positivity)
      refine h.trans ((?_ : (K m : ℝ) * (c * ↑(K m)) ≤ c * (↑(K m) ^ 2)).trans
        (mul_le_mul_of_nonneg_left hk₂ hc.le))
      exact le_of_eq (by ring)
    rw [scale_eq_density_mul]
    calc
      _ = Cc * densitySquare P.r * ((K m : ℝ) * Q m) := by dsimp [Cc]; ring
      _ ≤ Cc * densitySquare P.r * (c * (m / (P.r : ℝ))) :=
        mul_le_mul_of_nonneg_left hv (by unfold densitySquare; positivity)
      _ = Cc * c * (densitySquare P.r * (m / (P.r : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCcBound (by unfold densitySquare; positivity)
  have hRows (m : ℝ) (hm : m ∈ G) :
      Real.exp 4 * (3 * (inputs.C * inputs.C * majorRow P.r (Q m) X m +
        inputs.C * inputs.C * (D ^ 2 * mixedRow P.r X m) +
        inputs.C * inputs.C * omittedRow P.r (Q m) X)) ≤ W * dominantRow P X m := by
    have hTm : 1 ≤ Real.log (2 * (P.r : ℝ) * m) := by
      have ht := Real.log_le_log (show 0 < 2 * (P.r : ℝ) * M₀ by positivity)
        (mul_le_mul_of_nonneg_left (hG m hm).1 (show 0 ≤ 2 * (P.r : ℝ) by positivity))
      linarith
    obtain ⟨h₁, h₂, _, _⟩ := budget_comparison_dominantRow P.hr
      (hM₀.trans (hG m hm).1) (hG m hm).2 hXexp hTm hc hc₁
      (show K m = _ from rfl) (show Q m = _ from rfl) (hrange m hm).Qpos
    rw [sameMixedRow P X m] at h₁ h₂ ⊢
    let f := dominantRow P X m
    have hfs : f^2 ≤ f := by
      have hprod := mul_nonneg (hFnon m) (sub_nonneg.mpr (hFm₁ m hm))
      nlinarith
    have hh₁ := h₁.trans (mul_le_mul_of_nonneg_left hfs (show 0 ≤ Dt^4 by positivity))
    have hh₂ := h₂.trans (mul_le_mul_of_nonneg_left hfs (show 0 ≤ 64 * Dt^5 / c^2 by positivity))
    have hx := add_le_add (add_le_add hh₁ (le_refl (D^2 * f))) hh₂
    calc
      _ = Real.exp 4 * (3 * (inputs.C * inputs.C)) *
        (majorRow P.r (Q m) X m + D^2 * f + omittedRow P.r (Q m) X) := by ring
      _ ≤ Real.exp 4 * (3 * (inputs.C * inputs.C)) *
        (Dt^4 * f + D^2 * f + (64 * Dt^5 / c^2) * f) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      _ = _ := by dsimp [W]; ring
  -- For both smooth brackets, assemble the literal weighted Fourier coefficients.
  have hData (m : ℝ) (hm : m ∈ G) (upper : Bool) :
      let w := if upper then upperBracket step δ else lowerBracket step δ
      ∃ e : ℕ → ℝ,
        (∀ N ∈ targets P X,
          0 ≤ densitySquare P.r * arithmeticKernel P m w N ∧
          |densitySquare P.r * arithmeticKernel P m w N - expectedScale P m| ≤
            τ * expectedScale P m ∧
          |weightedPrimeCount P m w N - densitySquare P.r * arithmeticKernel P m w N *
              (singularTrunc P.r N (Q m)).re - e N| ≤ η * expectedScale P m) ∧
        (∑ N ∈ targets P X, (e N / expectedScale P m)^2) ≤ W * dominantRow P X m * Z := by
    let w := if upper then upperBracket step δ else lowerBracket step δ
    have hw (t : ℝ) : 0 ≤ w t ∧ w t ≤ 1 := by
      cases upper
      · exact step.range _
      · exact step.range _
    have hmom : ProductMomentBounds (weightedArcData P X m (K m) (Q m) w)
        P.r (Q m) X m D inputs.C inputs.C inputs.C inputs.C inputs.C := by
      cases upper
      · exact inputs.lowerMoments hGRH P X m (K m) (Q m) (hrange m hm) δ (hδM m hm) hδ₁
      · exact inputs.upperMoments hGRH P X m (K m) (Q m) (hrange m hm) δ (hδM m hm) hδ₁
    have hdecay (β : ℝ) (hβ : β ≠ 0) (hβ' : |β| ≤ 1/2) :
        ‖shortPoleKernel P X m w β‖ ≤ inputs.Ck / |β| := by
      cases upper
      · exact inputs.lowerKernelDecay P X m (K m) (Q m) (hrange m hm) δ (hδM m hm) hδ₁ β hβ hβ'
      · exact inputs.upperKernelDecay P X m (K m) (Q m) (hrange m hm) δ (hδM m hm) hδ₁ β hβ hβ'
    obtain ⟨e, he, hes⟩ := weightedArcExpansion_of_moments (hrange m hm) hC hCk hCk
      hw hdecay (inputs.longKernelDecay P X hX₂) hmom
    have hmpos : 0 < m := by linarith [(hG m hm).1]
    have hnorm : 0 ≤ budgetNormalizer P.r X m := by unfold budgetNormalizer; positivity
    have hmWide := hmδ m hm
    refine ⟨e, ?_, errorSums_div_scale hmpos
      (hes.trans (mul_le_mul_of_nonneg_right (hRows m hm) hnorm))⟩
    intro N hN
    have hn := (mem_targets (by linarith : 0 ≤ X)).mp hN
    have hh := arithmeticKernel_brackets P N step hmpos ((hG m hm).2.trans hn.1) hδ
      (by linarith) hn.2.2.2
    have hclip : |arithmeticKernel P m w N - m / (P.r : ℝ)| ≤ δ * (m / (P.r : ℝ)) + 1 := by
      cases upper
      · exact hh.1
      · exact hh.2
    have hDens : 0 ≤ densitySquare P.r := sq_nonneg _
    refine ⟨densityShape_nonneg P m w N (fun t => (hw t).1), ?_, (he N hN).trans (hKcomp m hm)⟩
    rw [scale_eq_density_mul, ← mul_sub, abs_mul, abs_of_nonneg hDens]
    have hh' : δ * (m / (P.r : ℝ)) + 1 ≤ τ * (m / (P.r : ℝ)) := by
      dsimp [δ] at hmWide ⊢
      linarith
    exact (mul_le_mul_of_nonneg_left (hclip.trans hh') hDens).trans_eq (by ring)
  have hChoose (m : ℝ) (hm : m ∈ G) :
      ∃ e : ℕ → ℝ,
        (∀ N ∈ targets P X,
          0 ≤ densitySquare P.r * arithmeticKernel P m (lowerBracket step δ) N ∧
          |densitySquare P.r * arithmeticKernel P m (lowerBracket step δ) N - expectedScale P m| ≤
            τ * expectedScale P m ∧
          |weightedPrimeCount P m (lowerBracket step δ) N - densitySquare P.r *
            arithmeticKernel P m (lowerBracket step δ) N * (singularTrunc P.r N (Q m)).re -
              e N| ≤ η * expectedScale P m) ∧
        (∑ N ∈ targets P X, (e N / expectedScale P m)^2) ≤ W * dominantRow P X m * Z :=
    hData m hm false
  choose e₁ he₁ using hChoose
  choose e₂ he₂ using (fun m (hm : m ∈ G) => hData m hm true)
  let R₁ (m : ℝ) : ℕ → ℝ := if hm : m ∈ G then e₁ m hm else fun _ => 0
  let R₂ (m : ℝ) : ℕ → ℝ := if hm : m ∈ G then e₂ m hm else fun _ => 0
  have hSum (R : ℝ → ℕ → ℝ)
      (hB : ∀ m ∈ G, (∑ N ∈ targets P X, (R m N / expectedScale P m)^2) ≤
        W * dominantRow P X m * Z) :
      (∑ m ∈ G, ∑ N ∈ targets P X, (R m N / expectedScale P m)^2) ≤
        W * (10 / τ) * F₀ * Z := by
    refine (Finset.sum_le_sum hB).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hGridSum hW) hZ.le).trans_eq (by ring)
  obtain ⟨_, _, hiq, hEnd⟩ := budget_comparison_dominantRow P.hr hM₀ hMX hXexp
    (by linarith) hc hc₁ (show K M₀ = _ from rfl) (show Q M₀ = _ from rfl) hQ₀
  rw [sameMixedRow P X M₀] at hiq hEnd
  have hEnd' : (P.r : ℝ) * Real.log X^2 / X ≤ 2 * Dt^3 * F₀ := by
    calc
      _ ≤ Dt^3 * F₀ * (Real.log X / Real.sqrt X) := hEnd
      _ ≤ Dt^3 * F₀ * 2 :=
        mul_le_mul_of_nonneg_left (log_over_sqrt_le_two hX₀) (by positivity)
      _ = _ := by ring
  have hFloor : Real.log X ^ 2 = Z * ((P.r : ℝ) * Real.log X ^ 2 / X) := by
    dsimp [Z]
    field_simp
  have hTail : (∑ N ∈ targets P X, absTail P.r N (Q M₀)^2) ≤ T * F₀ * Z := by
    refine (htail P X (Q M₀) hX₂ ((by decide : 1 ≤ 2).trans hQ₀)).trans ?_
    have h := add_le_add hiq hEnd'
    change Ct * (Z / (Q M₀ : ℝ) + Real.log X ^ 2) ≤ _
    calc
      _ = Ct * (Z * (1 / (Q M₀ : ℝ) + (P.r : ℝ) * Real.log X ^ 2 / X)) := by
        nth_rw 1 [hFloor]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hZ.le) hCt.le).trans_eq
        (by dsimp [T]; ring)
  have hSeries : (∑ N ∈ targets P X, series P.r N ^ 2) ≤ 2 * Cs * Z := by
    refine (hseries P X hR_X hX₂).trans ?_
    have h₁ := (le_div_iff₀ (show 0 < 2 * Dt^3 by positivity)).1 hFu₂
    have h₂ : (P.r : ℝ) * Real.log X ^ 2 / X ≤ 1 := hEnd'.trans (by nlinarith)
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add_left h₂ 1) hZ.le) hCs.le
    change Cs * (Z + Real.log X ^ 2) ≤ _
    calc
      _ = Cs * (Z * ((P.r : ℝ) * Real.log X ^ 2 / X + 1)) := by
        nth_rw 1 [hFloor]
        ring
      _ ≤ Cs * (Z * (1 + 1)) := h
      _ = 2 * Cs * Z := by ring
  obtain ⟨E, hEs, hEc, hE⟩ := simultaneous_from_bracket_grid P
    hX₂ hM₀ hτ.le hη hH' hδ hτ.le hη.le step G Q (Q M₀)
      (fun m N => densitySquare P.r * arithmeticKernel P m (lowerBracket step δ) N)
      (fun m N => densitySquare P.r * arithmeticKernel P m (upperBracket step δ) N)
      R₁ R₂ (fun m hm => (hG m hm).1) (fun m hm => hqm (hG m hm).1)
      (by
        intro M hm hmx
        obtain ⟨a, b, hb, ha, ham, hmb, hab⟩ := hcover M hm hmx
        exact ⟨a, ha, b, hb, ham, hmb, hab⟩)
      (fun m hm N hN => by simpa [R₁, hm] using (he₁ m hm).1 N hN)
      (fun m hm N hN => by simpa [R₂, hm] using (he₂ m hm).1 N hN)
      (hSum R₁ (fun m hm => by simpa [R₁, hm] using (he₁ m hm).2))
      (hSum R₂ (fun m hm => by simpa [R₂, hm] using (he₂ m hm).2)) hTail hSeries
  refine ⟨E, hEs, ?_, ?_⟩
  · have hSmall : J * F₀ / η^2 ≤ ε / 2 := by
      have h₁ := (le_div_iff₀ (show 0 < 2 * (J + 1) by positivity)).1 hFu₃
      apply (div_le_iff₀ (sq_pos_of_pos hη)).2
      nlinarith [mul_nonneg hFpos (show 0 ≤ (1 : ℝ) by norm_num)]
    have hCap : 2 * Cs / H^2 ≤ ε / 2 := by
      have heq : ε * H = ε + 8 * Cs := by dsimp [H]; field_simp
      have hh := mul_nonneg (show 0 ≤ ε * H by positivity) (sub_nonneg.mpr hH)
      apply (div_le_iff₀ (sq_pos_of_pos hH')).2
      nlinarith
    apply (div_le_iff₀ hZ).2
    calc
      _ ≤ _ := hEc
      _ = Z * (J * F₀ / η^2 + 2 * Cs / H^2) := by dsimp [J]; ring
      _ ≤ Z * ε := mul_le_mul_of_nonneg_left (by linarith) hZ.le
      _ = _ := by ring
  · intro N hN hNE M hM hMX
    have hOuter : ((τ * H + (2 + τ) * η + η) * (1 + τ) + τ * H) ≤ ε := by
      have htH : τ * H ≤ η := by
        dsimp [τ]
        have he : η / (H + 1) * (H + 1) = η := div_mul_cancel₀ _ (by positivity)
        nlinarith
      have hk := mul_le_mul_of_nonneg_right (show 2 + τ ≤ 3 by linarith) hη.le
      have hpart : τ * H + (2 + τ) * η + η ≤ 5 * η := by linarith
      have ht₁ : 1 + τ ≤ 2 := by linarith
      have hx := mul_le_mul hpart ht₁ (by positivity : 0 ≤ 1 + τ)
        (show 0 ≤ 5 * η by positivity)
      have hηε : η ≤ ε / 64 := min_le_right _ _
      linarith
    exact (hE N hN hNE M hM hMX).trans
      (mul_le_mul_of_nonneg_right hOuter (positive_expected P (by linarith)).le)

end

end FareyGoldbach.APAsymmetricGoldbach

open Filter
open scoped Topology

namespace FareyGoldbach.APAsymmetricGoldbach

/-- The common-target assertion follows from the actual Fourier input for the
two bracketing weights. The choice of exceptional sets precedes all cutoffs. -/
theorem simultaneousSharp_of_arcInputs {step : SmoothCutoffStep} {bump : SmoothInteriorBump}
    (inputs : Paper8ArcInputs step bump) : SimultaneousSharpStatement := by
  intro hGRH X M₀ P hX hM hF
  apply simultaneousSharp_of_eventually_tolerant (hX.eventually_ge_atTop 0)
  intro ε hε
  obtain ⟨Xstar, u, _, hu, h⟩ := tolerantCutoff_of_small_row inputs hGRH ε hε
  have hsmall : ∀ᶠ j in atTop, dominantRow (P j) (X j) (M₀ j) ≤ u :=
    (hF.eventually_lt_const hu).mono fun _ hj => hj.le
  filter_upwards [hX.eventually_ge_atTop Xstar, hM, hsmall] with j hXj hMj hFj
  exact h (P j) (X j) (M₀ j) hXj hMj.1 hMj.2 hFj

/-- The three-row fixed-cutoff exception estimate, under the primitive
analytic inputs. -/
theorem existenceExceptions_three_rows_of_grh {step : SmoothCutoffStep} {bump : SmoothInteriorBump}
    (inputs : Paper8AnalyticInputs step bump) : FixedExistenceThreeRowsStatement :=
  existenceExceptions_three_rows_of_arcInputs inputs.toArcInputs

/-- The uniform fixed-cutoff estimate, including the small-cutoff branch. -/
theorem existenceExceptions_le_of_grh {step : SmoothCutoffStep} {bump : SmoothInteriorBump}
    (inputs : Paper8AnalyticInputs step bump) : FixedExistenceStatement :=
  existenceExceptions_le_of_arcInputs inputs.toArcInputs

/-- The shared density-one asymptotic follows from the primitive character
and long energy estimates. -/
theorem simultaneousSharp_of_grh {step : SmoothCutoffStep} {bump : SmoothInteriorBump}
    (inputs : Paper8AnalyticInputs step bump) : SimultaneousSharpStatement :=
  simultaneousSharp_of_arcInputs inputs.toArcInputs

/-- Corollary 2 for polylogarithmic moduli. -/
theorem simultaneousSharp_polylog_of_grh {step : SmoothCutoffStep} {bump : SmoothInteriorBump}
    (inputs : Paper8AnalyticInputs step bump)
    (hGRH : DirichletGRH) {X M₀ : ℕ → ℝ} {P : ℕ → ReducedPair} {B : ℝ}
    (hX : Tendsto X atTop atTop) (hB : 0 < B)
    (hrsize : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ᶠ j in atTop, a * (Real.log (X j)) ^ B ≤ ((P j).r : ℝ) ∧
        ((P j).r : ℝ) ≤ b * (Real.log (X j)) ^ B)
    (hM : ∀ᶠ j in atTop, 1 ≤ M₀ j ∧ M₀ j ≤ X j)
    (hMargin : Tendsto (fun j => ((P j).r : ℝ) ^ 3 * Real.log (X j) ^ 2 *
      Real.log (Real.log (X j)) ^ 4 / M₀ j) atTop (𝓝 0)) :
    SimultaneousSharpConclusion X M₀ P :=
  simultaneousSharp_of_polylog_margin (simultaneousSharp_of_grh inputs)
    hGRH hX hB hrsize hM hMargin

/-- Corollary 2 for power-sized moduli. -/
theorem simultaneousSharp_power_of_grh {step : SmoothCutoffStep} {bump : SmoothInteriorBump}
    (inputs : Paper8AnalyticInputs step bump)
    (hGRH : DirichletGRH) {X M₀ : ℕ → ℝ} {P : ℕ → ReducedPair} {θ : ℝ}
    (hX : Tendsto X atTop atTop) (hθ : 0 < θ ∧ θ < 1 / 3)
    (hrsize : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ᶠ j in atTop, a * X j ^ θ ≤ ((P j).r : ℝ) ∧ ((P j).r : ℝ) ≤ b * X j ^ θ)
    (hM : ∀ᶠ j in atTop, 1 ≤ M₀ j ∧ M₀ j ≤ X j)
    (hMargin : Tendsto (fun j => ((P j).r : ℝ) ^ 3 * Real.log (X j) ^ 6 / M₀ j)
      atTop (𝓝 0)) : SimultaneousSharpConclusion X M₀ P :=
  simultaneousSharp_of_power_margin (simultaneousSharp_of_grh inputs)
    hGRH hX hθ hrsize hM hMargin

/-- Corollary 2 for a cutoff comparable to the full scale. -/
theorem simultaneousSharp_full_of_grh {step : SmoothCutoffStep} {bump : SmoothInteriorBump}
    (inputs : Paper8AnalyticInputs step bump)
    (hGRH : DirichletGRH) {X M₀ : ℕ → ℝ} {P : ℕ → ReducedPair}
    (hX : Tendsto X atTop atTop)
    (hr : ∀ᶠ j in atTop, ((P j).r : ℝ) ≤ X j)
    (hM : ∃ a : ℝ, 0 < a ∧ ∀ᶠ j in atTop, a * X j ≤ M₀ j ∧ M₀ j ≤ X j)
    (hMargin : Tendsto (fun j => fullMargin (P j).r (X j)) atTop (𝓝 0)) :
    SimultaneousSharpConclusion X M₀ P :=
  simultaneousSharp_of_full_margin (simultaneousSharp_of_grh inputs)
    hGRH hX hr hM hMargin

end FareyGoldbach.APAsymmetricGoldbach
