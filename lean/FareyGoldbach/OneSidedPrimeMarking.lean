import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arithmetic certificate for one-sided prime marking

This module formalizes the finite variance expansion, unique marking and good-row
isolation, odd and two-adic local singular-series averages, Bettin--Chandee
exponent comparison, and cubic-root rough parity decomposition.
-/

set_option autoImplicit false

open scoped BigOperators
namespace FareyGoldbach.OneSidedPrimeMarking

variable {ι κ : Type*} [DecidableEq κ]

def rowTotal (P : Finset κ) (a : κ → ℝ) : ℝ := ∑ p ∈ P, a p

def rowDiagonal (P : Finset κ) (a : κ → ℝ) : ℝ := ∑ p ∈ P, a p ^ 2

def rowOffDiagonal (P : Finset κ) (a : κ → ℝ) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ P.erase p, a p * a q

theorem offDiagonal_add_diagonal (P : Finset κ) (a : κ → ℝ) :
    rowOffDiagonal P a + rowDiagonal P a = rowTotal P a ^ 2 := by
  unfold rowOffDiagonal rowDiagonal rowTotal
  rw [← Finset.sum_add_distrib, pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mul_sum, pow_two]
  exact Finset.sum_erase_add P (fun q => a p * a q) hp

theorem variance_expansion (I : Finset ι) (P : Finset κ)
    (r : ι → ℝ) (a : ι → κ → ℝ) (ν : ℝ) :
    (∑ m ∈ I, r m * rowOffDiagonal P (a m)) =
      (∑ m ∈ I, r m) * ν ^ 2
      + 2 * ν * ((∑ m ∈ I, r m * rowTotal P (a m)) - (∑ m ∈ I, r m) * ν)
      + (∑ m ∈ I, r m * (rowTotal P (a m) - ν) ^ 2)
      - (∑ m ∈ I, r m * rowDiagonal P (a m)) := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have h : rowOffDiagonal P (a m) =
      rowTotal P (a m) ^ 2 - rowDiagonal P (a m) := by
    linarith [offDiagonal_add_diagonal P (a m)]
  rw [h]
  ring

theorem unique_mark {N p q m n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hrough : ¬ p ∣ n) (hm : p * m ≤ N) (hn : q * n ≤ N)
    (h : N - p * m = N - q * n) : p = q ∧ m = n := by
  have heq : p * m = q * n := by omega
  have hd : p ∣ q * n := heq ▸ dvd_mul_right p m
  have hpq : p = q :=
    ((Nat.dvd_prime hq).mp ((hp.dvd_mul.mp hd).resolve_right hrough)).resolve_left hp.ne_one
  subst q
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos heq⟩

theorem good_row_isolation {N M m n q : ℕ} (hm : M < m) (hn : M < n)
    (_hm' : m ≤ 2 * M) (hn' : n ≤ 2 * M)
    (hc : m.Coprime q) (hb : q * n ≤ N)
    (h : N - q * n ≡ N [MOD m]) : n = m := by
  have hsum : (N - q * n) + q * n = N := Nat.sub_add_cancel hb
  have hmod : (N - q * n) + q * n ≡ N + 0 [MOD m] := by
    rw [hsum, Nat.add_zero]
  have hd : m ∣ q * n := Nat.modEq_zero_iff_dvd.mp (h.add_left_cancel hmod)
  obtain ⟨k, hk⟩ := hc.dvd_of_dvd_mul_left hd
  have hk0 : k ≠ 0 := by
    intro h0
    simp [h0] at hk
    omega
  have hk2 : ¬ 2 ≤ k := by
    intro h2
    have hh := Nat.mul_le_mul_left m h2
    omega
  have h1 : k = 1 := by omega
  simpa [h1] using hk

theorem odd_slope_average (s : ℚ) (hs : 0 < s) :
    (1 / s) * (1 + 1 / s) + (1 - 1 / s) * (1 - 1 / s ^ 2) =
      1 + 1 / s ^ 3 := by
  field_simp [ne_of_gt hs]
  ring

theorem even_target_average (s : ℚ) (hs : 0 < s) :
    (1 + 1 / s) ^ 2 / (s + 1) + s / (s + 1) * (1 - 1 / s ^ 2) ^ 2 =
      1 + 1 / s ^ 3 := by
  have h : s + 1 ≠ 0 := by linarith
  field_simp [ne_of_gt hs, h]
  ring

theorem local_rough_factor (ℓ : ℚ) (h : ℓ ≠ 1) :
    ℓ ^ 2 * (ℓ - 3 + 1 / (ℓ - 1)) / (ℓ - 1) ^ 3 =
      (ℓ * (ℓ - 2) / (ℓ - 1) ^ 2) ^ 2 := by
  have hn : ℓ - 1 ≠ 0 := sub_ne_zero.mpr h
  field_simp [hn]
  ring

theorem bettin_chandee_exponents (θ : ℚ) :
    (1 / 2 + (1 + 2 * θ) * (7 / 20) + (1 / 2 + θ) * (1 / 4)
      = 39 / 40 + (19 / 20) * θ) ∧
    (39 / 40 + (19 / 20) * θ < 1 - θ ↔ θ < 1 / 78) := by
  constructor
  · ring
  · constructor <;> intro h <;> linarith

theorem log_constant_bound {S U J T : ℝ}
    (hS : S = (U - J) / 2) (hU : U ≤ 2 * T)
    (hJ : -(1 - Real.log 2) * T ≤ J) :
    S ≤ ((3 - Real.log 2) / 2) * T := by
  linarith

theorem good_row_discrepancy (I : Finset ι) (m : ι)
    (A ε contribution : ι → ℝ) (hm : m ∈ I)
    (hdiag : contribution m = ε m * A m)
    (hzero : ∀ i ∈ I, i ≠ m → contribution i = 0) :
    (∑ i ∈ I, contribution i) = ε m * A m := by
  classical
  rw [Finset.sum_eq_single m hzero (fun h => (h hm).elim), hdiag]

theorem equal_odd_local_means (s : ℚ) (hs : 0 < s) :
    (1 / s) * (1 + 1 / s) + (1 - 1 / s) * (1 - 1 / s ^ 2) =
      (1 + 1 / s) ^ 2 / (s + 1) + s / (s + 1) * (1 - 1 / s ^ 2) ^ 2 :=
  (odd_slope_average s hs).trans (even_target_average s hs).symm

theorem two_adic_total (H C : ℚ) : (H / 2) * (4 * C) = H * (2 * C) := by
  ring

def omegaCount (n : ℕ) : ℕ := n.primeFactorsList.length

def roughAt (z n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → z < p

theorem omegaCount_eq_one_iff_prime {n : ℕ} (hn : 1 < n) :
    omegaCount n = 1 ↔ n.Prime := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp h
    have hp' : p.Prime :=
      Nat.prime_of_mem_primeFactorsList (by rw [hp]; simp)
    have heq : p = n := by
      have hprod := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
      simpa [hp] using hprod
    exact heq ▸ hp'
  · intro hp
    simp [omegaCount, Nat.primeFactorsList_prime hp]

theorem unique_rough_mark {N P y p q m n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpP : p ≤ 2 * P) (hy : 2 * P < y) (hr : roughAt y n)
    (hm : p * m ≤ N) (hn : q * n ≤ N)
    (h : N - p * m = N - q * n) : p = q ∧ m = n := by
  apply unique_mark hp hq _ hm hn h
  intro hd
  exact (not_lt_of_ge (hpP.trans hy.le)) (hr p hp hd)

theorem omegaCount_two_iff_semiprime {n : ℕ} :
    omegaCount n = 2 ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * q = n := by
  constructor
  · intro h
    have hn0 : n ≠ 0 := by
      intro hz
      simp [omegaCount, hz] at h
    cases hl : n.primeFactorsList with
    | nil => simp [omegaCount, hl] at h
    | cons p tail =>
      cases tail with
      | nil => simp [omegaCount, hl] at h
      | cons q tail =>
        have ht : tail = [] := by
          apply List.length_eq_zero_iff.mp
          simp only [omegaCount, hl, List.length_cons] at h
          omega
        subst tail
        refine ⟨p, q, ?_, ?_, ?_⟩
        · exact Nat.prime_of_mem_primeFactorsList (n := n) (by rw [hl]; simp)
        · exact Nat.prime_of_mem_primeFactorsList (n := n) (by rw [hl]; simp)
        · simpa [hl] using Nat.prod_primeFactorsList hn0
  · rintro ⟨p, q, hp, hq, rfl⟩
    have hperm := Nat.primeFactorsList_unique (l := [p, q]) (n := p * q)
      (by simp) (by simp [hp, hq])
    simpa [omegaCount] using hperm.length_eq.symm

private theorem pow_length_le_prod (z : ℕ) (xs : List ℕ)
    (h : ∀ a ∈ xs, z ≤ a) : z ^ xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

theorem rough_count_under_cube {z n : ℕ} (hn : 1 < n)
    (hc : n < (z + 1) ^ 3) (hr : roughAt z n) :
    omegaCount n = 1 ∨ omegaCount n = 2 := by
  have hn0 : n ≠ 0 := by omega
  have hfactor : (z + 1) ^ omegaCount n ≤ n := by
    calc
      (z + 1) ^ omegaCount n ≤ n.primeFactorsList.prod := by
        apply pow_length_le_prod
        intro a ha
        exact Nat.succ_le_of_lt
          (hr a (Nat.prime_of_mem_primeFactorsList ha)
            (Nat.dvd_of_mem_primeFactorsList ha))
      _ = n := Nat.prod_primeFactorsList hn0
  have hpos : 0 < omegaCount n := by
    have hl := (Nat.primeFactorsList_ne_nil n).2 hn
    simpa [omegaCount] using List.length_pos_iff.mpr hl
  by_contra! hab
  have hthree : 3 ≤ omegaCount n := by omega
  have hin : (z + 1) ^ 3 ≤ (z + 1) ^ omegaCount n :=
    Nat.pow_le_pow_right (by omega) hthree
  exact (not_le_of_gt hc) (hin.trans hfactor)

def liouvilleWeight (n : ℕ) : ℝ := (-1 : ℝ) ^ omegaCount n

theorem rough_weighted_parity_split (I : Finset ι) (n : ι → ℕ)
    (w : ι → ℝ) {z : ℕ}
    (h : ∀ i ∈ I, 1 < n i ∧ n i < (z + 1) ^ 3 ∧ roughAt z (n i)) :
    let U := ∑ i ∈ I, w i
    let K := ∑ i ∈ I, if omegaCount (n i) = 2 then w i else 0
    let J := ∑ i ∈ I, w i * liouvilleWeight (n i)
    (∑ i ∈ I, if (n i).Prime then w i else 0) = U - K ∧
      U - K = (U - J) / 2 := by
  classical
  dsimp
  constructor
  · rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rcases h i hi with ⟨h1, h3, hr⟩
    rcases rough_count_under_cube h1 h3 hr with hcnt | hcnt <;> simp [← omegaCount_eq_one_iff_prime h1, hcnt]
  · rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rcases h i hi with ⟨h1, h3, hr⟩
    rcases rough_count_under_cube h1 h3 hr with hcnt | hcnt
    · simp [liouvilleWeight, hcnt]
      ring
    · simp [liouvilleWeight, hcnt]

end FareyGoldbach.OneSidedPrimeMarking
