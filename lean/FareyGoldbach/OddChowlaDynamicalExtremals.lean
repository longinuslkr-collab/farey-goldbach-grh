import Mathlib

/-!
# Non-Stationary Odd-Order Chowla Dynamical Extremals (Paper 30)

This module provides a `--trust=0`, `-DwarningAsError=true` Lean 4.36.0 formalization of
the core algebraic, combinatorial, inductive, and rational-ledger theorems for odd-order
Chowla dynamical extremals `α_m(S)` (with transitive axioms contained in
`{propext, Classical.choice, Quot.sound}`, zero `sorry`, zero `axiom`, zero `native_decide`):

1. **Odd-order polynomial divisibility over `𝔽₂[X]`** (8 theorems): for every odd `m` and
   `p : ℕ`, `P_m(X) ∣ P_m(X^p) ↔ Nat.Coprime p m`, where `P_m(X) = ∑_{j < m} X^j`.
2. **Arithmetic sporadic prime classification** (3 theorems): defines `colWeight` and
   `maxColCount` arithmetically (their identification with `supp(Q_{m,p})` is proved in
   Section 3 of the manuscript), proves `sporadic_odd_prime_bound` (`p ≤ m(m - 3) + 1`,
   assuming `Odd m`, `5 ≤ m`, `Odd p`, `1 ≤ a < m`, `N < m - a`, `p * a = m * N ± 1`),
   `isPrimeBool_eq_true_iff`, and kernel-verified sporadic lists for `m ∈ {3, 5, 7, 9, 11}`.
3. **Single-prime dual weights and short-brick deficit** (8 theorems): given `2 ≤ p`, `1 ≤ h`,
   `0 ≤ q n ≤ 1`, and `h * p * q n + q (n + 1) ≥ 1`, proves the dual-weight identities and
   amplitude ceiling `(p h - 1)/(p h + 1)`; assuming additionally `2 ≤ h`, `0 ≤ W ≤ p h`,
   `1 ≤ B`, `W ≤ B`, and the 3-layer window inequality `hwin`, proves the short-brick deficit.
4. **Exact all-depth dyadic 3-point recursion (`dyadicMinCost`)** (8 theorems): proves for
   *every* `k ≥ 1` that `d_k = ⌊(3 * 2^k - 3) / 7⌋` (natural-number division `(3 * 2^k - 3) / 7`),
   `m_k = d_k - ⌊k / 3⌋` (natural-number division `k / 3`),
   `m_{k+3} = m_k + 3 * 2^k - 1`, `m_k / 2^k → 3 / 7`, that all 128 base and `3 × 4096` local
   `U₂₁` transition slacks are nonnegative multiples of `7`, and the 128-state inequality
   `3 C₃(t, l, h) + v(l) - v(h) ≥ 8` (`4/3` constant).
5. **Divisible primes `p = 3` (`5/6`) and `p = 5` (`1847/1950`)** (4 theorems): `delete32`
   verifies that all 32 5-bit deletions do not increase `G` or `D₃ + G`;
   `alpha3_three_telescoping_bound` (assuming `0 ≤ p n ≤ 1`, `V₁ ≤ 3 p₀`, and for every
   `M : ℕ` the finite paired-layer prefix bound
   `∑_{j < M} (3^{-(2j)} p_{2j+1} + 3^{-(2j+1)} p_{2j+2}) ≥ ∑_{j < M} 3^{-(2j+1)} - V₁`); `alpha5_five_recurrence_bound` (assuming `0 ≤ F n`,
   `F n ≥ 103/625 + (1/625) F (n+1)`, and `S ≥ F 0 / 5`); and kernel simulation of all 8 anchor
   transitions of the 4 explicit 625-bit equality tiles achieving `[103, 98, 105, 102, 106, 101, 106, 103]`.
6. **Multi-prime dual ledgers, `{7, 11}` DFS, and algebraic obstructions** (6 theorems): exact
   natural-number and real ledger arithmetic (assuming `R23 ≥ 1/54`, `R235 ≥ 113/4860`,
   `R2357 ≥ 113/4860 + 1/6480`); kernel-verified `{7, 11}` DFS counts `(7,2,2,1,2,0)` at
   lengths `(20,24,25,26,27,28)`, `dualWeight 7 3 n ≥ (2/63) * 7^{-n}`, and gap `2/8397081`
   (the 4-window measure bridge is proved in Section 5.3); rational bracket ordering checks;
   and `2^a ≠ 3^b` for `1 ≤ a + b`.
-/

namespace FareyGoldbach.OddChowlaDynamicalExtremals

open scoped BigOperators
open Polynomial Finset Filter Topology

/-! ## Section 1: Odd-Order Polynomial Divisibility Over `𝔽₂[X]` -/

section OddOrderPolynomials

/-- The odd-order parity-check polynomial `P_m(X) = ∑_{j=0}^{m-1} X^j` in `𝔽₂[X]`. -/
noncomputable def oddSumPoly (m : ℕ) : Polynomial (ZMod 2) :=
  ∑ j ∈ Finset.range m, (Polynomial.X : Polynomial (ZMod 2)) ^ j

/-- Fundamental geometric-sum identity `(X + 1) * P_m(X) = X^m + 1` in `𝔽₂[X]`. -/
theorem oddSumPoly_mul_X_add_one (m : ℕ) :
    (Polynomial.X + 1 : Polynomial (ZMod 2)) * oddSumPoly m = Polynomial.X ^ m + 1 := by
  induction m with
  | zero =>
    simp only [oddSumPoly, Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero]
    have h2 : (1 : Polynomial (ZMod 2)) + 1 = (2 : Polynomial (ZMod 2)) := one_add_one_eq_two
    rw [h2]
    exact (CharP.cast_eq_zero (Polynomial (ZMod 2)) 2).symm
  | succ n ih =>
    have hsub : oddSumPoly (n + 1) = oddSumPoly n + Polynomial.X ^ n := by
      simp [oddSumPoly, Finset.sum_range_succ]
    rw [hsub, mul_add, ih]
    have htwo : (2 : Polynomial (ZMod 2)) = 0 := by
      simpa using (CharP.cast_eq_zero (Polynomial (ZMod 2)) 2)
    have hadd_self : ∀ f : Polynomial (ZMod 2), f + f = 0 := fun f => by
      have : f + f = (2 : Polynomial (ZMod 2)) * f := by ring
      rw [this, htwo, zero_mul]
    calc
      (Polynomial.X ^ n + 1) + (Polynomial.X + 1) * Polynomial.X ^ n
          = Polynomial.X ^ (n + 1) + 1 + (Polynomial.X ^ n + Polynomial.X ^ n) := by ring
      _ = Polynomial.X ^ (n + 1) + 1 := by rw [hadd_self, add_zero]

/-- Evaluation at `1`: for odd `m`, `P_m(1) = 1` in `𝔽₂`. -/
theorem oddSumPoly_eval_one_of_odd {m : ℕ} (hm : Odd m) :
    (oddSumPoly m).eval 1 = (1 : ZMod 2) := by
  have hev : (oddSumPoly m).eval 1 = ∑ j ∈ Finset.range m, ((1 : ZMod 2) ^ j) := by
    change Polynomial.evalRingHom (1 : ZMod 2) (oddSumPoly m) = _
    simp [oddSumPoly, map_sum]
  rw [hev]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rcases hm with ⟨k, rfl⟩
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add, Nat.cast_one]

/-- Composition identity `(X^p + 1) * P_m(X^p) = X^(m*p) + 1` in `𝔽₂[X]`. -/
theorem oddSumPoly_comp_pow_mul (m p : ℕ) :
    (Polynomial.X ^ p + 1 : Polynomial (ZMod 2)) * (oddSumPoly m).comp (Polynomial.X ^ p) =
      Polynomial.X ^ (m * p) + 1 := by
  have h := congrArg (fun f => f.comp (Polynomial.X ^ p)) (oddSumPoly_mul_X_add_one m)
  simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
    Polynomial.pow_comp] at h
  rw [← pow_mul, mul_comm p m] at h
  exact h

/-- `X^d + 1` divides `X^(k*d) + 1` in `𝔽₂[X]`. -/
theorem X_pow_add_one_dvd_mul (d k : ℕ) :
    (Polynomial.X ^ d + 1 : Polynomial (ZMod 2)) ∣ Polynomial.X ^ (k * d) + 1 := by
  refine ⟨(oddSumPoly k).comp (Polynomial.X ^ d), ?_⟩
  exact (oddSumPoly_comp_pow_mul k d).symm

/-- Euclidean reduction step in `𝔽₂[X]`: `gcd(X^a + 1, X^b + 1)` divides `X^(a % b) + 1`. -/
private theorem dvd_X_pow_add_one_mod {f : Polynomial (ZMod 2)} {a b : ℕ}
    (ha : f ∣ Polynomial.X ^ a + 1) (hb : f ∣ Polynomial.X ^ b + 1) :
    f ∣ Polynomial.X ^ (a % b) + 1 := by
  have hdiv : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
  have hq : f ∣ Polynomial.X ^ ((a / b) * b) + 1 :=
    dvd_trans hb (X_pow_add_one_dvd_mul b (a / b))
  have hmul : f ∣ Polynomial.X ^ (a % b) * (Polynomial.X ^ ((a / b) * b) + 1) :=
    dvd_mul_of_dvd_right hq _
  have hdiff :
      (Polynomial.X ^ (a % b) + 1 : Polynomial (ZMod 2)) =
        (Polynomial.X ^ a + 1) + Polynomial.X ^ (a % b) * (Polynomial.X ^ ((a / b) * b) + 1) := by
    have hpow : Polynomial.X ^ (a % b) * Polynomial.X ^ ((a / b) * b) =
        (Polynomial.X : Polynomial (ZMod 2)) ^ a := by
      rw [← pow_add, mul_comm (a / b) b, add_comm (a % b), ← hdiv]
    have htwo : (2 : Polynomial (ZMod 2)) = 0 := by
      simpa using (CharP.cast_eq_zero (Polynomial (ZMod 2)) 2)
    have hself : ∀ g : Polynomial (ZMod 2), g + g = 0 := fun g => by
      have : g + g = (2 : Polynomial (ZMod 2)) * g := by ring
      rw [this, htwo, zero_mul]
    calc
      (Polynomial.X ^ (a % b) + 1 : Polynomial (ZMod 2))
          = Polynomial.X ^ (a % b) + 1 + (Polynomial.X ^ a + Polynomial.X ^ a) := by
              rw [hself, add_zero]
      _ = (Polynomial.X ^ a + 1) + (Polynomial.X ^ (a % b) * Polynomial.X ^ ((a / b) * b) +
            Polynomial.X ^ (a % b)) := by rw [hpow]; ring
      _ = (Polynomial.X ^ a + 1) + Polynomial.X ^ (a % b) * (Polynomial.X ^ ((a / b) * b) + 1) := by
            ring
  rw [hdiff]
  exact dvd_add ha hmul

/-- Any common divisor of `X^a + 1` and `X^b + 1` in `𝔽₂[X]` divides `X^(Nat.gcd a b) + 1`. -/
theorem dvd_X_pow_add_one_gcd {f : Polynomial (ZMod 2)} :
    ∀ a b : ℕ, f ∣ Polynomial.X ^ a + 1 → f ∣ Polynomial.X ^ b + 1 →
      f ∣ Polynomial.X ^ (Nat.gcd a b) + 1 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b ha hb
    by_cases ha0 : a = 0
    · subst ha0
      simpa using hb
    · have hlt : b % a < a := Nat.mod_lt b (Nat.pos_of_ne_zero ha0)
      have hmod : f ∣ Polynomial.X ^ (b % a) + 1 := dvd_X_pow_add_one_mod hb ha
      have hgcd : Nat.gcd a b = Nat.gcd (b % a) a := Nat.gcd_rec a b
      rw [hgcd]
      exact ih (b % a) hlt a hmod ha

/-- Forward direction: for odd `m` and coprime `p`, `P_m(X) ∣ P_m(X^p)` in `𝔽₂[X]`. -/
theorem dvd_oddSumPoly_comp_pow_of_coprime {m p : ℕ} (hm : Odd m) (hcop : Nat.Coprime p m) :
    oddSumPoly m ∣ (oddSumPoly m).comp (Polynomial.X ^ p) := by
  have hprod : oddSumPoly m ∣ (Polynomial.X ^ p + 1) * (oddSumPoly m).comp (Polynomial.X ^ p) := by
    rw [oddSumPoly_comp_pow_mul m p, mul_comm m p]
    refine dvd_trans ⟨Polynomial.X + 1, by rw [mul_comm, oddSumPoly_mul_X_add_one]⟩ ?_
    exact X_pow_add_one_dvd_mul m p
  have hisCop : IsCoprime (oddSumPoly m) (Polynomial.X ^ p + 1) := by
    let g := EuclideanDomain.gcd (oddSumPoly m) (Polynomial.X ^ p + 1)
    have hg1 : g ∣ oddSumPoly m := EuclideanDomain.gcd_dvd_left _ _
    have hg2 : g ∣ Polynomial.X ^ p + 1 := EuclideanDomain.gcd_dvd_right _ _
    have hgm : g ∣ Polynomial.X ^ m + 1 :=
      dvd_trans hg1 ⟨Polynomial.X + 1, by rw [mul_comm, oddSumPoly_mul_X_add_one]⟩
    have hgx : g ∣ Polynomial.X + 1 := by
      have := dvd_X_pow_add_one_gcd p m hg2 hgm
      simpa [hcop.gcd_eq_one] using this
    have hg_ne0 : g.eval (1 : ZMod 2) ≠ 0 := by
      intro h0
      rcases hg1 with ⟨q, hq⟩
      have hev := congrArg (Polynomial.eval (1 : ZMod 2)) hq
      rw [oddSumPoly_eval_one_of_odd hm, Polynomial.eval_mul, h0, zero_mul] at hev
      exact one_ne_zero hev
    rcases hgx with ⟨r, hr⟩
    have hr1 : r.eval (1 : ZMod 2) = 0 := by
      have h1 : (Polynomial.X + 1 : Polynomial (ZMod 2)).eval 1 = 0 := by
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        decide
      have hev := congrArg (Polynomial.eval (1 : ZMod 2)) hr
      rw [Polynomial.eval_mul, h1] at hev
      rcases mul_eq_zero.mp hev.symm with h | h
      · exact absurd h hg_ne0
      · exact h
    have hXr : (Polynomial.X + 1 : Polynomial (ZMod 2)) ∣ r := by
      have hneg1 : (-1 : Polynomial (ZMod 2)) = 1 := by
        have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
          simpa using (CharP.cast_eq_zero (Polynomial (ZMod 2)) 2)
        linear_combination -h2
      have hsub : (Polynomial.X - Polynomial.C (1 : ZMod 2)) = Polynomial.X + 1 := by
        rw [sub_eq_add_neg, Polynomial.C_1, hneg1]
      rw [← hsub]
      exact Polynomial.dvd_iff_isRoot.mpr hr1
    rcases hXr with ⟨s, hs⟩
    have hX1ne : (Polynomial.X + 1 : Polynomial (ZMod 2)) ≠ 0 := by
      intro h0; have := congrArg (Polynomial.eval (0 : ZMod 2)) h0; simp at this
    have hgs : g * s = 1 := by
      apply mul_left_cancel₀ hX1ne
      calc
        (Polynomial.X + 1) * (g * s) = g * ((Polynomial.X + 1) * s) := by ring
        _ = g * r := by rw [← hs]
        _ = Polynomial.X + 1 := hr.symm
        _ = (Polynomial.X + 1) * 1 := by ring
    refine ⟨s * EuclideanDomain.gcdA (oddSumPoly m) (Polynomial.X ^ p + 1),
      s * EuclideanDomain.gcdB (oddSumPoly m) (Polynomial.X ^ p + 1), ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab (oddSumPoly m) (Polynomial.X ^ p + 1)
    calc
      s * EuclideanDomain.gcdA (oddSumPoly m) (Polynomial.X ^ p + 1) * oddSumPoly m +
          s * EuclideanDomain.gcdB (oddSumPoly m) (Polynomial.X ^ p + 1) * (Polynomial.X ^ p + 1)
        = s * (oddSumPoly m * EuclideanDomain.gcdA (oddSumPoly m) (Polynomial.X ^ p + 1) +
            (Polynomial.X ^ p + 1) * EuclideanDomain.gcdB (oddSumPoly m) (Polynomial.X ^ p + 1)) := by ring
      _ = s * g := by rw [← hbez]
      _ = 1 := by rw [mul_comm, hgs]
  exact hisCop.dvd_of_dvd_mul_left hprod

/-- Converse direction: if `d ≥ 2` divides both `p` and odd `m`, then `P_m(X) ∤ P_m(X^p)`. -/
theorem not_dvd_oddSumPoly_comp_pow_of_not_coprime {m p : ℕ} (hm : Odd m)
    (hnc : ¬ Nat.Coprime p m) :
    ¬ (oddSumPoly m ∣ (oddSumPoly m).comp (Polynomial.X ^ p)) := by
  intro hdvd
  set d := Nat.gcd p m
  have hd_gt1 : 1 < d := by
    have hd_ne0 : d ≠ 0 := by
      intro h0
      have hm0 : m = 0 := (Nat.gcd_eq_zero_iff.mp h0).2
      rw [hm0] at hm
      exact Nat.not_odd_zero hm
    have hd_ne1 : d ≠ 1 := hnc
    omega
  have hdp : d ∣ p := Nat.gcd_dvd_left p m
  have hdm : d ∣ m := Nat.gcd_dvd_right p m
  have hd_odd : Odd d := hm.of_dvd_nat hdm
  -- `P_d(X)` divides `P_m(X)` and also divides `X^p + 1`, hence divides `(X^p + 1) * P_m(X^p)` and `P_m(X^p)`.
  -- More directly, `P_d(X) ∣ X^d + 1 ∣ X^p + 1`, so `X^p ≡ 1 (mod P_d)`, giving `P_m(X^p) ≡ P_m(1) = 1 (mod P_d)`.
  have hPd_dvd_Xd : oddSumPoly d ∣ Polynomial.X ^ d + 1 :=
    ⟨Polynomial.X + 1, by rw [mul_comm, oddSumPoly_mul_X_add_one]⟩
  have hPd_dvd_Xp : oddSumPoly d ∣ Polynomial.X ^ p + 1 := by
    rcases hdp with ⟨k, hk⟩
    rw [hk, mul_comm]
    exact dvd_trans hPd_dvd_Xd (X_pow_add_one_dvd_mul d k)
  have hPd_dvd_Pm : oddSumPoly d ∣ oddSumPoly m := by
    rcases hdm with ⟨k, hk⟩
    rw [hk]
    have hmul : (Polynomial.X + 1) * oddSumPoly (d * k) =
        (Polynomial.X + 1) * (oddSumPoly d * (oddSumPoly k).comp (Polynomial.X ^ d)) := by
      rw [oddSumPoly_mul_X_add_one, ← mul_assoc, oddSumPoly_mul_X_add_one,
        oddSumPoly_comp_pow_mul k d, mul_comm d k]
    have hX1ne : (Polynomial.X + 1 : Polynomial (ZMod 2)) ≠ 0 := by
      intro h0; have := congrArg (Polynomial.eval (0 : ZMod 2)) h0; simp at this
    exact ⟨(oddSumPoly k).comp (Polynomial.X ^ d), mul_left_cancel₀ hX1ne hmul⟩
  have hPd_dvd_comp : oddSumPoly d ∣ (oddSumPoly m).comp (Polynomial.X ^ p) :=
    dvd_trans hPd_dvd_Pm hdvd
  -- Show `P_d ∣ P_m(X^p) + 1`, because `X^(j*p) + 1` is divisible by `X^p + 1` for every `j`.
  have hPd_dvd_comp_add_one : oddSumPoly d ∣ (oddSumPoly m).comp (Polynomial.X ^ p) + 1 := by
    have hcomp_eq : (oddSumPoly m).comp (Polynomial.X ^ p) =
        ∑ j ∈ Finset.range m, (Polynomial.X : Polynomial (ZMod 2)) ^ (j * p) := by
      simp [oddSumPoly, Polynomial.sum_comp, Polynomial.pow_comp, ← pow_mul, mul_comm p]
    rw [hcomp_eq]
    have hsum_ones : (∑ _j ∈ Finset.range m, (1 : Polynomial (ZMod 2))) = 1 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rcases hm with ⟨k, rfl⟩
      have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
        simpa using (CharP.cast_eq_zero (Polynomial (ZMod 2)) 2)
      simp [Nat.cast_add, Nat.cast_mul, h2]
    rw [← hsum_ones, ← Finset.sum_add_distrib]
    refine Finset.dvd_sum fun j _ => ?_
    exact dvd_trans hPd_dvd_Xp (X_pow_add_one_dvd_mul p j)
  have hPd_dvd_one : oddSumPoly d ∣ (1 : Polynomial (ZMod 2)) := by
    have htwo : (2 : Polynomial (ZMod 2)) = 0 := by
      simpa using (CharP.cast_eq_zero (Polynomial (ZMod 2)) 2)
    have hself : ∀ g : Polynomial (ZMod 2), g + g = 0 := fun g => by
      have : g + g = (2 : Polynomial (ZMod 2)) * g := by ring
      rw [this, htwo, zero_mul]
    have h1 : (1 : Polynomial (ZMod 2)) =
        (oddSumPoly m).comp (Polynomial.X ^ p) + ((oddSumPoly m).comp (Polynomial.X ^ p) + 1) := by
      rw [← add_assoc, hself, zero_add]
    rw [h1]
    exact dvd_add hPd_dvd_comp hPd_dvd_comp_add_one
  -- Compute `deg(P_d) = d - 1 ≥ 1`, contradicting `P_d ∣ 1`.
  have hdeg : (oddSumPoly d).natDegree = d - 1 := by
    have hne : oddSumPoly d ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval (1 : ZMod 2)) h0
      rw [oddSumPoly_eval_one_of_odd hd_odd, Polynomial.eval_zero] at this
      exact one_ne_zero this
    have hX1 : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 1 := by
      rw [← Polynomial.C_1, Polynomial.natDegree_X_add_C]
    have hXd : (Polynomial.X ^ d + 1 : Polynomial (ZMod 2)).natDegree = d := by
      rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_add_C]
    have hmuldeg := congrArg Polynomial.natDegree (oddSumPoly_mul_X_add_one d)
    have hX1ne : (Polynomial.X + 1 : Polynomial (ZMod 2)) ≠ 0 := by
      intro h0; have := congrArg (Polynomial.eval (0 : ZMod 2)) h0; simp at this
    rw [Polynomial.natDegree_mul hX1ne hne, hX1, hXd] at hmuldeg
    omega
  have hdeg0 : (oddSumPoly d).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hPd_dvd_one)
  omega

/-- Complete divisibility characterization: for odd `m`, `P_m(X) ∣ P_m(X^p) ↔ Nat.Coprime p m`. -/
theorem dvd_oddSumPoly_comp_pow_iff {m p : ℕ} (hm : Odd m) :
    oddSumPoly m ∣ (oddSumPoly m).comp (Polynomial.X ^ p) ↔ Nat.Coprime p m :=
  ⟨fun h => by_contra fun hnc => not_dvd_oddSumPoly_comp_pow_of_not_coprime hm hnc h,
   dvd_oddSumPoly_comp_pow_of_coprime hm⟩

end OddOrderPolynomials

/-! ## Section 2: Column Weights, Maximum-Column Count, and Sporadic Prime Bound -/

section SporadicClassification

/-- Smallest positive residue `u = p⁻¹ mod m ∈ {1, ..., m - 1}` when `gcd(p, m) = 1`. -/
def invMod (m p : ℕ) : ℕ :=
  (List.range m).find? (fun u => decide (u > 0) && (p * u) % m == 1) |>.getD 0

/-- Exact column weight `h(m, p) = max(u, m - u)` for `u = p⁻¹ mod m`. -/
def colWeight (m p : ℕ) : ℕ :=
  let u := invMod m p
  max u (m - u)

/-- Exact complement parameter `a(m, p) = min(u, m - u)`. -/
def colMinParam (m p : ℕ) : ℕ :=
  let u := invMod m p
  min u (m - u)

/-- Exact maximum-column count `N(m, p) = (p * a - ε) / m` where `p * a ≡ ε (mod m)`, `ε = ±1`. -/
def maxColCount (m p : ℕ) : ℕ :=
  let u := invMod m p
  let a := min u (m - u)
  if u ≤ m - u then (p * a - 1) / m else (p * a + 1) / m

/-- Parity-sharp sporadic upper bound: for odd `m ≥ 5`, odd `p`, and `a ∈ {1, ..., (m-1)/2}` with
`p * a = m * N + ε` (`ε ∈ {-1, 1}`), if `N < m - a`, then `p ≤ m * (m - 3) + 1`. -/
theorem sporadic_odd_prime_bound {m p a N : ℕ} (hm : Odd m) (hm5 : 5 ≤ m) (hp : Odd p)
    (ha1 : 1 ≤ a) (ha2 : a < m) (hN_lt : N < m - a)
    (heq : p * a = m * N + 1 ∨ p * a + 1 = m * N) :
    p ≤ m * (m - 3) + 1 := by
  -- First show `N` and `m - a` have the same parity, so `N < m - a` forces `N ≤ m - a - 2`.
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hp
  have hparity : N % 2 = (m - a) % 2 := by
    have hpa : (p * a) % 2 = a % 2 := by rw [Nat.mul_mod, hp2]; omega
    have hmN : (m * N) % 2 = N % 2 := by rw [Nat.mul_mod, hm2]; omega
    rcases heq with h | h
    · have hmod := congrArg (· % 2) h
      rw [hpa, Nat.add_mod, hmN] at hmod
      omega
    · have hmod := congrArg (· % 2) h
      rw [Nat.add_mod, hpa, hmN] at hmod
      omega
  have hN_le : N ≤ m - a - 2 := by omega
  -- Case split on `a = 1` vs `a ≥ 2`.
  have hpa_le : p * a ≤ m * (m - a - 2) + 1 := by
    rcases heq with h | h
    · have : m * N ≤ m * (m - a - 2) := Nat.mul_le_mul_left m hN_le
      omega
    · have : m * N ≤ m * (m - a - 2) := Nat.mul_le_mul_left m hN_le
      omega
  by_cases ha_eq1 : a = 1
  · subst ha_eq1
    simpa [Nat.sub_sub] using hpa_le
  · have ha_ge2 : 2 ≤ a := by omega
    -- Show `p * a ≤ a * (m * (m - 3) + 1)` by comparing `m * (m - a - 2) + 1` to `a * (m * (m - 3) + 1)`.
    have hcmp : m * (m - a - 2) + 1 ≤ a * (m * (m - 3) + 1) := by
      have h1 : m - a - 2 ≤ m - 3 := by omega
      have h2 : m * (m - a - 2) ≤ m * (m - 3) := Nat.mul_le_mul_left m h1
      have h3 : m * (m - 3) + 1 ≤ a * (m * (m - 3) + 1) := by
        simpa [one_mul] using Nat.mul_le_mul_right (m * (m - 3) + 1) (by omega : 1 ≤ a)
      omega
    have hmul_le : p * a ≤ (m * (m - 3) + 1) * a := by
      simpa [mul_comm] using le_trans hpa_le hcmp
    exact Nat.le_of_mul_le_mul_right hmul_le (by omega)

/-- Structurally recursive primality check for fast kernel evaluation. -/
def isPrimeBool (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range n).all fun d => decide (d < 2) || n % d != 0

theorem isPrimeBool_eq_true_iff {n : ℕ} : isPrimeBool n = true ↔ Nat.Prime n := by
  rw [Nat.prime_def_lt']
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨hn, hall⟩
    refine ⟨hn, fun d hd2 hdlt hdiv => ?_⟩
    have hcase := hall d hdlt
    rcases hcase with h | h
    · omega
    · exact h (Nat.dvd_iff_mod_eq_zero.mp hdiv)
  · rintro ⟨hn, hdiv⟩
    refine ⟨hn, fun d hlt => ?_⟩
    by_cases h2 : d < 2
    · exact Or.inl h2
    · right
      intro hmod
      exact hdiv d (by omega) hlt (Nat.dvd_iff_mod_eq_zero.mpr hmod)

/-- Exact sporadic prime predicate on small primes up to `m(m-3)+1`. -/
def sporadicPrimesFor (m : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  let hi := max 2 (m * (m - 3) + 1)
  (List.range (hi + 1)).filterMap fun p =>
    let u := invMod m p
    if isPrimeBool p && decide (u > 0) then
      let h := max u (m - u)
      let N := if u ≤ m - u then (p * u - 1) / m else (p * (m - u) + 1) / m
      if N < h then some (p, u, h, N) else none
    else none

/-- Kernel-verified exact sporadic prime tables for `m = 3, 5, 7, 9, 11`. -/
theorem sporadic_classification_m3_to_m11 :
    sporadicPrimesFor 3 = [(2, 2, 2, 1)] ∧
    sporadicPrimesFor 5 = [(2, 3, 3, 1), (3, 2, 3, 1), (11, 1, 4, 2)] ∧
    sporadicPrimesFor 7 =
      [(2, 4, 4, 1), (3, 5, 5, 1), (5, 3, 4, 2), (11, 2, 5, 3), (13, 6, 6, 2), (29, 1, 6, 4)] ∧
    sporadicPrimesFor 9 =
      [(2, 5, 5, 1), (5, 2, 7, 1), (7, 4, 5, 3), (13, 7, 7, 3), (17, 8, 8, 2),
       (19, 1, 8, 2), (23, 2, 7, 5), (37, 1, 8, 4), (53, 8, 8, 6)] ∧
    sporadicPrimesFor 11 =
      [(2, 6, 6, 1), (3, 4, 7, 1), (5, 9, 9, 1), (7, 8, 8, 2), (17, 2, 9, 3),
       (23, 1, 10, 2), (43, 10, 10, 4), (67, 1, 10, 6), (89, 1, 10, 8)] := by
  decide +kernel

end SporadicClassification

/-! ## Section 3: General Single-Prime Dual Weights and Short-Brick Deficit -/

section SinglePrimeDualBounds

/-- Exact positive dual weights `w_n = p^{-(n+1)} * (1 - (-1/h)^{n+1}) / (h + 1)`. -/
noncomputable def dualWeight (p h : ℕ) (n : ℕ) : ℝ :=
  ((p : ℝ) ^ (n + 1))⁻¹ * ((1 - (-(1 / (h : ℝ))) ^ (n + 1)) / ((h : ℝ) + 1))

theorem dualWeight_nonneg {p h : ℕ} (hp : 1 ≤ p) (hh : 1 ≤ h) (n : ℕ) :
    0 ≤ dualWeight p h n := by
  unfold dualWeight
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hpow : (-(1 / (h : ℝ))) ^ (n + 1) ≤ 1 := by
    have habs : |(-(1 / (h : ℝ))) ^ (n + 1)| ≤ 1 := by
      rw [abs_pow, abs_neg, abs_div, abs_one, abs_of_pos (by linarith : (0 : ℝ) < h)]
      exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ hh1 (by linarith))
    exact (abs_le.mp habs).2
  have hnum : 0 ≤ 1 - (-(1 / (h : ℝ))) ^ (n + 1) := by linarith
  positivity

theorem dualWeight_zero {p h : ℕ} (hp : 1 ≤ p) (hh : 1 ≤ h) :
    (h : ℝ) * (p : ℝ) * dualWeight p h 0 = 1 := by
  unfold dualWeight
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have hh1 : (h : ℝ) + 1 ≠ 0 := by
    have : (1 : ℝ) ≤ h := by exact_mod_cast hh
    linarith
  simp only [zero_add, pow_one, one_div]
  field_simp [hp0, hh0, hh1]
  ring

theorem dualWeight_rec {p h : ℕ} (hp : 1 ≤ p) (hh : 1 ≤ h) (n : ℕ) :
    (h : ℝ) * (p : ℝ) * dualWeight p h (n + 1) + dualWeight p h n = ((p : ℝ) ^ (n + 1))⁻¹ := by
  unfold dualWeight
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have hh1 : (h : ℝ) + 1 ≠ 0 := by
    have : (1 : ℝ) ≤ h := by exact_mod_cast hh
    linarith
  have hpow : (-(1 / (h : ℝ))) ^ (n + 2) = -(1 / (h : ℝ)) * (-(1 / (h : ℝ))) ^ (n + 1) := by
    rw [pow_succ']
  rw [hpow, pow_succ (p : ℝ) (n + 1)]
  field_simp [hp0, hh0, hh1]
  ring

theorem dualWeight_one {p h : ℕ} (hp : 1 ≤ p) (hh : 1 ≤ h) :
    dualWeight p h 1 = ((h : ℝ) - 1) / ((p : ℝ) ^ 2 * (h : ℝ) ^ 2) := by
  unfold dualWeight
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have hh1 : (h : ℝ) + 1 ≠ 0 := by
    have : (1 : ℝ) ≤ h := by exact_mod_cast hh
    linarith
  have hsq : (-(1 / (h : ℝ))) ^ (1 + 1) = 1 / (h : ℝ) ^ 2 := by ring
  rw [hsq]
  field_simp [hp0, hh0, hh1]
  ring

/-- Partial-sum telescoping identity for the single-prime linear cover inequality. -/
theorem weighted_cover_partial_sum {p h : ℕ} (hp : 1 ≤ p) (hh : 1 ≤ h)
    (q : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), ((p : ℝ) ^ n)⁻¹ * q n =
      (∑ n ∈ Finset.range (N + 1), dualWeight p h n * ((h : ℝ) * (p : ℝ) * q n + q (n + 1))) -
        dualWeight p h N * q (N + 1) := by
  induction N with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, inv_one, one_mul]
    have h0 := dualWeight_zero hp hh
    linear_combination -(q 0) * h0
  | succ k ih =>
    rw [Finset.sum_range_succ (f := fun n => ((p : ℝ) ^ n)⁻¹ * q n),
      Finset.sum_range_succ (f := fun n => dualWeight p h n * ((h : ℝ) * (p : ℝ) * q n + q (n + 1))),
      ih]
    have hrec := dualWeight_rec hp hh k
    have hterm :
        dualWeight p h (k + 1) * ((h : ℝ) * (p : ℝ) * q (k + 1) + q (k + 2)) -
          dualWeight p h (k + 1) * q (k + 2) + dualWeight p h k * q (k + 1) =
          ((p : ℝ) ^ (k + 1))⁻¹ * q (k + 1) := by
      have : ((h : ℝ) * (p : ℝ) * dualWeight p h (k + 1) + dualWeight p h k) * q (k + 1) =
          ((p : ℝ) ^ (k + 1))⁻¹ * q (k + 1) := by rw [hrec]
      linarith
    linarith

/-- Closed-form sum of the dual weights `∑_{n=0}^∞ w_n = p / ((p - 1)(p h + 1))`. -/
theorem tsum_dualWeight {p h : ℕ} (hp : 2 ≤ p) (hh : 1 ≤ h) :
    HasSum (dualWeight p h) ((p : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) * (h : ℝ) + 1))) := by
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hh_ge1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hp_pos : (0 : ℝ) < p := by linarith
  have hh_pos : (0 : ℝ) < h := by linarith
  have h1 : HasSum (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) ((1 - (p : ℝ)⁻¹)⁻¹) :=
    hasSum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp_gt1)
  have hr2_norm : ‖(-(1 / ((p : ℝ) * (h : ℝ))))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_neg, abs_div, abs_one, abs_of_pos (by positivity)]
    exact (div_lt_one (by positivity)).mpr (by nlinarith)
  have h2 : HasSum (fun n : ℕ => (-(1 / ((p : ℝ) * (h : ℝ)))) ^ n)
      ((1 - (-(1 / ((p : ℝ) * (h : ℝ)))))⁻¹) :=
    hasSum_geometric_of_norm_lt_one hr2_norm
  have h1s := h1.mul_left (((p : ℝ) * ((h : ℝ) + 1))⁻¹)
  have h2s := h2.mul_left ((1 / ((p : ℝ) * (h : ℝ) * ((h : ℝ) + 1))))
  have hcomb := h1s.add h2s
  have hfun : (fun n : ℕ =>
      ((p : ℝ) * ((h : ℝ) + 1))⁻¹ * ((p : ℝ)⁻¹) ^ n +
      (1 / ((p : ℝ) * (h : ℝ) * ((h : ℝ) + 1))) * (-(1 / ((p : ℝ) * (h : ℝ)))) ^ n) =
      dualWeight p h := by
    funext n
    unfold dualWeight
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hh0 : (h : ℝ) ≠ 0 := by linarith
    have hh1 : (h : ℝ) + 1 ≠ 0 := by linarith
    have hpow1 : ((p : ℝ) ^ (n + 1))⁻¹ = (p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ n := by
      rw [pow_succ', mul_inv, inv_pow]
    have hpow2 : (-(1 / ((p : ℝ) * (h : ℝ)))) ^ n = ((p : ℝ)⁻¹) ^ n * (-(1 / (h : ℝ))) ^ n := by
      rw [← mul_pow]
      congr 1
      field_simp [hp0, hh0]
    rw [hpow1, hpow2, pow_succ' (-(1 / (h : ℝ))) n]
    simp only [one_div]
    field_simp [hp0, hh0, hh1]
    ring
  rw [hfun] at hcomb
  convert hcomb using 1
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hh0 : (h : ℝ) ≠ 0 := by linarith
  have hh1 : (h : ℝ) + 1 ≠ 0 := by linarith
  have hph1 : (p : ℝ) * (h : ℝ) + 1 ≠ 0 := by nlinarith
  simp only [one_div]
  field_simp [hp0, hp1, hh0, hh1, hph1]
  ring

/-- Universal single-prime upper bound: if `0 ≤ q_n ≤ 1` and `h p q_n + q_{n+1} ≥ 1` for all `n`,
then `1 - (2(p-1)/p) ∑ p^{-n} q_n ≤ (p h - 1)/(p h + 1)`. -/
theorem single_prime_amplitude_le {p h : ℕ} (hp : 2 ≤ p) (hh : 1 ≤ h)
    (q : ℕ → ℝ) (hq0 : ∀ n, 0 ≤ q n) (hq1 : ∀ n, q n ≤ 1)
    (hcov : ∀ n, 1 ≤ (h : ℝ) * (p : ℝ) * q n + q (n + 1)) :
    1 - (2 * ((p : ℝ) - 1) / (p : ℝ)) * (∑' n, ((p : ℝ) ^ n)⁻¹ * q n) ≤
      ((p : ℝ) * (h : ℝ) - 1) / ((p : ℝ) * (h : ℝ) + 1) := by
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hp_pos : (0 : ℝ) < p := by linarith
  have hgeom : Summable (fun n : ℕ => ((p : ℝ) ^ n)⁻¹) := by
    have hs : Summable (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) :=
      summable_geometric_of_lt_one (inv_nonneg.mpr hp_pos.le) (inv_lt_one_of_one_lt₀ hp_gt1)
    simpa [inv_pow] using hs
  have hq_sum : Summable (fun n : ℕ => ((p : ℝ) ^ n)⁻¹ * q n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hq0 n)) (fun n => ?_) hgeom
    have : ((p : ℝ) ^ n)⁻¹ * q n ≤ ((p : ℝ) ^ n)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left (hq1 n) (by positivity)
    simpa using this
  have htsum_ge : (p : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) * (h : ℝ) + 1)) ≤
      ∑' n, ((p : ℝ) ^ n)⁻¹ * q n := by
    have hlim_q : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), ((p : ℝ) ^ n)⁻¹ * q n) atTop
        (nhds (∑' n, ((p : ℝ) ^ n)⁻¹ * q n)) :=
      hq_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hlim_w : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), dualWeight p h n) atTop
        (nhds ((p : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) * (h : ℝ) + 1)))) :=
      (tsum_dualWeight hp hh).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hlim_tail : Tendsto (fun N => dualWeight p h N * q (N + 1)) atTop (nhds 0) := by
      refine squeeze_zero (fun N => mul_nonneg (dualWeight_nonneg (p := p) (h := h) (by omega) hh N) (hq0 _))
        (fun N => ?_) (tsum_dualWeight hp hh).summable.tendsto_atTop_zero
      simpa using mul_le_mul_of_nonneg_left (hq1 (N + 1)) (dualWeight_nonneg (p := p) (h := h) (by omega) hh N)
    have hlim_lhs : Tendsto
        (fun N => (∑ n ∈ Finset.range (N + 1), dualWeight p h n) - dualWeight p h N * q (N + 1))
        atTop (nhds ((p : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) * (h : ℝ) + 1)))) := by
      simpa using hlim_w.sub hlim_tail
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_q (Eventually.of_forall fun N => ?_)
    dsimp only
    rw [weighted_cover_partial_sum (p := p) (h := h) (by omega) hh q N]
    have hsum_le : ∑ n ∈ Finset.range (N + 1), dualWeight p h n ≤
        ∑ n ∈ Finset.range (N + 1), dualWeight p h n * ((h : ℝ) * (p : ℝ) * q n + q (n + 1)) := by
      refine Finset.sum_le_sum fun n _ => ?_
      have := mul_le_mul_of_nonneg_left (hcov n) (dualWeight_nonneg (p := p) (h := h) (by omega) hh n)
      simpa using this
    linarith
  have hcoef : 0 ≤ 2 * ((p : ℝ) - 1) / (p : ℝ) := by
    have : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    positivity
  have hmul := mul_le_mul_of_nonneg_left htsum_ge hcoef
  have hid :
      1 - (2 * ((p : ℝ) - 1) / (p : ℝ)) *
        ((p : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) * (h : ℝ) + 1))) =
      ((p : ℝ) * (h : ℝ) - 1) / ((p : ℝ) * (h : ℝ) + 1) := by
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hph1 : (p : ℝ) * (h : ℝ) + 1 ≠ 0 := by
      have : (1 : ℝ) ≤ h := by exact_mod_cast hh
      nlinarith
    field_simp [hp0, hp1, hph1]
    ring
  linarith

/-- General short-brick quantitative deficit for sporadic primes (`N < h`):
given slack `σ_n = h p q_n + q_{n+1} - 1 ≥ 0` and window constraint
`B (p σ_0 + σ_1) + (W / K) σ_2 ≥ 1 - W / K` (`K = p h`, `0 ≤ W ≤ K`, `1 ≤ B`, `W ≤ B`),
the amplitude drops below `(K - 1)/(K + 1)` by at least
`(2(p-1)/p) (1 - W/K) (h - 1) / (p² h² B)`. -/
theorem sporadic_short_brick_deficit {p h : ℕ} (hp : 2 ≤ p) (hh : 2 ≤ h)
    (q : ℕ → ℝ) (hq0 : ∀ n, 0 ≤ q n) (hq1 : ∀ n, q n ≤ 1)
    (hcov : ∀ n, 1 ≤ (h : ℝ) * (p : ℝ) * q n + q (n + 1))
    (W B : ℝ) (hW0 : 0 ≤ W) (hWK : W ≤ (p : ℝ) * (h : ℝ)) (hB : 1 ≤ B) (hWB : W ≤ B)
    (hwin : 1 - W / ((p : ℝ) * (h : ℝ)) ≤
      B * ((p : ℝ) * ((h : ℝ) * (p : ℝ) * q 0 + q 1 - 1) +
        ((h : ℝ) * (p : ℝ) * q 1 + q 2 - 1)) +
      (W / ((p : ℝ) * (h : ℝ))) * ((h : ℝ) * (p : ℝ) * q 2 + q 3 - 1)) :
    1 - (2 * ((p : ℝ) - 1) / (p : ℝ)) * (∑' n, ((p : ℝ) ^ n)⁻¹ * q n) ≤
      ((p : ℝ) * (h : ℝ) - 1) / ((p : ℝ) * (h : ℝ) + 1) -
        (2 * ((p : ℝ) - 1) / (p : ℝ)) * (1 - W / ((p : ℝ) * (h : ℝ))) *
          (((h : ℝ) - 1) / ((p : ℝ) ^ 2 * (h : ℝ) ^ 2 * B)) := by
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hh_ge2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hp_pos : (0 : ℝ) < p := by linarith
  have hh_pos : (0 : ℝ) < h := by linarith
  have hB_pos : (0 : ℝ) < B := by linarith
  let σ : ℕ → ℝ := fun n => (h : ℝ) * (p : ℝ) * q n + q (n + 1) - 1
  have hσ : ∀ n, 0 ≤ σ n := fun n => sub_nonneg.mpr (hcov n)
  have hw0 : dualWeight p h 0 = 1 / ((p : ℝ) * (h : ℝ)) := by
    have := dualWeight_zero (by omega : 1 ≤ p) (by omega : 1 ≤ h)
    field_simp [hp_pos.ne', hh_pos.ne']
    linarith
  have hw1 : dualWeight p h 1 = ((h : ℝ) - 1) / ((p : ℝ) ^ 2 * (h : ℝ) ^ 2) :=
    dualWeight_one (by omega) (by omega)
  have hw2 : dualWeight p h 2 = ((h : ℝ) ^ 2 - (h : ℝ) + 1) / ((p : ℝ) ^ 3 * (h : ℝ) ^ 3) := by
    unfold dualWeight
    have hh1 : (h : ℝ) + 1 ≠ 0 := by linarith
    have hcube : (-(1 / (h : ℝ))) ^ (2 + 1) = -(1 / (h : ℝ) ^ 3) := by ring
    rw [hcube]
    field_simp [hp_pos.ne', hh_pos.ne', hh1]
    ring
  have hc0 : (dualWeight p h 1 / B) * (B * (p : ℝ)) ≤ dualWeight p h 0 := by
    rw [hw0, hw1]
    field_simp [hp_pos.ne', hh_pos.ne', hB_pos.ne']
    nlinarith
  have hc1 : (dualWeight p h 1 / B) * B ≤ dualWeight p h 1 := by
    have : (dualWeight p h 1 / B) * B = dualWeight p h 1 := div_mul_cancel₀ _ hB_pos.ne'
    linarith
  have hc2 : (dualWeight p h 1 / B) * (W / ((p : ℝ) * (h : ℝ))) ≤ dualWeight p h 2 := by
    rw [hw1, hw2]
    have hden : (0 : ℝ) < (p : ℝ) ^ 3 * (h : ℝ) ^ 3 * B := by positivity
    rw [show ((h : ℝ) - 1) / ((p : ℝ) ^ 2 * (h : ℝ) ^ 2) / B * (W / ((p : ℝ) * (h : ℝ))) =
        (((h : ℝ) - 1) * W) / ((p : ℝ) ^ 3 * (h : ℝ) ^ 3 * B) by
          field_simp [hp_pos.ne', hh_pos.ne', hB_pos.ne']]
    rw [show ((h : ℝ) ^ 2 - (h : ℝ) + 1) / ((p : ℝ) ^ 3 * (h : ℝ) ^ 3) =
        (((h : ℝ) ^ 2 - (h : ℝ) + 1) * B) / ((p : ℝ) ^ 3 * (h : ℝ) ^ 3 * B) by
          field_simp [hp_pos.ne', hh_pos.ne', hB_pos.ne']]
    refine div_le_div_of_nonneg_right ?_ hden.le
    have hpoly : (h : ℝ) - 1 ≤ (h : ℝ) ^ 2 - (h : ℝ) + 1 := by nlinarith
    have h1 : ((h : ℝ) - 1) * W ≤ ((h : ℝ) - 1) * B :=
      mul_le_mul_of_nonneg_left hWB (by linarith)
    have h2 : ((h : ℝ) - 1) * B ≤ ((h : ℝ) ^ 2 - (h : ℝ) + 1) * B :=
      mul_le_mul_of_nonneg_right hpoly hB_pos.le
    linarith
  -- Key extra slack term `Δ = (1 - W/(p h)) * (h - 1) / (p^2 h^2 B)`:
  let Δ : ℝ := (1 - W / ((p : ℝ) * (h : ℝ))) * (((h : ℝ) - 1) / ((p : ℝ) ^ 2 * (h : ℝ) ^ 2 * B))
  have hΔ_le : Δ ≤ dualWeight p h 0 * σ 0 + dualWeight p h 1 * σ 1 + dualWeight p h 2 * σ 2 := by
    have hΔ_eq : Δ = (dualWeight p h 1 / B) * (1 - W / ((p : ℝ) * (h : ℝ))) := by
      simp only [Δ, hw1]
      field_simp [hp_pos.ne', hh_pos.ne', hB_pos.ne']
    rw [hΔ_eq]
    have hw1_nn : 0 ≤ dualWeight p h 1 := dualWeight_nonneg (p := p) (h := h) (by omega) (by omega) 1
    have h1 := mul_le_mul_of_nonneg_left hwin (div_nonneg hw1_nn hB_pos.le)
    have h2 : (dualWeight p h 1 / B) * (B * ((p : ℝ) * σ 0 + σ 1) + (W / ((p : ℝ) * (h : ℝ))) * σ 2) =
        ((dualWeight p h 1 / B) * (B * (p : ℝ))) * σ 0 +
        ((dualWeight p h 1 / B) * B) * σ 1 +
        ((dualWeight p h 1 / B) * (W / ((p : ℝ) * (h : ℝ)))) * σ 2 := by ring
    have h3 : ((dualWeight p h 1 / B) * (B * (p : ℝ))) * σ 0 +
        ((dualWeight p h 1 / B) * B) * σ 1 +
        ((dualWeight p h 1 / B) * (W / ((p : ℝ) * (h : ℝ)))) * σ 2 ≤
        dualWeight p h 0 * σ 0 + dualWeight p h 1 * σ 1 + dualWeight p h 2 * σ 2 := by
      have ht0 := mul_le_mul_of_nonneg_right hc0 (hσ 0)
      have ht1 := mul_le_mul_of_nonneg_right hc1 (hσ 1)
      have ht2 := mul_le_mul_of_nonneg_right hc2 (hσ 2)
      linarith
    exact le_trans h1 (by simpa [σ, h2] using h3)
  have hgeom : Summable (fun n : ℕ => ((p : ℝ) ^ n)⁻¹) := by
    have hs : Summable (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) :=
      summable_geometric_of_lt_one (inv_nonneg.mpr hp_pos.le) (inv_lt_one_of_one_lt₀ hp_gt1)
    simpa [inv_pow] using hs
  have hq_sum : Summable (fun n : ℕ => ((p : ℝ) ^ n)⁻¹ * q n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hq0 n)) (fun n => ?_) hgeom
    have : ((p : ℝ) ^ n)⁻¹ * q n ≤ ((p : ℝ) ^ n)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left (hq1 n) (by positivity)
    simpa using this
  have htsum_ge : (p : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) * (h : ℝ) + 1)) + Δ ≤
      ∑' n, ((p : ℝ) ^ n)⁻¹ * q n := by
    have hh1 : 1 ≤ h := by omega
    have hlim_q : Tendsto (fun N => ∑ n ∈ Finset.range (N + 3), ((p : ℝ) ^ n)⁻¹ * q n) atTop
        (nhds (∑' n, ((p : ℝ) ^ n)⁻¹ * q n)) :=
      hq_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 3)
    have hlim_w : Tendsto (fun N => ∑ n ∈ Finset.range (N + 3), dualWeight p h n) atTop
        (nhds ((p : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) * (h : ℝ) + 1)))) :=
      (tsum_dualWeight hp hh1).tendsto_sum_nat.comp (tendsto_add_atTop_nat 3)
    have hlim_tail : Tendsto (fun N => dualWeight p h (N + 2) * q (N + 3)) atTop (nhds 0) := by
      refine squeeze_zero
        (fun N => mul_nonneg (dualWeight_nonneg (p := p) (h := h) (by omega) hh1 _) (hq0 _))
        (fun N => ?_)
        ((tsum_dualWeight hp hh1).summable.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 2))
      simpa using mul_le_mul_of_nonneg_left (hq1 (N + 3))
        (dualWeight_nonneg (p := p) (h := h) (by omega) hh1 _)
    have hlim_lhs : Tendsto
        (fun N => (∑ n ∈ Finset.range (N + 3), dualWeight p h n) + Δ - dualWeight p h (N + 2) * q (N + 3))
        atTop (nhds ((p : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) * (h : ℝ) + 1)) + Δ)) := by
      simpa using (hlim_w.add_const Δ).sub hlim_tail
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_q (Eventually.of_forall fun N => ?_)
    dsimp only
    have hpart := weighted_cover_partial_sum (p := p) (h := h) (by omega : 1 ≤ p) hh1 q (N + 2)
    rw [show N + 2 + 1 = N + 3 from rfl] at hpart
    rw [hpart]
    have hsum_split :
        ∑ n ∈ Finset.range (N + 3), dualWeight p h n * ((h : ℝ) * (p : ℝ) * q n + q (n + 1)) =
        (∑ n ∈ Finset.range (N + 3), dualWeight p h n) +
        ∑ n ∈ Finset.range (N + 3), dualWeight p h n * σ n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [σ]; ring
    rw [hsum_split]
    have h3_le : dualWeight p h 0 * σ 0 + dualWeight p h 1 * σ 1 + dualWeight p h 2 * σ 2 ≤
        ∑ n ∈ Finset.range (N + 3), dualWeight p h n * σ n := by
      have hsub : Finset.range 3 ⊆ Finset.range (N + 3) := Finset.range_mono (by omega)
      have hsum3 : ∑ n ∈ Finset.range 3, dualWeight p h n * σ n =
          dualWeight p h 0 * σ 0 + dualWeight p h 1 * σ 1 + dualWeight p h 2 * σ 2 := by
        simp [Finset.sum_range_succ, add_assoc]
      rw [← hsum3]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
        mul_nonneg (dualWeight_nonneg (p := p) (h := h) (by omega) (by omega) n) (hσ n)
    linarith
  have hcoef : 0 ≤ 2 * ((p : ℝ) - 1) / (p : ℝ) := by
    have : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    positivity
  have hmul := mul_le_mul_of_nonneg_left htsum_ge hcoef
  have hid :
      1 - (2 * ((p : ℝ) - 1) / (p : ℝ)) *
        ((p : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) * (h : ℝ) + 1))) =
      ((p : ℝ) * (h : ℝ) - 1) / ((p : ℝ) * (h : ℝ) + 1) := by
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hph1 : (p : ℝ) * (h : ℝ) + 1 ≠ 0 := by nlinarith
    field_simp [hp_pos.ne', hp1, hph1]
    ring
  have hΔ_mul :
      (2 * ((p : ℝ) - 1) / (p : ℝ)) * Δ =
      (2 * ((p : ℝ) - 1) / (p : ℝ)) * (1 - W / ((p : ℝ) * (h : ℝ))) *
        (((h : ℝ) - 1) / ((p : ℝ) ^ 2 * (h : ℝ) ^ 2 * B)) := by
    simp only [Δ]; ring
  linarith

end SinglePrimeDualBounds

/-! ## Section 4: Exact All-Depth Dyadic 3-Point Theorem (`α_3({2}) = 4/7`) -/

section DyadicAllDepth

private def lookup8 {α : Type} (v0 v1 v2 v3 v4 v5 v6 v7 : α) : ℕ → α
  | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3
  | 4 => v4 | 5 => v5 | 6 => v6 | _ => v7

private def lookup16 {α : Type} (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : α) : ℕ → α
  | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3
  | 4 => v4 | 5 => v5 | 6 => v6 | 7 => v7
  | 8 => v8 | 9 => v9 | 10 => v10 | 11 => v11
  | 12 => v12 | 13 => v13 | 14 => v14 | _ => v15

/-- Minimum of a non-empty list of integers (returns `0` on `[]`). -/
private def listMinInt : List ℤ → ℤ
  | [] => 0
  | [x] => x
  | x :: xs => min x (listMinInt xs)

private theorem listMinInt_le {l : List ℤ} {x : ℤ} (hx : x ∈ l) : listMinInt l ≤ x := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst hx
      simp [listMinInt]
    | cons b t' =>
      simp only [listMinInt]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih hmem)

private theorem exists_mem_eq_listMinInt {l : List ℤ} (hl : l ≠ []) :
    ∃ x ∈ l, listMinInt l = x := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil => exact ⟨a, by simp, rfl⟩
    | cons b t' =>
      obtain ⟨y, hy, hmin⟩ := ih (List.cons_ne_nil b t')
      simp only [listMinInt]
      by_cases hle : a ≤ listMinInt (b :: t')
      · exact ⟨a, List.mem_cons_self, min_eq_left hle⟩
      · exact ⟨y, List.mem_cons_of_mem a hy, by rw [min_eq_right (le_of_not_ge hle), hmin]⟩

/-- Recursive dyadic minimum block cost `C_k(t, x, y)` for depth `k`, parity `t ∈ {0, 1}`,
and `k`-bit left/right endpoint codes `x, y < 2^k`. -/
def dyadicMinCost : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _ => 0
  | k + 1, t, x, y =>
    let n := 2 ^ k
    let a := x / n
    let l := x % n
    let c := y / n
    let h := y % n
    let b := (1 + t + a + c) % 2
    listMinInt ((List.range n).map fun i =>
      ((a + b : ℕ) : ℤ) + dyadicMinCost k a l i + dyadicMinCost k b i h)

theorem dyadicMinCost_succ_le {k t x y i : ℕ} (hi : i < 2 ^ k) :
    dyadicMinCost (k + 1) t x y ≤
      (((x / 2 ^ k + (1 + t + x / 2 ^ k + y / 2 ^ k) % 2 : ℕ) : ℤ) +
        dyadicMinCost k (x / 2 ^ k) (x % 2 ^ k) i +
        dyadicMinCost k ((1 + t + x / 2 ^ k + y / 2 ^ k) % 2) i (y % 2 ^ k)) := by
  rw [dyadicMinCost]
  apply listMinInt_le
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

theorem exists_dyadicMinCost_succ_eq (k t x y : ℕ) :
    ∃ i < 2 ^ k, dyadicMinCost (k + 1) t x y =
      (((x / 2 ^ k + (1 + t + x / 2 ^ k + y / 2 ^ k) % 2 : ℕ) : ℤ) +
        dyadicMinCost k (x / 2 ^ k) (x % 2 ^ k) i +
        dyadicMinCost k ((1 + t + x / 2 ^ k + y / 2 ^ k) % 2) i (y % 2 ^ k)) := by
  rw [dyadicMinCost]
  have hne : ((List.range (2 ^ k)).map fun i =>
      (((x / 2 ^ k + (1 + t + x / 2 ^ k + y / 2 ^ k) % 2 : ℕ) : ℤ) +
        dyadicMinCost k (x / 2 ^ k) (x % 2 ^ k) i +
        dyadicMinCost k ((1 + t + x / 2 ^ k + y / 2 ^ k) % 2) i (y % 2 ^ k))) ≠ [] := by
    rw [List.ne_nil_iff_length_pos, List.length_map, List.length_range]
    positivity
  obtain ⟨v, hv, hmin⟩ := exists_mem_eq_listMinInt hne
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  exact ⟨i, List.mem_range.mp hi, hmin⟩

/-- The `3 × 16` integer potential table `U₇` for the exact `w = 7` dyadic lower bound. -/
def u7 (s j : ℕ) : ℤ :=
  match s with
  | 0 => lookup16 8 1 7 0 6 (-1) 1 1 5 5 5 (-2) 0 (-3) (-2) (-2) j
  | 1 => lookup16 (-1) 0 3 1 (-1) (-1) 5 4 (-1) 0 1 (-1) (-7) (-7) (-2) (-3) j
  | _ => lookup16 0 (-2) 3 (-2) 0 0 9 5 0 (-2) 3 (-2) 0 0 9 5 j

/-- The `3 × 16` integer potential table `U₂₁` for the `w = 21` zero-slack divisibility certificate. -/
def u21 (s j : ℕ) : ℤ :=
  match s with
  | 0 => lookup16 7 (-14) 12 (-9) 15 (-6) (-17) (-38) (-6) (-6) (-3) (-24) 0 (-21) (-17) (-38) j
  | 1 => lookup16 17 12 0 11 15 12 9 12 17 12 3 14 3 0 3 6 j
  | _ => lookup16 (-15) (-6) 0 0 (-15) (-9) 12 6 (-15) (-6) 0 0 (-15) (-9) 26 20 j

/-- The 8-state lower envelope `lo` for `U₇`. -/
def lo7 (s j : ℕ) : ℤ :=
  match s with
  | 0 => lookup8 0 0 0 0 0 0 0 0 j
  | 1 => lookup8 1 0 (-1) 1 (-2) (-2) (-3) (-2) j
  | _ => lookup8 0 2 (-3) 2 0 0 (-9) (-5) j

/-- The 8-state upper envelope `hi` for `U₇`. -/
def hi7 (s j : ℕ) : ℤ :=
  match s with
  | 0 => lookup8 2 2 2 2 2 2 2 2 j
  | 1 => lookup8 10 9 8 3 7 7 2 0 j
  | _ => lookup8 9 11 6 7 9 9 0 0 j

/-- The 8-state potential for the sharp 3-layer constant `4/3`. -/
def v43 (j : ℕ) : ℤ :=
  lookup8 0 (-2) (-1) (-3) 0 (-2) (-1) (-3) j

private def tblC3 (t l h : ℕ) : ℤ :=
  match t with
  | 0 => match l with
    | 0 => lookup8 4 4 4 3 3 2 3 3 h
    | 1 => lookup8 4 4 5 4 4 3 3 3 h
    | 2 => lookup8 4 3 4 4 3 3 3 2 h
    | 3 => lookup8 5 5 6 6 5 5 4 4 h
    | 4 => lookup8 4 4 3 3 4 4 5 5 h
    | 5 => lookup8 4 4 4 3 5 4 5 5 h
    | 6 => lookup8 5 4 4 4 5 5 6 5 h
    | _ => lookup8 6 5 6 6 7 7 7 6 h
  | 1 => match l with
    | 0 => lookup8 3 2 3 3 4 4 4 3 h
    | 1 => lookup8 4 3 3 3 4 4 5 4 h
    | 2 => lookup8 3 3 3 2 4 3 4 4 h
    | 3 => lookup8 5 5 4 4 5 5 6 6 h
    | 4 => lookup8 4 4 5 5 4 4 3 3 h
    | 5 => lookup8 5 4 5 5 4 4 4 3 h
    | 6 => lookup8 5 5 6 5 5 4 4 4 h
    | _ => lookup8 7 7 7 6 6 5 6 6 h
  | _ => 0

private def q7_0 (t l h : ℕ) : ℤ :=
  match t with
  | 0 => match l with
    | 0 => lookup8 4 4 4 (-3) (-3) (-10) (-3) (-3) h
    | 1 => lookup8 4 4 11 4 4 (-3) (-3) (-3) h
    | 2 => lookup8 4 (-3) 4 4 (-3) (-3) (-3) (-10) h
    | 3 => lookup8 11 4 11 11 4 4 4 (-3) h
    | 4 => lookup8 4 4 (-3) (-3) 4 4 11 11 h
    | 5 => lookup8 4 4 4 (-3) 11 4 11 11 h
    | 6 => lookup8 11 4 4 4 11 11 18 11 h
    | _ => lookup8 18 11 11 11 18 18 25 18 h
  | 1 => match l with
    | 0 => lookup8 (-3) (-10) (-3) (-3) 4 4 4 (-3) h
    | 1 => lookup8 4 (-3) (-3) (-3) 4 4 11 4 h
    | 2 => lookup8 (-3) (-3) (-3) (-10) 4 (-3) 4 4 h
    | 3 => lookup8 4 4 4 (-3) 11 4 11 11 h
    | 4 => lookup8 4 4 11 11 4 4 (-3) (-3) h
    | 5 => lookup8 11 4 11 11 4 4 4 (-3) h
    | 6 => lookup8 11 11 18 11 11 4 4 4 h
    | _ => lookup8 18 18 25 18 18 11 11 11 h
  | _ => 0

private def q7_1 (t l h : ℕ) : ℤ :=
  match t with
  | 0 => match l with
    | 0 => lookup8 1 2 3 1 (-3) (-3) (-2) 4 h
    | 1 => lookup8 7 1 9 7 3 (-4) 4 3 h
    | 2 => lookup8 (-1) 0 8 6 (-5) 2 (-4) (-5) h
    | 3 => lookup8 1 2 10 15 (-3) 4 2 (-3) h
    | 4 => lookup8 (-2) 6 0 (-2) 1 1 13 15 h
    | 5 => lookup8 5 6 0 (-2) 1 8 16 15 h
    | 6 => lookup8 4 (-2) 2 4 3 7 18 14 h
    | _ => lookup8 5 6 7 12 8 15 20 15 h
  | 1 => match l with
    | 0 => lookup8 (-6) (-5) (-4) 1 (-3) 4 9 4 h
    | 1 => lookup8 0 (-6) 2 0 3 3 15 10 h
    | 2 => lookup8 (-1) 0 (-6) (-8) (-5) 2 10 9 h
    | 3 => lookup8 1 2 (-4) (-6) 4 4 12 18 h
    | 4 => lookup8 5 (-1) 7 12 1 8 2 1 h
    | 5 => lookup8 5 6 14 12 1 8 2 1 h
    | 6 => lookup8 7 5 13 11 3 0 4 7 h
    | _ => lookup8 12 13 14 12 8 8 9 15 h
  | _ => 0

private def q7_2 (t l h : ℕ) : ℤ :=
  match t with
  | 0 => match l with
    | 0 => lookup8 2 0 5 0 (-5) (-5) 4 0 h
    | 1 => lookup8 4 2 7 2 (-3) (-3) 6 2 h
    | 2 => lookup8 (-1) (-3) 2 4 (-1) (-1) 1 (-3) h
    | 3 => lookup8 4 5 10 12 4 7 6 5 h
    | 4 => lookup8 2 0 (-2) (-7) 2 2 11 14 h
    | 5 => lookup8 2 0 (-2) (-7) 9 2 11 14 h
    | 6 => lookup8 0 (-2) (-4) (-2) 0 7 16 12 h
    | _ => lookup8 7 2 7 5 11 14 20 16 h
  | 1 => match l with
    | 0 => lookup8 (-5) (-7) (-2) (-7) 2 2 11 7 h
    | 1 => lookup8 (-3) (-5) 0 (-5) 4 4 13 9 h
    | 2 => lookup8 (-1) (-3) (-5) (-10) (-1) (-1) 8 11 h
    | 3 => lookup8 4 5 0 (-2) 4 7 16 19 h
    | 4 => lookup8 2 0 5 7 2 2 4 0 h
    | 5 => lookup8 9 0 5 7 2 2 4 0 h
    | 6 => lookup8 0 5 10 5 0 0 2 5 h
    | _ => lookup8 11 12 14 9 7 4 13 12 h
  | _ => 0

private def q21_0 (t l h : ℕ) : ℤ :=
  match t with
  | 0 => match l with
    | 0 => lookup8 12 5 12 (-9) (-9) (-30) (-9) (-30) h
    | 1 => lookup8 12 12 33 12 12 (-9) (-9) (-23) h
    | 2 => lookup8 12 (-9) 12 12 (-9) (-9) (-9) (-44) h
    | 3 => lookup8 33 12 33 33 12 12 12 (-23) h
    | 4 => lookup8 12 5 (-9) (-9) 12 12 33 12 h
    | 5 => lookup8 12 12 12 (-9) 33 12 33 19 h
    | 6 => lookup8 33 12 12 12 33 33 54 19 h
    | _ => lookup8 54 33 47 47 68 68 75 54 h
  | 1 => match l with
    | 0 => lookup8 (-9) (-30) (-9) (-16) 12 5 12 (-23) h
    | 1 => lookup8 12 (-9) (-9) (-9) 12 12 33 (-2) h
    | 2 => lookup8 (-9) (-9) (-9) (-30) 12 (-9) 12 (-2) h
    | 3 => lookup8 12 12 12 (-9) 33 12 33 19 h
    | 4 => lookup8 12 12 33 26 12 5 (-9) (-23) h
    | 5 => lookup8 33 12 33 33 12 12 12 (-23) h
    | 6 => lookup8 33 33 54 33 33 12 12 (-2) h
    | _ => lookup8 68 68 75 54 54 33 47 33 h
  | _ => 0

private def q21_1 (t l h : ℕ) : ℤ :=
  match t with
  | 0 => match l with
    | 0 => lookup8 3 (-2) (-5) 13 (-5) (-8) (-11) 6 h
    | 1 => lookup8 29 3 21 32 7 (-3) 15 11 h
    | 2 => lookup8 11 6 24 42 3 21 (-3) 0 h
    | 3 => lookup8 0 (-5) 13 45 (-8) 10 (-14) (-11) h
    | 4 => lookup8 (-10) 6 (-18) (-7) 3 0 18 42 h
    | 5 => lookup8 14 9 (-15) 3 6 24 42 45 h
    | 6 => lookup8 17 (-9) 9 20 30 27 45 41 h
    | _ => lookup8 21 16 13 45 34 52 49 52 h
  | 1 => match l with
    | 0 => lookup8 (-18) (-23) (-26) 6 (-5) 13 10 13 h
    | 1 => lookup8 8 (-18) 0 11 21 18 36 32 h
    | 2 => lookup8 11 6 (-18) 0 3 21 39 42 h
    | 3 => lookup8 0 (-5) (-29) (-11) 13 10 28 45 h
    | 4 => lookup8 11 (-15) 3 42 3 21 (-3) (-7) h
    | 5 => lookup8 14 9 27 45 6 24 0 3 h
    | 6 => lookup8 38 12 30 41 16 6 24 20 h
    | _ => lookup8 42 37 34 52 34 31 28 45 h
  | _ => 0

private def q21_2 (t l h : ℕ) : ℤ :=
  match t with
  | 0 => match l with
    | 0 => lookup8 6 15 21 14 (-15) (-9) 12 6 h
    | 1 => lookup8 (-3) 6 12 5 (-24) (-18) 3 (-3) h
    | 2 => lookup8 (-9) 0 6 20 (-9) (-3) (-3) (-9) h
    | 3 => lookup8 (-9) 21 27 41 (-9) 18 (-3) 5 h
    | 4 => lookup8 6 15 0 0 6 12 33 41 h
    | 5 => lookup8 0 9 (-6) (-6) 21 6 27 35 h
    | 6 => lookup8 0 9 (-6) 8 0 27 48 35 h
    | _ => lookup8 13 15 21 35 27 54 54 48 h
  | 1 => match l with
    | 0 => lookup8 (-15) (-6) 0 0 6 12 33 20 h
    | 1 => lookup8 (-24) (-15) (-9) (-9) (-3) 3 24 11 h
    | 2 => lookup8 (-9) 0 (-15) (-15) (-9) (-3) 18 26 h
    | 3 => lookup8 (-9) 21 (-15) (-1) (-9) 18 39 47 h
    | 4 => lookup8 6 15 21 35 6 12 12 6 h
    | 5 => lookup8 21 9 15 29 0 6 6 0 h
    | 6 => lookup8 0 30 36 29 0 6 6 14 h
    | _ => lookup8 27 57 42 42 13 12 33 41 h
  | _ => 0

private def tblA0 (t l h : ℕ) : ℤ :=
  match t with
  | 0 => match l with
    | 0 => lookup8 1 1 1 0 0 (-1) 0 0 h
    | 1 => lookup8 1 1 2 1 1 0 0 0 h
    | 2 => lookup8 1 0 1 1 0 0 0 (-1) h
    | 3 => lookup8 2 2 3 3 2 2 1 1 h
    | 4 => lookup8 1 1 0 0 1 1 2 2 h
    | 5 => lookup8 1 1 1 0 2 1 2 2 h
    | 6 => lookup8 2 2 1 2 2 3 3 3 h
    | _ => lookup8 3 2 3 3 4 4 4 3 h
  | 1 => match l with
    | 0 => lookup8 0 (-1) 0 0 1 1 1 0 h
    | 1 => lookup8 1 0 0 0 1 1 2 1 h
    | 2 => lookup8 0 0 0 (-1) 1 0 1 1 h
    | 3 => lookup8 2 2 1 1 2 2 3 3 h
    | 4 => lookup8 1 1 2 2 1 1 0 0 h
    | 5 => lookup8 2 1 2 2 1 1 1 0 h
    | 6 => lookup8 2 3 3 3 2 2 1 2 h
    | _ => lookup8 4 4 4 3 3 2 3 3 h
  | _ => 0

private def tblE0 (t l h : ℕ) : ℤ :=
  match t with
  | 0 => match l with
    | 0 => lookup8 2 2 2 1 1 0 1 1 h
    | 1 => lookup8 3 2 3 2 2 1 2 1 h
    | 2 => lookup8 2 1 2 2 1 1 1 0 h
    | 3 => lookup8 3 3 4 4 3 3 2 2 h
    | 4 => lookup8 2 3 2 1 3 2 3 4 h
    | 5 => lookup8 2 2 2 1 3 2 3 3 h
    | 6 => lookup8 3 3 3 3 4 4 4 4 h
    | _ => lookup8 4 3 4 4 5 5 5 4 h
  | 1 => match l with
    | 0 => lookup8 1 0 1 1 2 2 2 1 h
    | 1 => lookup8 2 1 2 1 3 2 3 2 h
    | 2 => lookup8 1 1 1 0 2 1 2 2 h
    | 3 => lookup8 3 3 2 2 3 3 4 4 h
    | 4 => lookup8 3 2 3 4 2 3 2 1 h
    | 5 => lookup8 3 2 3 3 2 2 2 1 h
    | 6 => lookup8 4 4 4 4 3 3 3 3 h
    | _ => lookup8 5 5 5 4 4 3 4 4 h
  | _ => 0

private def witA3 (t l h : ℕ) : ℕ :=
  match t with
  | 0 => match l with
    | 0 => lookup8 23699728 22192260 9480468 23699728 9480468 23699728 23699728 22192260 h
    | 1 => lookup8 7155712 22151300 22151300 23724176 22151300 23724176 7155712 22151300 h
    | 2 => lookup8 8759304 21864456 21864456 23961616 21864456 23961616 8759304 21864456 h
    | 3 => lookup8 6893824 22028548 22028548 6893824 22028548 6893824 6893824 22028548 h
    | 4 => lookup8 22061316 6926592 6926592 22061316 6926592 22061316 22061316 6926592 h
    | 5 => lookup8 21831688 23928848 6951040 21831688 6951040 21831688 21831688 23928848 h
    | 6 => lookup8 9807892 7188480 7188480 21340160 7188480 21340160 9807892 7188480 h
    | _ => lookup8 9447700 23666960 7147520 21241922 7147520 21241922 9447700 23666960 h
  | 1 => match l with
    | 0 => lookup8 9480468 23699728 23699728 22192260 23699728 22192260 9480468 23699728 h
    | 1 => lookup8 22151300 23724176 7155712 22151300 7155712 22151300 22151300 23724176 h
    | 2 => lookup8 21864456 23961616 8759304 21864456 8759304 21864456 21864456 23961616 h
    | 3 => lookup8 22028548 6893824 6893824 22028548 6893824 22028548 22028548 6893824 h
    | 4 => lookup8 6926592 22061316 22061316 6926592 22061316 6926592 6926592 22061316 h
    | 5 => lookup8 6951040 21831688 21831688 23928848 21831688 23928848 6951040 21831688 h
    | 6 => lookup8 7188480 21340160 9807892 7188480 9807892 7188480 7188480 21340160 h
    | _ => lookup8 7147520 21241922 9447700 23666960 9447700 23666960 7147520 21241922 h
  | _ => 0

private def witE3 (t l h : ℕ) : ℕ :=
  match t with
  | 0 => match l with
    | 0 => lookup8 23699728 22192260 9480468 23699728 9480468 23699728 23699728 22192260 h
    | 1 => lookup8 11347968 22151300 22151300 23724176 22151300 23724176 11347968 22151300 h
    | 2 => lookup8 8759304 21864456 21864456 23961616 21864456 23961616 8759304 21864456 h
    | 3 => lookup8 8661066 22028548 22028548 8661066 22028548 8661066 8661066 22028548 h
    | 4 => lookup8 22061316 11118848 11118848 22061316 11118848 22061316 22061316 11118848 h
    | 5 => lookup8 21831688 23928848 8726536 21831688 8726536 21831688 21831688 23928848 h
    | 6 => lookup8 9807892 23633936 11380736 21340160 11380736 21340160 9807892 23633936 h
    | _ => lookup8 9447700 23666960 2372674 21241922 2372674 21241922 9447700 23666960 h
  | 1 => match l with
    | 0 => lookup8 9480468 23699728 23699728 22192260 23699728 22192260 9480468 23699728 h
    | 1 => lookup8 22151300 23724176 11347968 22151300 11347968 22151300 22151300 23724176 h
    | 2 => lookup8 21864456 23961616 8759304 21864456 8759304 21864456 21864456 23961616 h
    | 3 => lookup8 22028548 8661066 8661066 22028548 8661066 22028548 22028548 8661066 h
    | 4 => lookup8 11118848 22061316 22061316 11118848 22061316 11118848 11118848 22061316 h
    | 5 => lookup8 8726536 21831688 21831688 23928848 21831688 23928848 8726536 21831688 h
    | 6 => lookup8 11380736 21340160 9807892 23633936 9807892 23633936 11380736 21340160 h
    | _ => lookup8 2372674 21241922 9447700 23666960 9447700 23666960 2372674 21241922 h
  | _ => 0


private def q7 (s t l h : ℕ) : ℤ :=
  match s with
  | 0 => q7_0 t l h
  | 1 => q7_1 t l h
  | _ => q7_2 t l h

private def q21 (s t l h : ℕ) : ℤ :=
  match s with
  | 0 => q21_0 t l h
  | 1 => q21_1 t l h
  | _ => q21_2 t l h

private def eval3Step (L R : ℕ → ℕ → ℕ → ℤ) (t x3 y3 code : ℕ) : ℤ :=
  let i3 := code % 32
  let i2L := (code / 32) % 16
  let i2R := (code / 512) % 16
  let i1_0 := (code / 8192) % 8
  let i1_1 := (code / 65536) % 8
  let i1_2 := (code / 524288) % 8
  let i1_3 := (code / 4194304) % 8
  let a3 := x3 / 32; let x2 := x3 % 32
  let c3 := y3 / 32; let y2 := y3 % 32
  let b3 := (1 + t + a3 + c3) % 2
  let a2L := x2 / 16; let x1_0 := x2 % 16
  let c2L := i3 / 16; let y1_0 := i3 % 16
  let b2L := (1 + a3 + a2L + c2L) % 2
  let a2R := i3 / 16; let x1_2 := i3 % 16
  let c2R := y2 / 16; let y1_2 := y2 % 16
  let b2R := (1 + b3 + a2R + c2R) % 2
  let ev1 := fun (A B : ℕ → ℕ → ℕ → ℤ) (u x1 y1 i1 : ℕ) =>
    let a1 := x1 / 8; let l1 := x1 % 8
    let c1 := y1 / 8; let h1 := y1 % 8
    let b1 := (1 + u + a1 + c1) % 2
    ((a1 + b1 : ℕ) : ℤ) + A a1 l1 i1 + B b1 i1 h1
  ((a3 + b3 + a2L + b2L + a2R + b2R : ℕ) : ℤ) +
    ev1 L L a2L x1_0 i2L i1_0 +
    ev1 L L b2L i2L y1_0 i1_1 +
    ev1 L L a2R x1_2 i2R i1_2 +
    ev1 L R b2R i2R y1_2 i1_3

private theorem dyadic_finite_checks_part1 :
    ((List.range 2).all fun t => (List.range 8).all fun l => (List.range 8).all fun h =>
      decide (dyadicMinCost 3 t l h = tblC3 t l h) &&
      decide (q7 0 t l h ≤ 7 * tblC3 t l h - 24) &&
      decide (q21 0 t l h ≤ 21 * tblC3 t l h - 72) &&
      decide ((21 * tblC3 t l h - 72 - q21 0 t l h) % 7 = 0) &&
      decide (8 ≤ 3 * tblC3 t l h + v43 l - v43 h) &&
      decide (eval3Step tblC3 tblC3 t (8 * l) (8 * h) (witA3 t l h) = tblA0 t l h + 27) &&
      decide (eval3Step tblC3 tblC3 t (8 * l) (8 * h + 3) (witE3 t l h) = tblE0 t l h + 25) &&
      decide (eval3Step tblA0 tblA0 t (8 * l) (8 * h) (witA3 t l h) = tblA0 t l h + 3) &&
      decide (eval3Step tblA0 tblE0 t (8 * l) (8 * h + 3) (witE3 t l h) = tblE0 t l h + 2)) = true := by
  decide +kernel

private theorem dyadic_finite_checks_env :
    ((List.range 8).all fun j => decide (lo7 0 j ≤ 0 ∧ 0 ≤ hi7 0 j)) &&
    ((List.range 3).all fun s => (List.range 16).all fun j =>
      decide (lo7 ((s + 1) % 3) (j / 2) ≤ lo7 s (j % 8) + u7 s j ∧
              hi7 s (j % 8) + u7 s j ≤ hi7 ((s + 1) % 3) (j / 2) + (if s = 2 then 7 else 0))) &&
    ((List.range 3).all fun s => (List.range 8).all fun i =>
      decide ((match s with | 0 => (-3 : ℤ) | 1 => -6 | _ => -5) ≤ q7 s 1 i i)) &&
    ((List.range 3).all fun s => (List.range 2).all fun t => (List.range 8).all fun l =>
      (List.range 8).all fun h =>
        decide ((match s with | 0 => (-12 : ℤ) | 1 => -15 | _ => -14) ≤
          q7 s t l h + lo7 s h - hi7 s l)) = true := by
  decide +kernel

private theorem dyadic_q7_step_check :
    ((List.range 3).all fun s => (List.range 2).all fun a => (List.range 2).all fun b =>
      (List.range 2).all fun c => (List.range 8).all fun l => (List.range 8).all fun i =>
      (List.range 8).all fun h =>
        let x := 8 * a + l
        let y := 8 * c + h
        decide (q7 ((s + 1) % 3) ((1 + a + b + c) % 2) (x / 2) (y / 2) ≤
          7 * ((a + b : ℕ) : ℤ) + q7 s a l i + q7 s b i h + u7 s x - u7 s y)) = true := by
  decide +kernel

private theorem dyadic_q21_step_check :
    ((List.range 3).all fun s => (List.range 2).all fun a => (List.range 2).all fun b =>
      (List.range 2).all fun c => (List.range 8).all fun l => (List.range 8).all fun i =>
      (List.range 8).all fun h =>
        let x := 8 * a + l
        let y := 8 * c + h
        let Δ := 21 * ((a + b : ℕ) : ℤ) + q21 s a l i + q21 s b i h + u21 s x - u21 s y -
          q21 ((s + 1) % 3) ((1 + a + b + c) % 2) (x / 2) (y / 2)
        decide (0 ≤ Δ ∧ Δ % 7 = 0)) = true := by
  decide +kernel

/-- Exact sharp 3-layer dyadic constant `4/3` (`3 * C₃(t, l, h) + v(l) - v(h) ≥ 8` for all 128 states,
with equality attained). -/
theorem dyadic_three_layer_sharp :
    (∀ t < 2, ∀ l < 8, ∀ h < 8, 8 ≤ 3 * dyadicMinCost 3 t l h + v43 l - v43 h) ∧
    (∃ t < 2, ∃ l < 8, ∃ h < 8, 3 * dyadicMinCost 3 t l h + v43 l - v43 h = 8) := by
  constructor
  · intro t ht l hl h hh
    have hchk := dyadic_finite_checks_part1
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hc := hchk t ht l hl h hh
    rw [hc.1.1.1.1.1.1.1.1]
    exact hc.1.1.1.1.2
  · have hex : (List.range 2).any (fun t => (List.range 8).any fun l => (List.range 8).any fun h =>
        decide (3 * dyadicMinCost 3 t l h + v43 l - v43 h = 8)) = true := by
      decide +kernel
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at hex
    rcases hex with ⟨t, ht, l, hl, h, hh, heq⟩
    exact ⟨t, ht, l, hl, h, hh, heq⟩

/-- Exact `7 ∣ J_k` divisibility of all `w = 21` base and local transition slacks, proving that
every valid block residual `J_k` is a nonnegative multiple of `7`. -/
theorem dyadic_w21_slack_dvd_seven :
    (∀ t < 2, ∀ l < 8, ∀ h < 8,
      0 ≤ 21 * dyadicMinCost 3 t l h - 72 - q21 0 t l h ∧
      (7 : ℤ) ∣ (21 * dyadicMinCost 3 t l h - 72 - q21 0 t l h)) ∧
    (∀ s < 3, ∀ a < 2, ∀ b < 2, ∀ c < 2, ∀ l < 8, ∀ i < 8, ∀ h < 8,
      let Δ := 21 * ((a + b : ℕ) : ℤ) + q21 s a l i + q21 s b i h +
        u21 s (8 * a + l) - u21 s (8 * c + h) -
        q21 ((s + 1) % 3) ((1 + a + b + c) % 2) ((8 * a + l) / 2) ((8 * c + h) / 2)
      0 ≤ Δ ∧ (7 : ℤ) ∣ Δ) := by
  constructor
  · intro t ht l hl h hh
    have hchk := dyadic_finite_checks_part1
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hc := hchk t ht l hl h hh
    rw [hc.1.1.1.1.1.1.1.1]
    exact ⟨by linarith [hc.1.1.1.1.1.1.2], Int.dvd_of_emod_eq_zero hc.1.1.1.1.1.2⟩
  · intro s hs a ha b hb c hc l hl i hi h hh
    have hstep := dyadic_q21_step_check
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hstep
    obtain ⟨h0, hmod⟩ := hstep s hs a ha b hb c hc l hl i hi h hh
    exact ⟨h0, Int.dvd_of_emod_eq_zero hmod⟩

/-- Cumulative endpoint potential `Φ_k(x)` for `w = 7` starting from `k = 3`. -/
def phi7 : ℕ → ℕ → ℤ
  | 0, _ | 1, _ | 2, _ | 3, _ => 0
  | k + 4, x => phi7 (k + 3) (x % 2 ^ (k + 3)) + u7 (k % 3) (x / 2 ^ k)

private theorem phi7_bounds (m : ℕ) :
    ∀ x < 2 ^ (m + 3),
      lo7 (m % 3) (x / 2 ^ m) ≤ phi7 (m + 3) x ∧
      phi7 (m + 3) x ≤ hi7 (m % 3) (x / 2 ^ m) + 7 * ((m / 3 : ℕ) : ℤ) := by
  have henv := dyadic_finite_checks_env
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at henv
  obtain ⟨⟨⟨hinit, hstep⟩, _⟩, _⟩ := henv
  induction m with
  | zero =>
    intro x hx
    simp only [Nat.zero_mod, pow_zero, Nat.div_one, phi7, Nat.zero_div, Nat.cast_zero,
      mul_zero, add_zero]
    exact hinit x (by simpa using hx)
  | succ k ih =>
    intro x hx
    have hlt_rem : x % 2 ^ (k + 3) < 2 ^ (k + 3) := Nat.mod_lt x (by positivity)
    obtain ⟨hlo_prev, hhi_prev⟩ := ih (x % 2 ^ (k + 3)) hlt_rem
    have hj_lt : x / 2 ^ k < 16 := by
      have : 2 ^ (k + 1 + 3) = 16 * 2 ^ k := by ring
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      omega
    have hj_mod : (x / 2 ^ k) % 8 = (x % 2 ^ (k + 3)) / 2 ^ k := by
      have h1 : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
      rw [h1, Nat.mod_mul_left_div_self]
    have hj_div : (x / 2 ^ k) / 2 = x / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    have hphase : (k + 1) % 3 = (k % 3 + 1) % 3 := by omega
    obtain ⟨hlo_s, hhi_s⟩ := hstep (k % 3) (Nat.mod_lt k (by decide)) (x / 2 ^ k) hj_lt
    rw [hj_div, hj_mod, ← hphase] at hlo_s hhi_s
    rw [show k + 1 + 3 = k + 4 by omega, phi7]
    constructor
    · linarith
    · by_cases h2 : k % 3 = 2
      · have hhi_s' : hi7 (k % 3) (x % 2 ^ (k + 3) / 2 ^ k) + u7 (k % 3) (x / 2 ^ k) ≤
            hi7 ((k + 1) % 3) (x / 2 ^ (k + 1)) + 7 := by
          simpa [h2] using hhi_s
        have hdiv3z : (((k + 1) / 3 : ℕ) : ℤ) = ((k / 3 : ℕ) : ℤ) + 1 := by
          exact_mod_cast (by omega : (k + 1) / 3 = k / 3 + 1)
        linarith
      · have hhi_s' : hi7 (k % 3) (x % 2 ^ (k + 3) / 2 ^ k) + u7 (k % 3) (x / 2 ^ k) ≤
            hi7 ((k + 1) % 3) (x / 2 ^ (k + 1)) := by
          simpa [h2] using hhi_s
        have hdiv3z : (((k + 1) / 3 : ℕ) : ℤ) = ((k / 3 : ℕ) : ℤ) := by
          exact_mod_cast (by omega : (k + 1) / 3 = k / 3)
        linarith

private theorem dyadic_potential_lower (m : ℕ) :
    ∀ t < 2, ∀ x < 2 ^ (m + 3), ∀ y < 2 ^ (m + 3),
      q7 (m % 3) t (x / 2 ^ m) (y / 2 ^ m) ≤
        7 * dyadicMinCost (m + 3) t x y - 3 * (2 : ℤ) ^ (m + 3) +
          phi7 (m + 3) x - phi7 (m + 3) y := by
  have hp1 := dyadic_finite_checks_part1
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hp1
  have hst := dyadic_q7_step_check
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hst
  induction m with
  | zero =>
    intro t ht x hx y hy
    simp only [Nat.zero_mod, pow_zero, Nat.div_one, phi7, add_zero, sub_zero]
    have hx8 : x < 8 := by simpa using hx
    have hy8 : y < 8 := by simpa using hy
    have hc := hp1 t ht x hx8 y hy8
    rw [hc.1.1.1.1.1.1.1.1]
    have hq := hc.1.1.1.1.1.1.1.2
    norm_num at *
    linarith
  | succ k ih =>
    intro t ht x hx y hy
    obtain ⟨i, hi, heq⟩ := exists_dyadicMinCost_succ_eq (k + 3) t x y
    set n := 2 ^ (k + 3)
    set a := x / n
    set l := x % n
    set c := y / n
    set h := y % n
    set b := (1 + t + a + c) % 2
    have ha : a < 2 := by
      have : 2 ^ (k + 1 + 3) = 2 * n := by dsimp [n]; ring
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
    have hc : c < 2 := by
      have : 2 ^ (k + 1 + 3) = 2 * n := by dsimp [n]; ring
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
    have hb : b < 2 := Nat.mod_lt _ (by decide)
    have hl : l < n := Nat.mod_lt _ (by positivity)
    have hh : h < n := Nat.mod_lt _ (by positivity)
    have ihL := ih a ha l hl i hi
    have ihR := ih b hb i hi h hh
    have hl3 : l / 2 ^ k < 8 := by
      have : n = 8 * 2 ^ k := by dsimp [n]; ring
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
    have hi3 : i / 2 ^ k < 8 := by
      have : n = 8 * 2 ^ k := by dsimp [n]; ring
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
    have hh3 : h / 2 ^ k < 8 := by
      have : n = 8 * 2 ^ k := by dsimp [n]; ring
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
    have htop4_x : x / 2 ^ k = 8 * a + l / 2 ^ k := by
      have hdiv : x = n * a + l := by
        have := Nat.div_add_mod x n; dsimp [a, l]; omega
      have hn8 : n = 8 * 2 ^ k := by dsimp [n]; ring
      have hrewrite : x = 2 ^ k * (8 * a) + l := by rw [hdiv, hn8]; ring
      rw [hrewrite, Nat.mul_add_div (by positivity)]
    have htop4_y : y / 2 ^ k = 8 * c + h / 2 ^ k := by
      have hdiv : y = n * c + h := by
        have := Nat.div_add_mod y n; dsimp [c, h]; omega
      have hn8 : n = 8 * 2 ^ k := by dsimp [n]; ring
      have hrewrite : y = 2 ^ k * (8 * c) + h := by rw [hdiv, hn8]; ring
      rw [hrewrite, Nat.mul_add_div (by positivity)]
    have htop3_x : (8 * a + l / 2 ^ k) / 2 = x / 2 ^ (k + 1) := by
      rw [← htop4_x, Nat.div_div_eq_div_mul, pow_succ]
    have htop3_y : (8 * c + h / 2 ^ k) / 2 = y / 2 ^ (k + 1) := by
      rw [← htop4_y, Nat.div_div_eq_div_mul, pow_succ]
    have ht_eq : (1 + a + b + c) % 2 = t := by dsimp [b]; omega
    have hphase : (k % 3 + 1) % 3 = (k + 1) % 3 := by omega
    have hstep := hst (k % 3) (Nat.mod_lt k (by decide)) a ha b hb c hc
      (l / 2 ^ k) hl3 (i / 2 ^ k) hi3 (h / 2 ^ k) hh3
    rw [hphase, ht_eq, htop3_x, htop3_y, ← htop4_x, ← htop4_y] at hstep
    have hpow : (2 : ℤ) ^ (k + 4) = 2 * (2 : ℤ) ^ (k + 3) := by ring
    change q7 ((k + 1) % 3) t (x / 2 ^ (k + 1)) (y / 2 ^ (k + 1)) ≤
      7 * dyadicMinCost (k + 4) t x y - 3 * (2 : ℤ) ^ (k + 4) +
        (phi7 (k + 3) l + u7 (k % 3) (x / 2 ^ k)) -
        (phi7 (k + 3) h + u7 (k % 3) (y / 2 ^ k))
    rw [heq, hpow]
    linarith

private theorem two_pow_mod_seven (r : ℕ) :
    (2 ^ r) % 7 = match r % 3 with | 0 => 1 | 1 => 2 | _ => 4 := by
  induction r with
  | zero => decide
  | succ r ihr =>
    rw [pow_succ, Nat.mul_mod, ihr]
    have : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases this with hr | hr | hr <;> simp [hr, show (r + 1) % 3 = (r % 3 + 1) % 3 by omega]

private theorem dyadic_diag_lower_ge3 (k : ℕ) (hk : 3 ≤ k) (i : ℕ) (hi : i < 2 ^ k) :
    (((3 * 2 ^ k - 3) / 7 : ℕ) : ℤ) ≤ dyadicMinCost k 1 i i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm] at hi ⊢
  have hpot := dyadic_potential_lower m 1 (by decide) i hi i hi
  have henv := dyadic_finite_checks_env
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at henv
  obtain ⟨⟨_, hdiag⟩, _⟩ := henv
  have hi3 : i / 2 ^ m < 8 := by
    have : 2 ^ (m + 3) = 8 * 2 ^ m := by ring
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
  have hq := hdiag (m % 3) (Nat.mod_lt m (by decide)) (i / 2 ^ m) hi3
  have h7 : (match m % 3 with | 0 => (-3 : ℤ) | 1 => -6 | _ => -5) ≤
      7 * dyadicMinCost (m + 3) 1 i i - 3 * (2 : ℤ) ^ (m + 3) := by linarith
  have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  have h2m := two_pow_mod_seven (m + 3)
  have h2pos : 1 ≤ 2 ^ (m + 3) := Nat.one_le_pow _ _ (by decide)
  rcases hm3 with hr | hr | hr
  · have hm3' : (m + 3) % 3 = 0 := by omega
    simp only [hm3'] at h2m; simp only [hr] at h7
    have hcast : (7 : ℤ) * (((3 * 2 ^ (m + 3) - 3) / 7 : ℕ) : ℤ) + 3 = 3 * (2 : ℤ) ^ (m + 3) := by
      exact_mod_cast (by omega : 7 * ((3 * 2 ^ (m + 3) - 3) / 7) + 3 = 3 * 2 ^ (m + 3))
    omega
  · have hm3' : (m + 3) % 3 = 1 := by omega
    simp only [hm3'] at h2m; simp only [hr] at h7
    have hcast : (7 : ℤ) * (((3 * 2 ^ (m + 3) - 3) / 7 : ℕ) : ℤ) + 6 = 3 * (2 : ℤ) ^ (m + 3) := by
      exact_mod_cast (by omega : 7 * ((3 * 2 ^ (m + 3) - 3) / 7) + 6 = 3 * 2 ^ (m + 3))
    omega
  · have hm3' : (m + 3) % 3 = 2 := by omega
    simp only [hm3'] at h2m; simp only [hr] at h7
    have hcast : (7 : ℤ) * (((3 * 2 ^ (m + 3) - 3) / 7 : ℕ) : ℤ) + 5 = 3 * (2 : ℤ) ^ (m + 3) := by
      exact_mod_cast (by omega : 7 * ((3 * 2 ^ (m + 3) - 3) / 7) + 5 = 3 * 2 ^ (m + 3))
    omega

private theorem dyadic_global_lower_ge3 (k : ℕ) (hk : 3 ≤ k)
    (t : ℕ) (ht : t < 2) (x : ℕ) (hx : x < 2 ^ k) (y : ℕ) (hy : y < 2 ^ k) :
    (((3 * 2 ^ k - 3) / 7 : ℕ) : ℤ) - ((k / 3 : ℕ) : ℤ) ≤ dyadicMinCost k t x y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm] at hx hy ⊢
  have hpot := dyadic_potential_lower m t ht x hx y hy
  obtain ⟨_, hhi_x⟩ := phi7_bounds m x hx
  obtain ⟨hlo_y, _⟩ := phi7_bounds m y hy
  have henv := dyadic_finite_checks_env
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at henv
  obtain ⟨_, hglob⟩ := henv
  have hx3 : x / 2 ^ m < 8 := by
    have : 2 ^ (m + 3) = 8 * 2 ^ m := by ring
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
  have hy3 : y / 2 ^ m < 8 := by
    have : 2 ^ (m + 3) = 8 * 2 ^ m := by ring
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
  have hq := hglob (m % 3) (Nat.mod_lt m (by decide)) t ht (x / 2 ^ m) hx3 (y / 2 ^ m) hy3
  have hkdiv : (((m + 3) / 3 : ℕ) : ℤ) = ((m / 3 : ℕ) : ℤ) + 1 := by
    exact_mod_cast (by omega : (m + 3) / 3 = m / 3 + 1)
  have h7 : (match m % 3 with | 0 => (-12 : ℤ) | 1 => -15 | _ => -14) - 7 * ((m / 3 : ℕ) : ℤ) ≤
      7 * dyadicMinCost (m + 3) t x y - 3 * (2 : ℤ) ^ (m + 3) := by linarith
  have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  have h2m := two_pow_mod_seven (m + 3)
  have h2pos : 1 ≤ 2 ^ (m + 3) := Nat.one_le_pow _ _ (by decide)
  rcases hm3 with hr | hr | hr
  · have hm3' : (m + 3) % 3 = 0 := by omega
    simp only [hm3'] at h2m; simp only [hr] at h7
    have hcast : (7 : ℤ) * (((3 * 2 ^ (m + 3) - 3) / 7 : ℕ) : ℤ) + 3 = 3 * (2 : ℤ) ^ (m + 3) := by
      exact_mod_cast (by omega : 7 * ((3 * 2 ^ (m + 3) - 3) / 7) + 3 = 3 * 2 ^ (m + 3))
    omega
  · have hm3' : (m + 3) % 3 = 1 := by omega
    simp only [hm3'] at h2m; simp only [hr] at h7
    have hcast : (7 : ℤ) * (((3 * 2 ^ (m + 3) - 3) / 7 : ℕ) : ℤ) + 6 = 3 * (2 : ℤ) ^ (m + 3) := by
      exact_mod_cast (by omega : 7 * ((3 * 2 ^ (m + 3) - 3) / 7) + 6 = 3 * 2 ^ (m + 3))
    omega
  · have hm3' : (m + 3) % 3 = 2 := by omega
    simp only [hm3'] at h2m; simp only [hr] at h7
    have hcast : (7 : ℤ) * (((3 * 2 ^ (m + 3) - 3) / 7 : ℕ) : ℤ) + 5 = 3 * (2 : ℤ) ^ (m + 3) := by
      exact_mod_cast (by omega : 7 * ((3 * 2 ^ (m + 3) - 3) / 7) + 5 = 3 * 2 ^ (m + 3))
    omega

/-- Geometric base-8 offset `W_m = (3 * 8^m - 3) / 7` for the exact matching upper bound. -/
private def baseW (m : ℕ) : ℕ := (3 * 8 ^ m - 3) / 7

private theorem seven_dvd_three_eight_sub (r : ℕ) : 7 ∣ (3 * 8 ^ r - 3) := by
  induction r with
  | zero => decide
  | succ r ih =>
    have h1 : 1 ≤ 8 ^ r := Nat.one_le_pow _ _ (by decide)
    have heq : 3 * 8 ^ (r + 1) - 3 = 8 * (3 * 8 ^ r - 3) + 21 := by
      rw [pow_succ]; omega
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right ih 8) (by decide)

private theorem baseW_succ (m : ℕ) : baseW (m + 1) = 8 * baseW m + 3 ∧ baseW (m + 1) = 3 * 8 ^ m + baseW m := by
  have h0 := Nat.mul_div_cancel' (seven_dvd_three_eight_sub m)
  have h1 := Nat.mul_div_cancel' (seven_dvd_three_eight_sub (m + 1))
  have hpow : 8 ^ (m + 1) = 8 * 8 ^ m := by ring
  have hle : 1 ≤ 8 ^ m := Nat.one_le_pow _ _ (by decide)
  unfold baseW
  omega

private theorem baseW_lt (m : ℕ) : baseW m < 8 ^ m := by
  unfold baseW
  have : 1 ≤ 8 ^ m := Nat.one_le_pow _ _ (by decide)
  omega

private theorem scale_div_mod {S k q δ : ℕ} (hS : 0 < S) (hk : 0 < k) (hδ : δ < S) :
    (S * q + δ) / (k * S) = q / k ∧ (S * q + δ) % (k * S) = S * (q % k) + δ := by
  have hdecomp : S * q + δ = (k * S) * (q / k) + (S * (q % k) + δ) := by
    have := Nat.div_add_mod q k
    nlinarith
  have hrem : S * (q % k) + δ < k * S := by
    have hlt : q % k + 1 ≤ k := Nat.mod_lt q hk
    nlinarith
  constructor
  · rw [hdecomp, Nat.mul_add_div (Nat.mul_pos hk hS), Nat.div_eq_of_lt hrem, add_zero]
  · rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]

private theorem dyadicMinCost_step1_scaled {d t x1 y1 i1 δ : ℕ}
    {L R : ℕ → ℕ → ℕ → ℤ} {offL offR : ℤ}
    (hd : 3 ≤ d) (hδ : δ < 2 ^ (d - 3)) (hi1 : i1 < 8)
    (hL : ∀ a < 2, ∀ l < 8, ∀ h < 8, dyadicMinCost d a (2 ^ (d - 3) * l) (2 ^ (d - 3) * h) ≤ L a l h + offL)
    (hR : ∀ a < 2, ∀ l < 8, ∀ h < 8, dyadicMinCost d a (2 ^ (d - 3) * l) (2 ^ (d - 3) * h + δ) ≤ R a l h + offR)
    (hx1 : x1 < 16) (_hy1 : y1 < 16) :
    dyadicMinCost (d + 1) t (2 ^ (d - 3) * x1) (2 ^ (d - 3) * y1 + δ) ≤
      (((x1 / 8 + (1 + t + x1 / 8 + y1 / 8) % 2 : ℕ) : ℤ) +
        L (x1 / 8) (x1 % 8) i1 + R ((1 + t + x1 / 8 + y1 / 8) % 2) i1 (y1 % 8)) + offL + offR := by
  set S := 2 ^ (d - 3)
  have hS : 0 < S := by positivity
  have h2d : 2 ^ d = 8 * S := by
    dsimp [S]
    have : d = d - 3 + 3 := by omega
    conv_lhs => rw [this]
    ring
  have hi_lt : S * i1 < 2 ^ d := by rw [h2d]; nlinarith
  have hx := scale_div_mod (q := x1) (δ := 0) hS (by decide : 0 < 8) hS
  have hy := scale_div_mod (q := y1) (δ := δ) hS (by decide : 0 < 8) hδ
  simp only [add_zero] at hx
  have hstep := dyadicMinCost_succ_le (k := d) (t := t) (x := S * x1) (y := S * y1 + δ) hi_lt
  rw [h2d, hx.1, hx.2, hy.1, hy.2] at hstep
  have h1 := hL (x1 / 8) (by omega) (x1 % 8) (Nat.mod_lt _ (by decide)) i1 hi1
  have h2 := hR ((1 + t + x1 / 8 + y1 / 8) % 2) (Nat.mod_lt _ (by decide)) i1 hi1 (y1 % 8) (Nat.mod_lt _ (by decide))
  linarith

private theorem dyadicMinCost_step2_scaled {d t x2 y2 i2 iL iR δ : ℕ}
    {L R : ℕ → ℕ → ℕ → ℤ} {offL offR : ℤ}
    (hd : 3 ≤ d) (hδ : δ < 2 ^ (d - 3)) (hi2 : i2 < 16) (hiL : iL < 8) (hiR : iR < 8)
    (hL : ∀ a < 2, ∀ l < 8, ∀ h < 8, dyadicMinCost d a (2 ^ (d - 3) * l) (2 ^ (d - 3) * h) ≤ L a l h + offL)
    (hR : ∀ a < 2, ∀ l < 8, ∀ h < 8, dyadicMinCost d a (2 ^ (d - 3) * l) (2 ^ (d - 3) * h + δ) ≤ R a l h + offR)
    (_hx2 : x2 < 32) (_hy2 : y2 < 32) :
    let a2 := x2 / 16; let x1L := x2 % 16
    let c2 := y2 / 16; let y1R := y2 % 16
    let b2 := (1 + t + a2 + c2) % 2
    dyadicMinCost (d + 2) t (2 ^ (d - 3) * x2) (2 ^ (d - 3) * y2 + δ) ≤
      ((a2 + b2 : ℕ) : ℤ) +
      (((x1L / 8 + (1 + a2 + x1L / 8 + i2 / 8) % 2 : ℕ) : ℤ) +
        L (x1L / 8) (x1L % 8) iL + L ((1 + a2 + x1L / 8 + i2 / 8) % 2) iL (i2 % 8)) +
      (((i2 / 8 + (1 + b2 + i2 / 8 + y1R / 8) % 2 : ℕ) : ℤ) +
        L (i2 / 8) (i2 % 8) iR + R ((1 + b2 + i2 / 8 + y1R / 8) % 2) iR (y1R % 8)) +
      3 * offL + offR := by
  set S := 2 ^ (d - 3)
  have hS : 0 < S := by positivity
  have h2d1 : 2 ^ (d + 1) = 16 * S := by
    dsimp [S]
    have : d + 1 = d - 3 + 4 := by omega
    conv_lhs => rw [this]
    ring
  have hi_lt : S * i2 < 2 ^ (d + 1) := by rw [h2d1]; nlinarith
  have hx := scale_div_mod (q := x2) (δ := 0) hS (by decide : 0 < 16) hS
  have hy := scale_div_mod (q := y2) (δ := δ) hS (by decide : 0 < 16) hδ
  simp only [add_zero] at hx
  have hstep := dyadicMinCost_succ_le (k := d + 1) (t := t) (x := S * x2) (y := S * y2 + δ) hi_lt
  rw [h2d1, hx.1, hx.2, hy.1, hy.2] at hstep
  have hleft := dyadicMinCost_step1_scaled (d := d) (t := x2 / 16) (x1 := x2 % 16) (y1 := i2)
    (i1 := iL) (δ := 0) (L := L) (R := L) (offL := offL) (offR := offL)
    hd hS hiL hL (by simpa using hL) (Nat.mod_lt _ (by decide)) hi2
  simp only [add_zero] at hleft
  have hright := dyadicMinCost_step1_scaled (d := d) (t := (1 + t + x2 / 16 + y2 / 16) % 2)
    (x1 := i2) (y1 := y2 % 16) (i1 := iR) (δ := δ) (L := L) (R := R) (offL := offL) (offR := offR)
    hd hδ hiR hL hR hi2 (Nat.mod_lt _ (by decide))
  dsimp only
  linarith

private theorem dyadicMinCost_step3_scaled {d t x3 y3 code δ : ℕ}
    {L R : ℕ → ℕ → ℕ → ℤ} {offL offR : ℤ}
    (hd : 3 ≤ d) (hδ : δ < 2 ^ (d - 3)) (_hx3 : x3 < 64) (_hy3 : y3 < 64)
    (hL : ∀ a < 2, ∀ l < 8, ∀ h < 8, dyadicMinCost d a (2 ^ (d - 3) * l) (2 ^ (d - 3) * h) ≤ L a l h + offL)
    (hR : ∀ a < 2, ∀ l < 8, ∀ h < 8, dyadicMinCost d a (2 ^ (d - 3) * l) (2 ^ (d - 3) * h + δ) ≤ R a l h + offR) :
    dyadicMinCost (d + 3) t (2 ^ (d - 3) * x3) (2 ^ (d - 3) * y3 + δ) ≤
      eval3Step L R t x3 y3 code + 7 * offL + offR := by
  set S := 2 ^ (d - 3)
  have hS : 0 < S := by positivity
  have h2d2 : 2 ^ (d + 2) = 32 * S := by
    dsimp [S]
    have : d + 2 = d - 3 + 5 := by omega
    conv_lhs => rw [this]
    ring
  set i3 := code % 32
  have hi3 : i3 < 32 := Nat.mod_lt _ (by decide)
  have hi_lt : S * i3 < 2 ^ (d + 2) := by rw [h2d2]; nlinarith
  have hx := scale_div_mod (q := x3) (δ := 0) hS (by decide : 0 < 32) hS
  have hy := scale_div_mod (q := y3) (δ := δ) hS (by decide : 0 < 32) hδ
  simp only [add_zero] at hx
  have hstep := dyadicMinCost_succ_le (k := d + 2) (t := t) (x := S * x3) (y := S * y3 + δ) hi_lt
  rw [h2d2, hx.1, hx.2, hy.1, hy.2] at hstep
  have hleft := dyadicMinCost_step2_scaled (d := d) (t := x3 / 32) (x2 := x3 % 32) (y2 := i3)
    (i2 := (code / 32) % 16) (iL := (code / 8192) % 8) (iR := (code / 65536) % 8) (δ := 0)
    (L := L) (R := L) (offL := offL) (offR := offL)
    hd hS (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    hL (by simpa using hL) (Nat.mod_lt _ (by decide)) hi3
  simp only [add_zero] at hleft
  have hright := dyadicMinCost_step2_scaled (d := d) (t := (1 + t + x3 / 32 + y3 / 32) % 2)
    (x2 := i3) (y2 := y3 % 32)
    (i2 := (code / 512) % 16) (iL := (code / 524288) % 8) (iR := (code / 4194304) % 8) (δ := δ)
    (L := L) (R := R) (offL := offL) (offR := offR)
    hd hδ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    hL hR hi3 (Nat.mod_lt _ (by decide))
  unfold eval3Step
  dsimp only [i3] at hstep hleft hright ⊢
  have hadd :
      (((x3 / 32 + (1 + t + x3 / 32 + y3 / 32) % 2 + x3 % 32 / 16 +
          (1 + x3 / 32 + x3 % 32 / 16 + code % 32 / 16) % 2 + code % 32 / 16 +
          (1 + (1 + t + x3 / 32 + y3 / 32) % 2 + code % 32 / 16 + y3 % 32 / 16) % 2 : ℕ) : ℤ)) =
      ((x3 / 32 + (1 + t + x3 / 32 + y3 / 32) % 2 : ℕ) : ℤ) +
      ((x3 % 32 / 16 + (1 + x3 / 32 + x3 % 32 / 16 + code % 32 / 16) % 2 : ℕ) : ℤ) +
      ((code % 32 / 16 + (1 + (1 + t + x3 / 32 + y3 / 32) % 2 + code % 32 / 16 + y3 % 32 / 16) % 2 : ℕ) : ℤ) := by
    simp only [Nat.cast_add]; ring
  linarith

private theorem dyadic_AE_upper (m : ℕ) :
    (∀ t < 2, ∀ l < 8, ∀ h < 8,
      dyadicMinCost (3 * (m + 2)) t (8 ^ (m + 1) * l) (8 ^ (m + 1) * h) ≤
        tblA0 t l h + (baseW (m + 2) : ℤ)) ∧
    (∀ t < 2, ∀ l < 8, ∀ h < 8,
      dyadicMinCost (3 * (m + 2)) t (8 ^ (m + 1) * l) (8 ^ (m + 1) * h + baseW (m + 1)) ≤
        tblE0 t l h + (baseW (m + 2) : ℤ) - ((m + 2 : ℕ) : ℤ)) := by
  have hp1 := dyadic_finite_checks_part1
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hp1
  induction m with
  | zero =>
    have hC3 : ∀ a < 2, ∀ l < 8, ∀ h < 8,
        dyadicMinCost 3 a (2 ^ (3 - 3) * l) (2 ^ (3 - 3) * h) ≤ tblC3 a l h + 0 := by
      intro a ha l hl h hh
      simp only [Nat.sub_self, pow_zero, one_mul, add_zero]
      rw [(hp1 a ha l hl h hh).1.1.1.1.1.1.1.1]
    constructor
    · intro t ht l hl h hh
      have h3 := dyadicMinCost_step3_scaled (d := 3) (t := t) (x3 := 8 * l) (y3 := 8 * h)
        (code := witA3 t l h) (δ := 0) (L := tblC3) (R := tblC3) (offL := 0) (offR := 0)
        (by decide) (by decide) (by omega) (by omega) hC3 (by simpa using hC3)
      have hev := (hp1 t ht l hl h hh).1.1.1.2
      have hW2 : baseW 2 = 27 := by decide
      simpa [hW2, hev] using h3
    · intro t ht l hl h hh
      have h3 := dyadicMinCost_step3_scaled (d := 3) (t := t) (x3 := 8 * l) (y3 := 8 * h + 3)
        (code := witE3 t l h) (δ := 0) (L := tblC3) (R := tblC3) (offL := 0) (offR := 0)
        (by decide) (by decide) (by omega) (by omega) hC3 (by simpa using hC3)
      have hev := (hp1 t ht l hl h hh).1.1.2
      have hW1 : baseW 1 = 3 := by decide
      have hW2 : baseW 2 = 27 := by decide
      simp only [Nat.sub_self, pow_zero, one_mul, add_zero, mul_zero, hev] at h3
      rw [show 3 * (0 + 2) = 6 by decide, pow_one, hW1, hW2]
      push_cast; linarith
  | succ k ih =>
    obtain ⟨ihA, ihE⟩ := ih
    set d := 3 * (k + 2)
    have hd3 : 3 ≤ d := by dsimp [d]; omega
    have hS : 2 ^ (d - 3) = 8 ^ (k + 1) := by
      dsimp [d]
      have : 3 * (k + 2) - 3 = 3 * (k + 1) := by omega
      rw [this, pow_mul]; norm_num
    have hL : ∀ a < 2, ∀ l < 8, ∀ h < 8,
        dyadicMinCost d a (2 ^ (d - 3) * l) (2 ^ (d - 3) * h) ≤ tblA0 a l h + (baseW (k + 2) : ℤ) := by
      rw [hS]; exact ihA
    have hR : ∀ a < 2, ∀ l < 8, ∀ h < 8,
        dyadicMinCost d a (2 ^ (d - 3) * l) (2 ^ (d - 3) * h + baseW (k + 1)) ≤
          tblE0 a l h + ((baseW (k + 2) : ℤ) - ((k + 2 : ℕ) : ℤ)) := by
      rw [hS]
      intro a ha l hl h hh
      linarith [ihE a ha l hl h hh]
    have hW_step1 := (baseW_succ (k + 1)).2
    have hW_step2 := (baseW_succ (k + 2)).1
    have hδ_lt : baseW (k + 1) < 2 ^ (d - 3) := by rw [hS]; exact baseW_lt (k + 1)
    constructor
    · intro t ht l hl h hh
      have h3 := dyadicMinCost_step3_scaled (d := d) (t := t) (x3 := 8 * l) (y3 := 8 * h)
        (code := witA3 t l h) (δ := 0) (L := tblA0) (R := tblA0)
        (offL := (baseW (k + 2) : ℤ)) (offR := (baseW (k + 2) : ℤ))
        hd3 (by positivity) (by omega) (by omega) hL (by simpa using hL)
      have hev := (hp1 t ht l hl h hh).1.2
      rw [hS] at h3
      have hx_eq : 8 ^ (k + 1) * (8 * l) = 8 ^ (k + 2) * l := by ring
      have hy_eq : 8 ^ (k + 1) * (8 * h) + 0 = 8 ^ (k + 2) * h := by ring
      rw [show d + 3 = 3 * (k + 1 + 2) by dsimp [d]; omega, hx_eq, hy_eq, hev] at h3
      have hW_cast : (baseW (k + 3) : ℤ) = 8 * (baseW (k + 2) : ℤ) + 3 := by exact_mod_cast hW_step2
      linarith
    · intro t ht l hl h hh
      have h3 := dyadicMinCost_step3_scaled (d := d) (t := t) (x3 := 8 * l) (y3 := 8 * h + 3)
        (code := witE3 t l h) (δ := baseW (k + 1)) (L := tblA0) (R := tblE0)
        (offL := (baseW (k + 2) : ℤ)) (offR := (baseW (k + 2) : ℤ) - ((k + 2 : ℕ) : ℤ))
        hd3 hδ_lt (by omega) (by omega) hL hR
      have hev := (hp1 t ht l hl h hh).2
      rw [hS] at h3
      have hx_eq : 8 ^ (k + 1) * (8 * l) = 8 ^ (k + 2) * l := by ring
      have hy_eq : 8 ^ (k + 1) * (8 * h + 3) + baseW (k + 1) = 8 ^ (k + 2) * h + baseW (k + 2) := by
        calc
          8 ^ (k + 1) * (8 * h + 3) + baseW (k + 1)
              = 8 ^ (k + 2) * h + (3 * 8 ^ (k + 1) + baseW (k + 1)) := by ring
          _ = 8 ^ (k + 2) * h + baseW (k + 2) := by rw [← hW_step1]
      rw [show d + 3 = 3 * (k + 1 + 2) by dsimp [d]; omega, hx_eq, hy_eq, hev] at h3
      have hW_cast : (baseW (k + 3) : ℤ) = 8 * (baseW (k + 2) : ℤ) + 3 := by exact_mod_cast hW_step2
      push_cast at h3 ⊢
      linarith

private theorem dyadic_small_depths :
    (dyadicMinCost 1 1 0 0 = 0 ∧ (∀ i < 2, 0 ≤ dyadicMinCost 1 1 i i) ∧
     (∀ t < 2, ∀ x < 2, ∀ y < 2, 0 ≤ dyadicMinCost 1 t x y)) ∧
    (dyadicMinCost 2 1 0 0 = 1 ∧ (∀ i < 4, 1 ≤ dyadicMinCost 2 1 i i) ∧
     (∀ t < 2, ∀ x < 4, ∀ y < 4, 1 ≤ dyadicMinCost 2 t x y)) ∧
    (dyadicMinCost 3 1 0 0 = 3 ∧ dyadicMinCost 3 0 0 5 = 2) ∧
    (tblC3 0 0 5 + tblC3 0 5 0 = 6 ∧ tblC3 0 0 5 + tblC3 0 5 3 = 5) ∧
    (tblC3 1 0 1 + tblC3 0 1 0 = 6 ∧ tblC3 1 0 0 + tblC3 0 0 5 = 5) ∧
    (tblA0 1 0 0 = 0 ∧ tblA0 0 0 5 + tblA0 0 5 0 = 0 ∧
     tblE0 1 0 1 = 0 ∧ tblA0 0 0 5 + tblE0 0 5 3 = 0 ∧
     tblA0 1 0 1 + tblA0 0 1 0 = 0 ∧ tblA0 1 0 0 + tblE0 0 0 5 = 0) := by
  have h12 :
      ((List.range 2).all fun i => decide (0 ≤ dyadicMinCost 1 1 i i)) &&
      ((List.range 2).all fun t => (List.range 2).all fun x => (List.range 2).all fun y =>
        decide (0 ≤ dyadicMinCost 1 t x y)) &&
      ((List.range 4).all fun i => decide (1 ≤ dyadicMinCost 2 1 i i)) &&
      ((List.range 2).all fun t => (List.range 4).all fun x => (List.range 4).all fun y =>
        decide (1 ≤ dyadicMinCost 2 t x y)) &&
      decide (dyadicMinCost 1 1 0 0 = 0 ∧ dyadicMinCost 2 1 0 0 = 1 ∧
        dyadicMinCost 3 1 0 0 = 3 ∧ dyadicMinCost 3 0 0 5 = 2 ∧
        tblC3 0 0 5 + tblC3 0 5 0 = 6 ∧ tblC3 0 0 5 + tblC3 0 5 3 = 5 ∧
        tblC3 1 0 1 + tblC3 0 1 0 = 6 ∧ tblC3 1 0 0 + tblC3 0 0 5 = 5 ∧
        tblA0 1 0 0 = 0 ∧ tblA0 0 0 5 + tblA0 0 5 0 = 0 ∧
        tblE0 1 0 1 = 0 ∧ tblA0 0 0 5 + tblE0 0 5 3 = 0 ∧
        tblA0 1 0 1 + tblA0 0 1 0 = 0 ∧ tblA0 1 0 0 + tblE0 0 0 5 = 0) = true := by
    decide +kernel
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h12
  obtain ⟨⟨⟨⟨h1d, h1g⟩, h2d⟩, h2g⟩, hrest⟩ := h12
  refine ⟨⟨hrest.1, h1d, h1g⟩, ⟨hrest.2.1, h2d, h2g⟩,
    ⟨hrest.2.2.1, hrest.2.2.2.1⟩, ⟨hrest.2.2.2.2.1, hrest.2.2.2.2.2.1⟩,
    ⟨hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1⟩,
    ⟨hrest.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.1,
     hrest.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.1,
     hrest.2.2.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-- Exact all-depth diagonal minimum formula: for every `k ≥ 1`,
`C_k(1, 0, 0) = min_i C_k(1, i, i) = ⌊(3 * 2^k - 3) / 7⌋`. -/
theorem dyadic_diag_exact (k : ℕ) (hk : 1 ≤ k) :
    dyadicMinCost k 1 0 0 = (((3 * 2 ^ k - 3) / 7 : ℕ) : ℤ) ∧
    ∀ i < 2 ^ k, dyadicMinCost k 1 0 0 ≤ dyadicMinCost k 1 i i := by
  have hsmall := dyadic_small_depths
  have hlo : ∀ i < 2 ^ k, (((3 * 2 ^ k - 3) / 7 : ℕ) : ℤ) ≤ dyadicMinCost k 1 i i := by
    intro i hi
    by_cases hk3 : 3 ≤ k
    · exact dyadic_diag_lower_ge3 k hk3 i hi
    · interval_cases k
      · simpa using hsmall.1.2.1 i hi
      · simpa using hsmall.2.1.2.1 i hi
  suffices hup : dyadicMinCost k 1 0 0 ≤ (((3 * 2 ^ k - 3) / 7 : ℕ) : ℤ) by
    have heq : dyadicMinCost k 1 0 0 = (((3 * 2 ^ k - 3) / 7 : ℕ) : ℤ) :=
      le_antisymm hup (hlo 0 (by positivity))
    exact ⟨heq, fun i hi => heq ▸ hlo i hi⟩
  by_cases hk6 : 6 ≤ k
  · set m := k / 3 - 2
    set r := k % 3
    have hkm : k = 3 * (m + 2) + r := by omega
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    obtain ⟨hA, _⟩ := dyadic_AE_upper m
    have hd3 : 3 ≤ 3 * (m + 2) := by omega
    have hS : 2 ^ (3 * (m + 2) - 3) = 8 ^ (m + 1) := by
      have : 3 * (m + 2) - 3 = 3 * (m + 1) := by omega
      rw [this, pow_mul]; norm_num
    have hL : ∀ a < 2, ∀ l < 8, ∀ h < 8,
        dyadicMinCost (3 * (m + 2)) a (2 ^ (3 * (m + 2) - 3) * l) (2 ^ (3 * (m + 2) - 3) * h) ≤
          tblA0 a l h + (baseW (m + 2) : ℤ) := by rw [hS]; exact hA
    have hmulW := Nat.mul_div_cancel' (seven_dvd_three_eight_sub (m + 2))
    have hpos8 : 1 ≤ 8 ^ (m + 2) := Nat.one_le_pow _ _ (by decide)
    rcases hr with hr0 | hr1 | hr2
    · rw [hkm, hr0, add_zero]
      have h0 := hA 1 (by decide) 0 (by decide) 0 (by decide)
      simp only [mul_zero, hsmall.2.2.2.2.2.1, zero_add] at h0
      have hW_eq : (baseW (m + 2) : ℤ) = (((3 * 2 ^ (3 * (m + 2)) - 3) / 7 : ℕ) : ℤ) := by
        unfold baseW; rw [show 2 ^ (3 * (m + 2)) = 8 ^ (m + 2) by rw [pow_mul]; norm_num]
      linarith
    · rw [hkm, hr1]
      have h1 := dyadicMinCost_step1_scaled (d := 3 * (m + 2)) (t := 1) (x1 := 0) (y1 := 0)
        (i1 := 5) (δ := 0) (L := tblA0) (R := tblA0)
        (offL := (baseW (m + 2) : ℤ)) (offR := (baseW (m + 2) : ℤ))
        hd3 (by positivity) (by decide) hL (by simpa using hL) (by decide) (by decide)
      simp only [mul_zero, add_zero, Nat.zero_div, Nat.zero_mod] at h1
      have hdiv : (3 * 2 ^ (3 * (m + 2) + 1) - 3) / 7 = 2 * baseW (m + 2) := by
        unfold baseW
        have h8 : 2 ^ (3 * (m + 2) + 1) = 2 * 8 ^ (m + 2) := by
          rw [pow_succ, pow_mul]; norm_num; ring
        rw [h8]; omega
      have hdiv_z : (((3 * 2 ^ (3 * (m + 2) + 1) - 3) / 7 : ℕ) : ℤ) = 2 * (baseW (m + 2) : ℤ) := by
        exact_mod_cast hdiv
      norm_num at h1; linarith [hsmall.2.2.2.2.2.2.1]
    · rw [hkm, hr2]
      have h2 := dyadicMinCost_step2_scaled (d := 3 * (m + 2)) (t := 1) (x2 := 0) (y2 := 0)
        (i2 := 8) (iL := 5) (iR := 1) (δ := 0) (L := tblA0) (R := tblA0)
        (offL := (baseW (m + 2) : ℤ)) (offR := (baseW (m + 2) : ℤ))
        hd3 (by positivity) (by decide) (by decide) (by decide)
        hL (by simpa using hL) (by decide) (by decide)
      simp only [mul_zero, add_zero] at h2
      have hdiv : (3 * 2 ^ (3 * (m + 2) + 2) - 3) / 7 = 4 * baseW (m + 2) + 1 := by
        unfold baseW
        have h8 : 2 ^ (3 * (m + 2) + 2) = 4 * 8 ^ (m + 2) := by
          rw [pow_add, pow_mul]; norm_num; ring
        rw [h8]; omega
      have hdiv_z : (((3 * 2 ^ (3 * (m + 2) + 2) - 3) / 7 : ℕ) : ℤ) = 4 * (baseW (m + 2) : ℤ) + 1 := by
        exact_mod_cast hdiv
      norm_num at h2
      linarith [hsmall.2.2.2.2.2.2.1, hsmall.2.2.2.2.2.2.2.2.2.1]
  · interval_cases k
    · simp [hsmall.1.1]
    · simp [hsmall.2.1.1]
    · simp [hsmall.2.2.1.1]
    · have hC3 : ∀ a < 2, ∀ l < 8, ∀ h < 8,
          dyadicMinCost 3 a (2 ^ (3 - 3) * l) (2 ^ (3 - 3) * h) ≤ tblC3 a l h + 0 := by
        intro a ha l hl h hh
        have hp1 := dyadic_finite_checks_part1
        simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hp1
        simp only [Nat.sub_self, pow_zero, one_mul, add_zero]
        rw [(hp1 a ha l hl h hh).1.1.1.1.1.1.1.1]
      have h4 := dyadicMinCost_step1_scaled (d := 3) (t := 1) (x1 := 0) (y1 := 0) (i1 := 5) (δ := 0)
        (L := tblC3) (R := tblC3) (offL := 0) (offR := 0)
        (by decide) (by decide) (by decide) hC3 (by simpa using hC3) (by decide) (by decide)
      norm_num at h4 ⊢; linarith [hsmall.2.2.2.1.1]
    · have hC3 : ∀ a < 2, ∀ l < 8, ∀ h < 8,
          dyadicMinCost 3 a (2 ^ (3 - 3) * l) (2 ^ (3 - 3) * h) ≤ tblC3 a l h + 0 := by
        intro a ha l hl h hh
        have hp1 := dyadic_finite_checks_part1
        simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hp1
        simp only [Nat.sub_self, pow_zero, one_mul, add_zero]
        rw [(hp1 a ha l hl h hh).1.1.1.1.1.1.1.1]
      have h5 := dyadicMinCost_step2_scaled (d := 3) (t := 1) (x2 := 0) (y2 := 0)
        (i2 := 8) (iL := 5) (iR := 1) (δ := 0) (L := tblC3) (R := tblC3) (offL := 0) (offR := 0)
        (by decide) (by decide) (by decide) (by decide) (by decide) hC3 (by simpa using hC3)
        (by decide) (by decide)
      norm_num at h5 ⊢; linarith [hsmall.2.2.2.1.1, hsmall.2.2.2.2.1.1]

/-- Exact all-depth global minimum formula: for every `k ≥ 1`,
`m_k := min_{t, x, y} C_k(t, x, y) = ⌊(3 * 2^k - 3) / 7⌋ - ⌊k / 3⌋`. -/
theorem dyadic_global_min_exact (k : ℕ) (hk : 1 ≤ k) :
    (∀ t < 2, ∀ x < 2 ^ k, ∀ y < 2 ^ k,
      (((3 * 2 ^ k - 3) / 7 : ℕ) : ℤ) - ((k / 3 : ℕ) : ℤ) ≤ dyadicMinCost k t x y) ∧
    (∃ t < 2, ∃ x < 2 ^ k, ∃ y < 2 ^ k,
      dyadicMinCost k t x y = (((3 * 2 ^ k - 3) / 7 : ℕ) : ℤ) - ((k / 3 : ℕ) : ℤ)) := by
  have hsmall := dyadic_small_depths
  have hlo : ∀ t < 2, ∀ x < 2 ^ k, ∀ y < 2 ^ k,
      (((3 * 2 ^ k - 3) / 7 : ℕ) : ℤ) - ((k / 3 : ℕ) : ℤ) ≤ dyadicMinCost k t x y := by
    intro t ht x hx y hy
    by_cases hk3 : 3 ≤ k
    · exact dyadic_global_lower_ge3 k hk3 t ht x hx y hy
    · interval_cases k
      · simpa using hsmall.1.2.2 t ht x hx y hy
      · simpa using hsmall.2.1.2.2 t ht x hx y hy
  refine ⟨hlo, ?_⟩
  suffices hup : ∃ t < 2, ∃ x < 2 ^ k, ∃ y < 2 ^ k,
      dyadicMinCost k t x y ≤ (((3 * 2 ^ k - 3) / 7 : ℕ) : ℤ) - ((k / 3 : ℕ) : ℤ) by
    rcases hup with ⟨t, ht, x, hx, y, hy, hle⟩
    exact ⟨t, ht, x, hx, y, hy, le_antisymm hle (hlo t ht x hx y hy)⟩
  by_cases hk6 : 6 ≤ k
  · set m := k / 3 - 2
    set r := k % 3
    have hkm : k = 3 * (m + 2) + r := by omega
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    obtain ⟨hA, hE⟩ := dyadic_AE_upper m
    have hd3 : 3 ≤ 3 * (m + 2) := by omega
    have hS : 2 ^ (3 * (m + 2) - 3) = 8 ^ (m + 1) := by
      have : 3 * (m + 2) - 3 = 3 * (m + 1) := by omega
      rw [this, pow_mul]; norm_num
    have hL : ∀ a < 2, ∀ l < 8, ∀ h < 8,
        dyadicMinCost (3 * (m + 2)) a (2 ^ (3 * (m + 2) - 3) * l) (2 ^ (3 * (m + 2) - 3) * h) ≤
          tblA0 a l h + (baseW (m + 2) : ℤ) := by rw [hS]; exact hA
    have hR : ∀ a < 2, ∀ l < 8, ∀ h < 8,
        dyadicMinCost (3 * (m + 2)) a (2 ^ (3 * (m + 2) - 3) * l) (2 ^ (3 * (m + 2) - 3) * h + baseW (m + 1)) ≤
          tblE0 a l h + ((baseW (m + 2) : ℤ) - ((m + 2 : ℕ) : ℤ)) := by
      rw [hS]; intro a ha l hl h hh; linarith [hE a ha l hl h hh]
    have hδ_lt : baseW (m + 1) < 2 ^ (3 * (m + 2) - 3) := by rw [hS]; exact baseW_lt (m + 1)
    have hmulW := Nat.mul_div_cancel' (seven_dvd_three_eight_sub (m + 2))
    have hpos8 : 1 ≤ 8 ^ (m + 2) := Nat.one_le_pow _ _ (by decide)
    rcases hr with hr0 | hr1 | hr2
    · rw [hkm, hr0, add_zero]
      refine ⟨1, by decide, 0, by positivity, 8 ^ (m + 1) * 1 + baseW (m + 1), ?_, ?_⟩
      · have h2p : 2 ^ (3 * (m + 2)) = 8 * 8 ^ (m + 1) := by
          rw [pow_mul]; norm_num; ring
        have := baseW_lt (m + 1); omega
      · have he := hE 1 (by decide) 0 (by decide) 1 (by decide)
        simp only [mul_zero, hsmall.2.2.2.2.2.2.2.1, zero_add] at he
        have hW_eq : (baseW (m + 2) : ℤ) = (((3 * 2 ^ (3 * (m + 2)) - 3) / 7 : ℕ) : ℤ) := by
          unfold baseW; rw [show 2 ^ (3 * (m + 2)) = 8 ^ (m + 2) by rw [pow_mul]; norm_num]
        have hk3 : (3 * (m + 2)) / 3 = m + 2 := by omega
        rw [hk3, ← hW_eq]; exact he
    · rw [hkm, hr1]
      refine ⟨1, by decide, 0, by positivity, 8 ^ (m + 1) * 3 + baseW (m + 1), ?_, ?_⟩
      · have h2p : 2 ^ (3 * (m + 2) + 1) = 16 * 8 ^ (m + 1) := by
          rw [pow_succ, pow_mul]; norm_num; ring
        have := baseW_lt (m + 1); omega
      · have h1 := dyadicMinCost_step1_scaled (d := 3 * (m + 2)) (t := 1) (x1 := 0) (y1 := 3)
          (i1 := 5) (δ := baseW (m + 1)) (L := tblA0) (R := tblE0)
          (offL := (baseW (m + 2) : ℤ)) (offR := (baseW (m + 2) : ℤ) - ((m + 2 : ℕ) : ℤ))
          hd3 hδ_lt (by decide) hL hR (by decide) (by decide)
        rw [hS, mul_zero] at h1
        have hdiv : (3 * 2 ^ (3 * (m + 2) + 1) - 3) / 7 = 2 * baseW (m + 2) := by
          unfold baseW
          have h8 : 2 ^ (3 * (m + 2) + 1) = 2 * 8 ^ (m + 2) := by
            rw [pow_succ, pow_mul]; norm_num; ring
          rw [h8]; omega
        have hdiv_z : (((3 * 2 ^ (3 * (m + 2) + 1) - 3) / 7 : ℕ) : ℤ) = 2 * (baseW (m + 2) : ℤ) := by
          exact_mod_cast hdiv
        have hk3 : (3 * (m + 2) + 1) / 3 = m + 2 := by omega
        rw [hk3, hdiv_z]
        norm_num at h1 ⊢; linarith [hsmall.2.2.2.2.2.2.2.2.1]
    · rw [hkm, hr2]
      refine ⟨1, by decide, 0, by positivity, 8 ^ (m + 1) * 5 + baseW (m + 1), ?_, ?_⟩
      · have h2p : 2 ^ (3 * (m + 2) + 2) = 32 * 8 ^ (m + 1) := by
          rw [pow_add, pow_mul]; norm_num; ring
        have := baseW_lt (m + 1); omega
      · have h2 := dyadicMinCost_step2_scaled (d := 3 * (m + 2)) (t := 1) (x2 := 0) (y2 := 5)
          (i2 := 8) (iL := 5) (iR := 0) (δ := baseW (m + 1)) (L := tblA0) (R := tblE0)
          (offL := (baseW (m + 2) : ℤ)) (offR := (baseW (m + 2) : ℤ) - ((m + 2 : ℕ) : ℤ))
          hd3 hδ_lt (by decide) (by decide) (by decide) hL hR (by decide) (by decide)
        rw [hS, mul_zero] at h2
        have hdiv : (3 * 2 ^ (3 * (m + 2) + 2) - 3) / 7 = 4 * baseW (m + 2) + 1 := by
          unfold baseW
          have h8 : 2 ^ (3 * (m + 2) + 2) = 4 * 8 ^ (m + 2) := by
            rw [pow_add, pow_mul]; norm_num; ring
          rw [h8]; omega
        have hdiv_z : (((3 * 2 ^ (3 * (m + 2) + 2) - 3) / 7 : ℕ) : ℤ) = 4 * (baseW (m + 2) : ℤ) + 1 := by
          exact_mod_cast hdiv
        have hk3 : (3 * (m + 2) + 2) / 3 = m + 2 := by omega
        rw [hk3, hdiv_z]
        norm_num at h2 ⊢
        linarith [hsmall.2.2.2.2.2.2.1, hsmall.2.2.2.2.2.2.2.2.2.2]
  · interval_cases k
    · exact ⟨1, by decide, 0, by decide, 0, by decide, by simp [hsmall.1.1]⟩
    · exact ⟨1, by decide, 0, by decide, 0, by decide, by simp [hsmall.2.1.1]⟩
    · exact ⟨0, by decide, 0, by decide, 5, by decide, by simp [hsmall.2.2.1.2]⟩
    · have hC3 : ∀ a < 2, ∀ l < 8, ∀ h < 8,
          dyadicMinCost 3 a (2 ^ (3 - 3) * l) (2 ^ (3 - 3) * h) ≤ tblC3 a l h + 0 := by
        intro a ha l hl h hh
        have hp1 := dyadic_finite_checks_part1
        simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hp1
        simp only [Nat.sub_self, pow_zero, one_mul, add_zero]
        rw [(hp1 a ha l hl h hh).1.1.1.1.1.1.1.1]
      refine ⟨0, by decide, 0, by decide, 11, by decide, ?_⟩
      have h4 := dyadicMinCost_step1_scaled (d := 3) (t := 0) (x1 := 0) (y1 := 11) (i1 := 5) (δ := 0)
        (L := tblC3) (R := tblC3) (offL := 0) (offR := 0)
        (by decide) (by decide) (by decide) hC3 (by simpa using hC3) (by decide) (by decide)
      norm_num at h4 ⊢; linarith [hsmall.2.2.2.1.2]
    · have hC3 : ∀ a < 2, ∀ l < 8, ∀ h < 8,
          dyadicMinCost 3 a (2 ^ (3 - 3) * l) (2 ^ (3 - 3) * h) ≤ tblC3 a l h + 0 := by
        intro a ha l hl h hh
        have hp1 := dyadic_finite_checks_part1
        simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hp1
        simp only [Nat.sub_self, pow_zero, one_mul, add_zero]
        rw [(hp1 a ha l hl h hh).1.1.1.1.1.1.1.1]
      refine ⟨0, by decide, 0, by decide, 21, by decide, ?_⟩
      have h5 := dyadicMinCost_step2_scaled (d := 3) (t := 0) (x2 := 0) (y2 := 21)
        (i2 := 8) (iL := 5) (iR := 0) (δ := 0) (L := tblC3) (R := tblC3) (offL := 0) (offR := 0)
        (by decide) (by decide) (by decide) (by decide) (by decide) hC3 (by simpa using hC3)
        (by decide) (by decide)
      norm_num at h5 ⊢; linarith [hsmall.2.2.2.1.1, hsmall.2.2.2.2.1.2]

/-- Exact 3-step recurrence for the global dyadic minimum: `m_{k+3} = m_k + 3 * 2^k - 1` for all `k`. -/
theorem dyadic_global_min_recurrence (k : ℕ) :
    ((((3 * 2 ^ (k + 3) - 3) / 7 : ℕ) : ℤ) - (((k + 3) / 3 : ℕ) : ℤ)) =
      ((((3 * 2 ^ k - 3) / 7 : ℕ) : ℤ) - ((k / 3 : ℕ) : ℤ)) + 3 * (2 : ℤ) ^ k - 1 := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
  have h2 : 3 * 2 ^ (k + 3) - 3 = (3 * 2 ^ k - 3) + 7 * (3 * 2 ^ k) := by
    rw [pow_add]; norm_num; omega
  have hdiv : (3 * 2 ^ (k + 3) - 3) / 7 = (3 * 2 ^ k - 3) / 7 + 3 * 2 ^ k := by
    rw [h2, Nat.add_mul_div_left _ _ (by decide)]
  have h3 : (k + 3) / 3 = k / 3 + 1 := by omega
  have hdiv_z : (((3 * 2 ^ (k + 3) - 3) / 7 : ℕ) : ℤ) =
      (((3 * 2 ^ k - 3) / 7 : ℕ) : ℤ) + 3 * (2 : ℤ) ^ k := by exact_mod_cast hdiv
  have h3_z : (((k + 3) / 3 : ℕ) : ℤ) = ((k / 3 : ℕ) : ℤ) + 1 := by exact_mod_cast h3
  linarith

/-- Asymptotic dyadic defect rate `m_k / 2^k → 3/7` (giving `α_3({2}) = 1 - 3/7 = 4/7`). -/
theorem dyadic_cost_rate_tendsto :
    Tendsto (fun k : ℕ =>
      ((((3 * 2 ^ k - 3) / 7 : ℕ) : ℝ) - ((k / 3 : ℕ) : ℝ)) / (2 : ℝ) ^ k)
      atTop (nhds (3 / 7 : ℝ)) := by
  have hlin : Tendsto (fun k : ℕ => ((k : ℝ) + 2) / (2 : ℝ) ^ k) atTop (nhds 0) := by
    have hpow : Tendsto (fun k : ℕ => ((k : ℝ) ^ 1) / (2 : ℝ) ^ k) atTop (nhds 0) := by
      simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    have hconst : Tendsto (fun k : ℕ => (2 : ℝ) / (2 : ℝ) ^ k) atTop (nhds 0) := by
      have h0 : Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hm := h0.const_mul (2 : ℝ)
      simpa [one_div, inv_pow, div_eq_mul_inv] using hm
    have hsum := hpow.add hconst
    simp only [add_zero, pow_one] at hsum
    convert hsum using 1
    funext k; ring
  have hlow : Tendsto (fun k : ℕ => (3 / 7 : ℝ) - ((k : ℝ) + 2) / (2 : ℝ) ^ k) atTop (nhds (3 / 7 : ℝ)) := by
    simpa using tendsto_const_nhds.sub hlin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · refine Eventually.of_forall fun k => ?_
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
    have hdiv_ge : 3 * (2 : ℝ) ^ k - 9 ≤ 7 * (((3 * 2 ^ k - 3) / 7 : ℕ) : ℝ) := by
      have hn : 3 * 2 ^ k ≤ 7 * ((3 * 2 ^ k - 3) / 7) + 9 := by omega
      have hr : (3 * (2 : ℝ) ^ k) ≤ 7 * (((3 * 2 ^ k - 3) / 7 : ℕ) : ℝ) + 9 := by exact_mod_cast hn
      linarith
    have hk3 : ((k / 3 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.div_le_self k 3
    rw [show (3 / 7 : ℝ) - ((k : ℝ) + 2) / (2 : ℝ) ^ k =
        (3 * (2 : ℝ) ^ k - 7 * ((k : ℝ) + 2)) / (7 * (2 : ℝ) ^ k) by field_simp [h2pos.ne']]
    rw [show ((((3 * 2 ^ k - 3) / 7 : ℕ) : ℝ) - ((k / 3 : ℕ) : ℝ)) / (2 : ℝ) ^ k =
        (7 * (((3 * 2 ^ k - 3) / 7 : ℕ) : ℝ) - 7 * ((k / 3 : ℕ) : ℝ)) / (7 * (2 : ℝ) ^ k) by
          field_simp [h2pos.ne']]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith
  · refine Eventually.of_forall fun k => ?_
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
    have hdiv_le : 7 * (((3 * 2 ^ k - 3) / 7 : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ k := by
      have hn : 7 * ((3 * 2 ^ k - 3) / 7) ≤ 3 * 2 ^ k := by omega
      exact_mod_cast hn
    have hk0 : (0 : ℝ) ≤ ((k / 3 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ h2pos (by norm_num : (0 : ℝ) < 7)]
    linarith

end DyadicAllDepth

/-! ## Section 5: Exceptional Primes (`α_3({3}) = 5/6` and `α_5({5}) = 1847/1950`) -/

section ExceptionalPrimes

private def bitAt (x i : ℕ) : ℕ := (x / 2 ^ i) % 2
private def g2Bit (a b : ℕ) : ℕ := if a = 0 ∧ b = 1 then 1 else 0
private def g3Bit (a b c : ℕ) : ℕ := if a = 0 ∧ b = 1 ∧ c = 1 then 1 else 0
private def d3Bit (a b c : ℕ) : ℕ := (a + b + c) % 2

/-- Local 5-bit deletion monotonicity predicate for `G = #01 + #011` and `D_3 + G`. -/
def deleteOK (x : ℕ) : Bool :=
  let a := bitAt x 4
  let b := bitAt x 3
  let c := bitAt x 2
  let d := bitAt x 1
  let e := bitAt x 0
  let oldG := g2Bit b c + g2Bit c d + g3Bit a b c + g3Bit b c d + g3Bit c d e
  let newG := g2Bit b d + g3Bit a b d + g3Bit b d e
  let oldD := d3Bit a b c + d3Bit b c d + d3Bit c d e
  let newD := d3Bit a b d + d3Bit b d e
  decide (newG ≤ oldG ∧ newD + newG ≤ oldD + oldG)

/-- Kernel-verified 5-bit deletion monotonicity over all 32 binary patterns (`α_3({3}) = 5/6`). -/
theorem delete32 : (List.range 32).all deleteOK = true := by
  decide +kernel

/-- Exact 3-adic telescoping theorem for `α_3({3}) = 5/6`:
if `p_n ∈ [0, 1]` are the 3-decimated defect rates, `V₁ ≤ 3 p₀`, and the shifted tower
satisfies the paired-layer inequality
`∑_{j=0}^{M-1} (3^{-(2j)} p_{2j+1} + 3^{-(2j+1)} p_{2j+2}) ≥ ∑_{j=0}^{M-1} 3^{-(2j+1)} - V₁`
(from `delete32` monotonicity), then `1 - (4/3) ∑ 3^{-n} p_n ≤ 5/6`. -/
theorem alpha3_three_telescoping_bound (p : ℕ → ℝ) (V1 : ℝ)
    (hp0 : ∀ n, 0 ≤ p n) (hp1 : ∀ n, p n ≤ 1) (hV1 : V1 ≤ 3 * p 0)
    (hpair : ∀ M : ℕ,
      (∑ j ∈ Finset.range M, ((3 : ℝ) ^ (2 * j + 1))⁻¹) - V1 ≤
        ∑ j ∈ Finset.range M, (((3 : ℝ) ^ (2 * j))⁻¹ * p (2 * j + 1) +
          ((3 : ℝ) ^ (2 * j + 1))⁻¹ * p (2 * j + 2))) :
    1 - (4 / 3 : ℝ) * (∑' n, ((3 : ℝ) ^ n)⁻¹ * p n) ≤ 5 / 6 := by
  have hgeom : Summable (fun n : ℕ => ((3 : ℝ) ^ n)⁻¹) := by
    have hs : Summable (fun n : ℕ => ((3 : ℝ)⁻¹) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [inv_pow] using hs
  have hp_sum : Summable (fun n : ℕ => ((3 : ℝ) ^ n)⁻¹ * p n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hp0 n)) (fun n => ?_) hgeom
    have := mul_le_mul_of_nonneg_left (hp1 n) (by positivity : (0 : ℝ) ≤ ((3 : ℝ) ^ n)⁻¹)
    simpa using this
  have hodd_sum : HasSum (fun j : ℕ => ((3 : ℝ) ^ (2 * j + 1))⁻¹) (3 / 8 : ℝ) := by
    have h9 : HasSum (fun j : ℕ => ((1 / 9 : ℝ)) ^ j) ((1 - 1 / 9 : ℝ)⁻¹) :=
      hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
    have hm := h9.mul_left (1 / 3 : ℝ)
    convert hm using 1
    · funext j
      rw [pow_succ, pow_mul, show (3 : ℝ) ^ 2 = 9 by norm_num, mul_inv, ← inv_pow,
        show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num, show (1 / 9 : ℝ) = (9 : ℝ)⁻¹ by norm_num]
      ring
    · norm_num
  have hS_ge : (1 / 8 : ℝ) ≤ ∑' n, ((3 : ℝ) ^ n)⁻¹ * p n := by
    have h2m : Tendsto (fun M : ℕ => 2 * M + 1) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
    have hlim_rhs : Tendsto (fun M => ∑ n ∈ Finset.range (2 * M + 1), ((3 : ℝ) ^ n)⁻¹ * p n)
        atTop (nhds (∑' n, ((3 : ℝ) ^ n)⁻¹ * p n)) :=
      hp_sum.hasSum.tendsto_sum_nat.comp h2m
    have hlim_lhs : Tendsto (fun M => p 0 + (1 / 3 : ℝ) * ((∑ j ∈ Finset.range M, ((3 : ℝ) ^ (2 * j + 1))⁻¹) - V1))
        atTop (nhds (p 0 + (1 / 3 : ℝ) * (3 / 8 - V1))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (hodd_sum.tendsto_sum_nat.sub tendsto_const_nhds))
    have hle_lim : p 0 + (1 / 3 : ℝ) * (3 / 8 - V1) ≤ ∑' n, ((3 : ℝ) ^ n)⁻¹ * p n := by
      refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun M => ?_)
      dsimp only
      have hsplit : ∑ n ∈ Finset.range (2 * M + 1), ((3 : ℝ) ^ n)⁻¹ * p n =
          p 0 + (1 / 3 : ℝ) * ∑ j ∈ Finset.range M,
            (((3 : ℝ) ^ (2 * j))⁻¹ * p (2 * j + 1) + ((3 : ℝ) ^ (2 * j + 1))⁻¹ * p (2 * j + 2)) := by
        induction M with
        | zero => simp
        | succ m ihm =>
          rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, ihm, Finset.sum_range_succ]
          have hpow1 : ((3 : ℝ) ^ (2 * m + 1))⁻¹ = (1 / 3 : ℝ) * ((3 : ℝ) ^ (2 * m))⁻¹ := by
            rw [pow_succ]; field_simp
          have hpow2 : ((3 : ℝ) ^ (2 * m + 2))⁻¹ = (1 / 3 : ℝ) * ((3 : ℝ) ^ (2 * m + 1))⁻¹ := by
            rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ]; field_simp
          rw [hpow1, hpow2]
          ring
      rw [hsplit]
      have := hpair M
      linarith
    linarith
  linarith

/-- Exact 4-layer 5-adic recurrence giving `α_5({5}) ≤ 1847 / 1950`. -/
theorem alpha5_five_recurrence_bound (F : ℕ → ℝ) (S : ℝ)
    (hF0 : ∀ n, 0 ≤ F n)
    (hrec : ∀ n, (103 / 625 : ℝ) + (1 / 625 : ℝ) * F (n + 1) ≤ F n)
    (hS : F 0 / 5 ≤ S) :
    1 - (8 / 5 : ℝ) * S ≤ 1847 / 1950 := by
  have hiter : ∀ k : ℕ, (103 / 624 : ℝ) * (1 - (1 / 625 : ℝ) ^ k) ≤ F 0 := by
    intro k
    have hstep : ∀ n : ℕ, (103 / 624 : ℝ) * (1 - (1 / 625 : ℝ) ^ k) + (1 / 625 : ℝ) ^ k * F (n + k) ≤ F n := by
      induction k with
      | zero => intro n; simp
      | succ m ihm =>
        intro n
        have h1 := hrec n
        have h2 := ihm (n + 1)
        have h3 : n + (m + 1) = n + 1 + m := by omega
        rw [h3, pow_succ']
        linarith
    have h0 := hstep 0
    have hnn : 0 ≤ (1 / 625 : ℝ) ^ k * F (0 + k) := mul_nonneg (by positivity) (hF0 _)
    linarith
  have hlim : Tendsto (fun k : ℕ => (103 / 624 : ℝ) * (1 - (1 / 625 : ℝ) ^ k))
      atTop (nhds (103 / 624 : ℝ)) := by
    have h0 : Tendsto (fun k : ℕ => (1 / 625 : ℝ) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) - (1 / 625 : ℝ) ^ k) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub h0
    have h2 : Tendsto (fun k : ℕ => (103 / 624 : ℝ) * (1 - (1 / 625 : ℝ) ^ k))
        atTop (nhds ((103 / 624 : ℝ) * (1 - 0))) := h1.const_mul (103 / 624 : ℝ)
    simpa using h2
  have hF_ge : (103 / 624 : ℝ) ≤ F 0 :=
    le_of_tendsto_of_tendsto hlim tendsto_const_nhds (Eventually.of_forall hiter)
  linarith

private def par4 (h : ℕ) : ℕ :=
  (h % 2 + (h / 2) % 2 + (h / 4) % 2 + (h / 8) % 2) % 2

private def isOneTile5 (b c t : ℕ) : Bool :=
  if b == 0 && c == 1 then
    decide (20 ≤ t ∧ t < 600 ∧ (t % 25 = 20 ∨ t % 25 = 21))
  else if b == 0 && c == 0 then
    decide ((20 ≤ t ∧ t < 450 ∧ (t % 25 = 20 ∨ t % 25 = 21)) ∨
      t = 475 ∨ t = 476 ∨ t = 500 ∨ t = 501 ∨ t = 619 ∨ t = 620 ∨
      (545 ≤ t ∧ t < 600 ∧ (t % 25 = 20 ∨ t % 25 = 21)))
  else if b == 1 && c == 1 then
    decide (t = 0 ∨ t = 1 ∨ t = 25 ∨ t = 26 ∨
      (70 ≤ t ∧ t < 600 ∧ (t % 25 = 20 ∨ t % 25 = 21)))
  else
    decide (t = 0 ∨ t = 1 ∨ t = 25 ∨ t = 26 ∨ t = 619 ∨ t = 620 ∨
      (70 ≤ t ∧ t < 600 ∧ (t % 25 = 20 ∨ t % 25 = 21)))

private def anchorState5 (a b : ℕ) : ℕ :=
  match a, b with
  | 0, 0 => 4112
  | 0, 1 => 0
  | 1, 0 => 65552
  | _, _ => 65536

private def anchorPot5 (a b : ℕ) : ℤ :=
  match a, b with
  | 0, 0 => -6
  | 0, 1 => -1
  | 1, 0 => -3
  | _, _ => 0

private def stepTile5 (s t bit : ℕ) : ℕ × ℤ :=
  let lvl :=
    if t == 0 then 3
    else (if t % 5 == 0 then 1 else 0) + (if t % 25 == 0 then 1 else 0) + (if t % 125 == 0 then 1 else 0)
  let h0 := s % 16
  let h1 := (s / 16) % 16
  let h2 := (s / 256) % 16
  let h3 := (s / 4096) % 16
  let head := s / 65536
  let cVar : ℤ := ((s % 2 + bit) % 2 : ℕ)
  let c0 : ℤ := ((par4 h0 + bit) % 2 : ℕ)
  let c1 : ℤ := if 1 ≤ lvl then (((par4 h1 + bit + 1) % 2 : ℕ) : ℤ) else 0
  let c2 : ℤ := if 2 ≤ lvl then (((par4 h2 + bit) % 2 : ℕ) : ℤ) else 0
  let c3 : ℤ := if 3 ≤ lvl then (((par4 h3 + bit + 1) % 2 : ℕ) : ℤ) else 0
  let cHead : ℤ := if t == 0 then (((head + bit) % 2 : ℕ) : ℤ) else 0
  let nh0 := (h0 * 2 + bit) % 16
  let nh1 := if 1 ≤ lvl then (h1 * 2 + bit) % 16 else h1
  let nh2 := if 2 ≤ lvl then (h2 * 2 + bit) % 16 else h2
  let nh3 := if 3 ≤ lvl then (h3 * 2 + bit) % 16 else h3
  let nHead := if t == 0 then bit else head
  let ns := nh0 + 16 * nh1 + 256 * nh2 + 4096 * nh3 + 65536 * nHead
  (ns, cVar + c0 + c1 + c2 + c3 - cHead)

/-- Exact 625-step simulation of tile `(b, c)` starting from anchor state `(a, b)`. -/
def simTile5 (a b c : ℕ) : ℕ × ℤ :=
  (List.range 625).foldl (fun (st : ℕ × ℤ) t =>
    let bit := if isOneTile5 b c t then 1 else 0
    let (ns, dc) := stepTile5 st.1 t bit
    (ns, st.2 + dc)) (anchorState5 a b, 0)

/-- Kernel-verified exact matching of all 8 anchor transitions on the 4 explicit 625-bit equality tiles for `α_5({5}) = 1847 / 1950`,
achieving costs `[103, 98, 105, 102, 106, 101, 106, 103]` and exact potential identity
`cost + v(b, c) - v(a, b) = 103` for every `(a, b, c) ∈ {0, 1}³`. -/
theorem alpha5_five_eight_tiles_exact :
    (simTile5 0 0 0 = (anchorState5 0 0, 103)) ∧
    (simTile5 0 0 1 = (anchorState5 0 1, 98)) ∧
    (simTile5 0 1 0 = (anchorState5 1 0, 105)) ∧
    (simTile5 0 1 1 = (anchorState5 1 1, 102)) ∧
    (simTile5 1 0 0 = (anchorState5 0 0, 106)) ∧
    (simTile5 1 0 1 = (anchorState5 0 1, 101)) ∧
    (simTile5 1 1 0 = (anchorState5 1 0, 106)) ∧
    (simTile5 1 1 1 = (anchorState5 1 1, 103)) ∧
    ((List.range 2).all fun a => (List.range 2).all fun b => (List.range 2).all fun c =>
      decide ((simTile5 a b c).2 + anchorPot5 b c - anchorPot5 a b = 103 ∧
              isOneTile5 b c 0 = decide (b = 1))) = true ∧
    (1 - (8 / 25 : ℚ) * (103 / 624 : ℚ) = 1847 / 1950) := by
  decide +kernel

end ExceptionalPrimes

/-! ## Section 6: Multi-Prime Dual Ledgers, `{7, 11}` 5-Point Coupling, and Obstructions -/

section MultiPrimeDualLedgers

/-- Common denominator for the 4-tier 3-point dual ledger. -/
def ledgerDen : ℕ := 13063680

/-- Rational numerator `4/7 - 1/1152 - n/1866240 = ledgerUpp n / ledgerDen`. -/
def ledgerUpp (n : ℕ) : ℕ := 4 * 1866240 - 11340 - 7 * n

/-- Kernel-verified exact arithmetic of the 4-tier 3-point strict descending certificate ladder:
`4/7 > 41395/72576 > 931307/1632960 > 1490087/2612736`. -/
theorem ledger_four_tier_exact :
    (360 + 28 + 64 : ℕ) = 452 ∧
    (452 + 3 : ℕ) = 455 ∧
    ledgerUpp 360 * 72576 = 41395 * ledgerDen ∧
    ledgerUpp 452 * 1632960 = 931307 * ledgerDen ∧
    ledgerUpp 455 * 2612736 = 1490087 * ledgerDen ∧
    (54 + 7 + 18 : ℕ) ≤ 81 ∧
    (21 + 6 : ℕ) = 27 ∧
    ledgerUpp 455 < ledgerUpp 452 ∧
    ledgerUpp 452 < ledgerUpp 360 ∧
    ledgerUpp 360 * 7 < 4 * ledgerDen := by
  decide +kernel

/-- Real-valued dual slack ladder: any non-stationary channel whose combined 3/5/7 scale slack `R`
satisfies the 2-, 3-, or 4-prime dual lower bound obeys the exact corresponding amplitude ceiling. -/
theorem three_point_four_tier_real_bounds {R23 R235 R2357 : ℝ}
    (h23 : (1 / 54 : ℝ) ≤ R23)
    (h235 : (113 / 4860 : ℝ) ≤ R235)
    (h2357 : (113 / 4860 : ℝ) + (1 / 6480 : ℝ) ≤ R2357) :
    (4 / 7 - 1 / 1152 - R23 / 96 ≤ 41395 / 72576) ∧
    (4 / 7 - 1 / 1152 - R235 / 96 ≤ 931307 / 1632960) ∧
    (4 / 7 - 1 / 1152 - R2357 / 96 ≤ 1490087 / 2612736) ∧
    ((1490087 / 2612736 : ℝ) < 931307 / 1632960) ∧
    ((931307 / 1632960 : ℝ) < 41395 / 72576) ∧
    ((41395 / 72576 : ℝ) < 4 / 7) := by
  refine ⟨by linarith, by linarith, by linarith, by norm_num, by norm_num, by norm_num⟩

/-- Support of `Q₁₁(X) = P₅(X¹¹) / P₅(X)` in `𝔽₂[X]`. -/
def supportQ11 : List ℕ := [40, 39, 35, 34, 30, 28, 25, 23, 20, 17, 15, 12, 10, 6, 5, 1, 0]

private def inB7 (x : ℕ) : Bool :=
  let r := x % 7
  r == 0 || r == 3 || r == 5

private def parityQ11 (f : List ℕ) (shift : ℕ) : ℕ :=
  (supportQ11.foldl (fun acc q => if f.contains (shift + q) then acc + 1 else acc) 0) % 2

private def advance711 (n : ℕ) (x : ℕ) (f : List ℕ) : ℕ → ℕ → Option ℕ
  | 0, j => some j
  | fuel + 1, j =>
    if decide (j < n) && decide (11 * j + 40 < x) then
      let g := (1 + parityQ11 f (11 * j)) % 2
      if g == 1 && !inB7 j then none
      else advance711 n x f fuel (j + 1)
    else some j

private def count711Aux (n : ℕ) : ℕ → ℕ → List ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | fuel + 1, x, f, j =>
    match advance711 n x f 32 j with
    | none => 0
    | some j' =>
      if j' == n then 1
      else
        let f' := x :: f
        let c16 := if inB7 (x + 16) then count711Aux n fuel (x + 16) f' j' else 0
        let c28 := if inB7 (x + 28) then count711Aux n fuel (x + 28) f' j' else 0
        let c31 := if inB7 (x + 31) then count711Aux n fuel (x + 31) f' j' else 0
        c16 + c28 + c31

/-- Exact count of valid zero-slack 7-extremal defect sequences compatible with an `n`-bit
11-decimated prefix in the 5-point `{7, 11}` problem. -/
def count711 (n : ℕ) : ℕ :=
  (List.range 31).foldl (fun acc x =>
    if inB7 x then acc + count711Aux n 32 x [] 0 else acc) 0

/-- Kernel-verified 5-point `{7, 11}` empty 28-bit prefix intersection (`count711 28 = 0`,
while `count711 27 = 2`), yielding the exact strict coupling gap `2 / 8397081`. -/
theorem five_point_seven_eleven_coupling :
    count711 20 = 7 ∧
    count711 24 = 2 ∧
    count711 25 = 2 ∧
    count711 26 = 1 ∧
    count711 27 = 2 ∧
    count711 28 = 0 ∧
    (2888 + 480 + 66 + 28 : ℕ) = 3462 ∧
    ((4 : ℚ) / (63 * 77 * 3462) = 2 / 8397081) ∧
    ((10 / 11 : ℚ) - 2 / 8397081 < 10 / 11) ∧
    ((10 / 11 : ℚ) < 922375 / 966306) := by
  decide +kernel

/-- Uniform lower bound on the 7-adic 5-point dual weights `w_n ≥ (2/63) * 7^{-n}` (`h = 3`). -/
theorem dualWeight_seven_three_ge (n : ℕ) :
    (2 / 63 : ℝ) * ((7 : ℝ) ^ n)⁻¹ ≤ dualWeight 7 3 n := by
  unfold dualWeight
  have hpow : (-(1 / (3 : ℝ))) ^ (n + 1) ≤ 1 / 9 := by
    cases n with
    | zero => norm_num
    | succ m =>
      have habs : |(-(1 / (3 : ℝ))) ^ (m + 2)| ≤ 1 / 9 := by
        rw [abs_pow, abs_neg, abs_div, abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have hle : (1 / 3 : ℝ) ^ (m + 2) ≤ (1 / 3 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith [show (1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num]
      exact (abs_le.mp habs).2
  have h1 : (8 / 9 : ℝ) ≤ 1 - (-(1 / (3 : ℝ))) ^ (n + 1) := by linarith
  have hpos : (0 : ℝ) ≤ ((7 : ℝ) ^ (n + 1))⁻¹ := by positivity
  have h2 : ((7 : ℝ) ^ (n + 1))⁻¹ * ((8 / 9 : ℝ) / ((3 : ℝ) + 1)) ≤
      ((7 : ℝ) ^ (n + 1))⁻¹ * ((1 - (-(1 / (3 : ℝ))) ^ (n + 1)) / ((3 : ℝ) + 1)) := by
    gcongr
  have heq : (2 / 63 : ℝ) * ((7 : ℝ) ^ n)⁻¹ = ((7 : ℝ) ^ (n + 1))⁻¹ * ((8 / 9 : ℝ) / ((3 : ℝ) + 1)) := by
    rw [pow_succ]
    have h7 : (7 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h7]
    ring
  linarith

/-- Exact rational ordering of all explicit lower bounds and sporadic 5-point bracket intervals. -/
theorem refined_bounds_and_intervals_exact :
    ((91 / 225 : ℚ) < 1083864971 / 2418647040) ∧
    ((1083864971 / 2418647040 : ℚ) < 41395 / 72576) ∧
    ((181 / 450 : ℚ) < 15187 / 37500) ∧
    ((15187 / 37500 : ℚ) < 931307 / 1632960) ∧
    ((1045 / 1536 : ℚ) < 1406 / 2047) ∧
    ((3449 / 4374 : ℚ) < 1725 / 2186) ∧
    ((922375 / 966306 : ℚ) < 15373 / 16105) ∧
    ((15373 / 16105 : ℚ) - 922375 / 966306 < 12 / 1000000) := by
  decide +kernel

/-- Irrational-rotation prime obstruction: `2^a ≠ 3^b` whenever `a + b ≥ 1`, ruling out
non-trivial pure scalar sign-flip channels `s(r/2) = -s(r), s(r/3) = -s(r)`. -/
theorem no_scalar_sign_flip_two_three {a b : ℕ} (h : 1 ≤ a + b) : 2 ^ a ≠ 3 ^ b := by
  intro heq
  by_cases ha : a = 0
  · subst ha
    have hb : 1 ≤ b := by omega
    have h3 : 3 ≤ 3 ^ b := le_trans (by norm_num : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hb)
    simp at heq
    omega
  · have h2dvd : 2 ∣ 2 ^ a := dvd_pow_self 2 ha
    rw [heq] at h2dvd
    have h23 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
    omega

end MultiPrimeDualLedgers

end FareyGoldbach.OddChowlaDynamicalExtremals
