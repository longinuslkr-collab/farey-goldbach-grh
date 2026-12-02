module

public import Mathlib
public import FareyGoldbach.HorocycleMoebiusBalanced

@[expose] public section

set_option autoImplicit false

open scoped BigOperators ContDiff Topology
open Filter Finset

open scoped BigOperators Matrix

noncomputable section

/-!
# Paper 22 certificate

The twelve finite certificates, thirteen exponent calculations, and the reductions
from the stated analytic contracts are checked in Lean 4.36.0 at trust level zero.
The external analytic results of Sarnak–Ubis, Khalil–Luethi, and Young, and the
Kuznetsov inputs, enter through explicit `Prop` contracts. The module declares
no axioms for those results.
-/

namespace FareyGoldbach.HorocycleSemiprimeSpectrum.Finite

abbrev Mat₂ (F : Type*) := Matrix (Fin 2) (Fin 2) F

def latticeMatrix {F : Type*} [Field F] (M t : F) : Mat₂ F :=
  !![M⁻¹, 0; t * M⁻¹, M]

def latticeInverse {F : Type*} [Field F] (M t : F) : Mat₂ F :=
  !![M, 0; -t * M⁻¹, M⁻¹]

def swapMatrix (F : Type*) [Ring F] : Mat₂ F := !![0, -1; 1, 0]

def swapInverse (F : Type*) [Ring F] : Mat₂ F := !![0, 1; -1, 0]

def unipotent {F : Type*} [Ring F] (t : F) : Mat₂ F := !![1, t; 0, 1]

def latticeDiagonal {F : Type*} [Field F] (M : F) : Mat₂ F := !![M⁻¹, 0; 0, M]

theorem conjugacy_entries {F : Type*} [Field F] (M t : F) (hM : M ≠ 0) :
    latticeMatrix M t * latticeInverse M t = 1 ∧
    latticeInverse M t * latticeMatrix M t = 1 ∧
    swapMatrix F * swapInverse F = 1 ∧
    swapInverse F * swapMatrix F = 1 ∧
    swapMatrix F * latticeInverse M t * swapInverse F =
      unipotent (t / M ^ 2) * latticeDiagonal M ∧
    unipotent (t / M ^ 2) * latticeDiagonal M =
      latticeDiagonal M * unipotent t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [latticeMatrix, latticeInverse, swapMatrix, swapInverse, unipotent, latticeDiagonal,
      Matrix.mul_apply, Fin.sum_univ_two, hM] <;>
    field_simp <;> ring

def geodesicDiagonal (y : ℝ) : Mat₂ ℝ := !![Real.sqrt y, 0; 0, (Real.sqrt y)⁻¹]

theorem conjugacy_entries_real (q t : ℝ) (hq : 0 < q) :
    swapMatrix ℝ * latticeInverse (Real.sqrt q) t * swapInverse ℝ =
      unipotent (t / q) * geodesicDiagonal q⁻¹ ∧
    unipotent (t / q) * geodesicDiagonal q⁻¹ =
      geodesicDiagonal q⁻¹ * unipotent t := by
  have hd : latticeDiagonal (Real.sqrt q) = geodesicDiagonal q⁻¹ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [latticeDiagonal, geodesicDiagonal, Real.sqrt_inv]
  simpa [Real.sq_sqrt hq.le, hd] using
    (conjugacy_entries (Real.sqrt q) t (Real.sqrt_pos.2 hq).ne').2.2.2.2

def lowerDilation {F : Type*} [Ring F] (b : F) : Mat₂ F := !![1, 0; 0, b]

def upperDilation {F : Type*} [Ring F] (b : F) : Mat₂ F := !![b, 0; 0, 1]

def integralMatrix (A : Mat₂ ℚ) : Prop :=
  ∃ B : Mat₂ ℤ, A = B.map (Int.castRingHom ℚ)

theorem cover_dilation {F : Type*} [Field F] (M t : F) (b : ℕ) (hb : (b : F) ≠ 0) :
    lowerDilation (b : F) * latticeMatrix M t * lowerDilation ((b : F)⁻¹) =
      latticeMatrix M ((b : F) * t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerDilation, latticeMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp

theorem cover_dilation_integral (b : ℕ) (hb : b ≠ 0) (A : Mat₂ ℤ) :
    integralMatrix (upperDilation (b : ℚ) * A.map (Int.castRingHom ℚ) *
      upperDilation ((b : ℚ)⁻¹)) ↔ (b : ℤ) ∣ A 1 0 := by
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hentries :
      upperDilation (b : ℚ) * A.map (Int.castRingHom ℚ) *
        upperDilation ((b : ℚ)⁻¹) =
        !![(A 0 0 : ℚ), (b : ℚ) * (A 0 1 : ℚ);
          (A 1 0 : ℚ) / (b : ℚ), (A 1 1 : ℚ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp [upperDilation, div_eq_mul_inv]
    field_simp
  rw [hentries]
  constructor
  · rintro ⟨B, hB⟩
    have h := congrArg (fun C : Mat₂ ℚ => C 1 0) hB
    change (A 1 0 : ℚ) / b = (B 1 0 : ℚ) at h
    exact ⟨B 1 0, by exact_mod_cast ((div_eq_iff hbq).mp h).trans (mul_comm _ _)⟩
  · rintro ⟨k, hk⟩
    refine ⟨!![A 0 0, (b : ℤ) * A 0 1; k, A 1 1], ?_⟩
    have hkq : (A 1 0 : ℚ) = (b : ℚ) * (k : ℚ) := by exact_mod_cast hk
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hkq, hbq, mul_div_cancel_left₀]

theorem cover_dilation_intersection (p r : ℕ) (hp : p ≠ 0) (hr : r ≠ 0)
    (hpr : p.Coprime r) (A : Mat₂ ℤ) :
    (integralMatrix (upperDilation (p : ℚ) * A.map (Int.castRingHom ℚ) *
        upperDilation ((p : ℚ)⁻¹)) ∧
      integralMatrix (upperDilation (r : ℚ) * A.map (Int.castRingHom ℚ) *
        upperDilation ((r : ℚ)⁻¹))) ↔ ((p * r : ℕ) : ℤ) ∣ A 1 0 := by
  rw [cover_dilation_integral p hp, cover_dilation_integral r hr, Nat.cast_mul]
  have hc : IsCoprime (p : ℤ) (r : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using hpr)
  exact ⟨fun h => hc.mul_dvd h.1 h.2, fun h => ⟨(dvd_mul_right _ _).trans h,
    (dvd_mul_left _ _).trans h⟩⟩

/-- Normalized homogeneous coordinates on a projective line. -/
def projectiveCoordinates (F : Type*) [Zero F] [One F] : Option F → F × F
  | none => (1, 0)
  | some x => (x, 1)

theorem projectiveCoordinates_normalization {F : Type*} [Field F] (x y : F)
    (h : x ≠ 0 ∨ y ≠ 0) :
    ∃! point : Option F, ∃ scalar : F, scalar ≠ 0 ∧
      (x, y) = (scalar * (projectiveCoordinates F point).1,
        scalar * (projectiveCoordinates F point).2) := by
  by_cases hy : y = 0
  · refine ⟨none, ⟨x, h.resolve_right (fun hne => hne hy), by simp [projectiveCoordinates, hy]⟩, ?_⟩
    rintro (_ | a) ⟨s, hs, hsxy⟩
    · rfl
    · have hzero : s = 0 := by
        simpa [projectiveCoordinates, hy, eq_comm] using (congrArg Prod.snd hsxy)
      exact (hs hzero).elim
  · refine ⟨some (x / y), ⟨y, hy, ?_⟩, ?_⟩
    · simp [projectiveCoordinates, hy, div_eq_mul_inv, mul_left_comm]
    · rintro (_ | a) ⟨s, hs, hsxy⟩
      · have hzero : y = 0 := by simpa [projectiveCoordinates] using (congrArg Prod.snd hsxy)
        exact (hy hzero).elim
      · have hs' : y = s := by simpa [projectiveCoordinates] using congrArg Prod.snd hsxy
        subst s
        have hx : x = y * a := by simpa [projectiveCoordinates] using congrArg Prod.fst hsxy
        have ha : a = x / y := by
          apply (eq_div_iff hy).mpr
          simpa [mul_comm] using hx.symm
        simp [ha]

/-- Normalized projective choices at the two primes lift coordinatewise by CRT. -/
theorem four_cover_traces_crt (p r : ℕ) (hpr : p.Coprime r)
    (pointP : Option (ZMod p)) (pointR : Option (ZMod r)) :
    ∃! v : ZMod (p * r) × ZMod (p * r),
      ZMod.chineseRemainder hpr v.1 =
        ((projectiveCoordinates (ZMod p) pointP).1, (projectiveCoordinates (ZMod r) pointR).1) ∧
      ZMod.chineseRemainder hpr v.2 =
        ((projectiveCoordinates (ZMod p) pointP).2, (projectiveCoordinates (ZMod r) pointR).2) := by
  let crt := ZMod.chineseRemainder hpr
  let first := ((projectiveCoordinates (ZMod p) pointP).1, (projectiveCoordinates (ZMod r) pointR).1)
  let second := ((projectiveCoordinates (ZMod p) pointP).2, (projectiveCoordinates (ZMod r) pointR).2)
  change ∃! v : ZMod (p * r) × ZMod (p * r), crt v.1 = first ∧ crt v.2 = second
  refine ⟨(crt.symm first, crt.symm second), ⟨crt.apply_symm_apply _, crt.apply_symm_apply _⟩, ?_⟩
  intro v hv
  exact Prod.ext (crt.injective (hv.1.trans (crt.apply_symm_apply _).symm))
    (crt.injective (hv.2.trans (crt.apply_symm_apply _).symm))

theorem four_cover_traces_card (p r : ℕ) [NeZero p] [NeZero r] :
    Fintype.card (Option (ZMod p) × Option (ZMod r)) = (p + 1) * (r + 1) := by
  simp

theorem four_cover_traces_independent (p r : ℕ) [NeZero p] [NeZero r]
    (a : Option (ZMod p) → ℂ) (b : Option (ZMod r) → ℂ) :
    (∑ point : Option (ZMod p) × Option (ZMod r), a point.1 * b point.2) =
      (∑ point, a point) * ∑ point, b point := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]

def coverPrimitiveDeterminant (d e : ℕ) : ℕ :=
  (d / d.gcd e) * (e / d.gcd e)

theorem four_cover_traces_relative (d e : ℕ) (hd : 0 < d) :
    (d / d.gcd e).Coprime (e / d.gcd e) ∧
      coverPrimitiveDeterminant d e * (d.gcd e) ^ 2 = d * e := by
  refine ⟨Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left e hd), ?_⟩
  unfold coverPrimitiveDeterminant
  rw [pow_two, mul_mul_mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left d e),
    Nat.div_mul_cancel (Nat.gcd_dvd_right d e)]

def primitiveRelativeDiagonal (d e : ℕ) : Mat₂ ℤ :=
  !![((e / d.gcd e : ℕ) : ℤ), 0; 0, ((d / d.gcd e : ℕ) : ℤ)]

theorem four_cover_traces_relative_matrix (d e : ℕ) (hd : 0 < d) :
    let A := primitiveRelativeDiagonal d e
    ((d.gcd e : ℕ) : ℤ) • A = !![(e : ℤ), 0; 0, (d : ℤ)] ∧
    IsCoprime (A 0 0) (A 1 1) ∧
    A.det = ((d * e / (d.gcd e) ^ 2 : ℕ) : ℤ) := by
  have h := four_cover_traces_relative d e hd
  have hd' := Nat.div_mul_cancel (Nat.gcd_dvd_left d e)
  have he' := Nat.div_mul_cancel (Nat.gcd_dvd_right d e)
  have hg : (d.gcd e) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.gcd_pos_of_pos_left e hd).ne'
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [primitiveRelativeDiagonal, Matrix.smul_apply] <;>
      exact_mod_cast (mul_comm _ _).trans (by first | exact hd' | exact he')
  · change IsCoprime ((e / d.gcd e : ℕ) : ℤ) ((d / d.gcd e : ℕ) : ℤ)
    exact Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using h.1.symm)
  · rw [Matrix.det_fin_two]
    change ((e / d.gcd e : ℕ) : ℤ) * ((d / d.gcd e : ℕ) : ℤ) - 0 * 0 =
      ((d * e / (d.gcd e) ^ 2 : ℕ) : ℤ)
    have hquot : d * e / (d.gcd e) ^ 2 = coverPrimitiveDeterminant d e := by
      rw [← h.2, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hg)]
    rw [mul_zero, sub_zero, hquot, coverPrimitiveDeterminant, Nat.cast_mul, mul_comm]

theorem four_cover_traces (p r d : ℕ) (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hd : d ∣ p * r) :
    d = 1 ∨ d = p ∨ d = r ∨ d = p * r := by
  have hsub := Nat.primeFactors_mono hd (mul_ne_zero hp.ne_zero hr.ne_zero)
  rw [Nat.primeFactors_mul hp.ne_zero hr.ne_zero, hp.primeFactors, hr.primeFactors] at hsub
  have hsf : Squarefree (p * r) :=
    (Nat.squarefree_mul ((Nat.coprime_primes hp hr).2 hpr)).2
      ⟨hp.squarefree, hr.squarefree⟩
  have hprod := Nat.prod_primeFactors_of_squarefree (hsf.squarefree_of_dvd hd)
  have hcases :
      d.primeFactors = ∅ ∨ d.primeFactors = {p} ∨ d.primeFactors = {r} ∨
        d.primeFactors = {p, r} := by
    by_cases hP : p ∈ d.primeFactors <;> by_cases hR : r ∈ d.primeFactors
    · exact Or.inr (Or.inr (Or.inr (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
                                     ; grind)))
    · exact Or.inr (Or.inl (by ext x; simp only [Finset.mem_singleton]; grind))
    · exact Or.inr (Or.inr (Or.inl (by ext x; simp only [Finset.mem_singleton]; grind)))
    · exact Or.inl (by ext x; simp only [Finset.notMem_empty, iff_false]; grind)
  rcases hcases with h | h | h | h <;> rw [h] at hprod
  · exact Or.inl (by simpa using hprod.symm)
  · exact Or.inr (Or.inl (by simpa using hprod.symm))
  · exact Or.inr (Or.inr (Or.inl (by simpa using hprod.symm)))
  · exact Or.inr (Or.inr (Or.inr (by simpa [hpr] using hprod.symm)))

def aliasFiber (T : ℕ) (d q nu : ℤ) : Finset ℤ :=
  (Finset.Icc (-(T : ℤ)) (T : ℤ)).filter (fun t => d ∣ q * nu + t)

def aliasFrequencyPairs (N T : ℕ) (d q : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(N : ℤ)) (N : ℤ)).product (Finset.Icc (-(T : ℤ)) (T : ℤ))).filter
    fun x => d ∣ q * x.1 + x.2

private theorem aliasFiber_card (T : ℕ) (d q nu : ℤ) (hd : 0 < d) :
    ((aliasFiber T d q nu).card : ℝ) ≤ 1 + 2 * (T : ℝ) / (d : ℝ) := by
  classical
  let s := aliasFiber T d q nu
  by_cases hs : s.Nonempty
  · let t₀ := s.min' hs
    have ht₀ : t₀ ∈ s := Finset.min'_mem s hs
    have ht₀bounds := Finset.mem_Icc.mp (Finset.mem_filter.mp ht₀).1
    have ht₀dvd := (Finset.mem_filter.mp ht₀).2
    let quot : ℤ → ℤ := fun t => (t - t₀) / d
    have hmul {t : ℤ} (ht : t ∈ s) : quot t * d = t - t₀ := by
      have htdiv := (Finset.mem_filter.mp ht).2
      have hh := dvd_sub htdiv ht₀dvd
      have hdifference : d ∣ t - t₀ := by simpa [add_sub_add_left_eq_sub] using hh
      exact Int.ediv_mul_cancel hdifference
    have hmaps : Set.MapsTo quot s (Finset.Icc (0 : ℤ) (2 * (T : ℤ) / d) : Finset ℤ) := by
      intro t ht
      have ht' : t ∈ s := ht
      have htbound := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht').1).2
      have hmin := s.min'_le t ht'
      change quot t ∈ Finset.Icc (0 : ℤ) (2 * (T : ℤ) / d)
      apply Finset.mem_Icc.mpr
      constructor
      · exact Int.ediv_nonneg (by omega) hd.le
      · change (t - t₀) / d ≤ _
        exact Int.ediv_le_ediv hd (by omega)
    have hinj : Set.InjOn quot s := by
      intro x hx y hy hxy
      have h := congrArg (· * d) hxy
      rw [hmul hx, hmul hy] at h
      omega
    have hcard := Finset.card_le_card_of_injOn quot hmaps hinj
    let a : ℤ := 2 * (T : ℤ) / d
    have ha : 0 ≤ a := Int.ediv_nonneg (by positivity) hd.le
    have hcast : ((s.card : ℕ) : ℝ) ≤ (a : ℝ) + 1 := by
      have hcard' : (s.card : ℤ) ≤ a + 1 := by
        have hcardI := Int.card_Icc_of_le (a := 0) (b := a) (by omega)
        have hcastBound : (s.card : ℤ) ≤ ((Finset.Icc (0 : ℤ) a).card : ℤ) :=
          Int.ofNat_le.mpr hcard
        rw [hcardI, sub_zero] at hcastBound
        exact hcastBound
      exact_mod_cast hcard'
    have had : (a : ℝ) ≤ 2 * (T : ℝ) / (d : ℝ) := by
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd
      apply (le_div_iff₀ hdR).mpr
      have hh : a * d ≤ 2 * (T : ℤ) := Int.ediv_mul_le _ hd.ne'
      exact_mod_cast hh
    change (s.card : ℝ) ≤ _
    linarith
  · simp only [Finset.not_nonempty_iff_eq_empty] at hs
    change (s.card : ℝ) ≤ _
    rw [hs]
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    simp
    positivity

theorem alias_divisibility_count (N T : ℕ) (d q : ℤ) (hd : 0 < d) :
    ((aliasFrequencyPairs N T d q).card : ℝ) ≤
      (2 * (N : ℝ) + 1) * (1 + 2 * (T : ℝ) / (d : ℝ)) := by
  classical
  let ns := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let fiberPairs := ns.sigma (aliasFiber T d q)
  let forget : Sigma (fun _ : ℤ => ℤ) → ℤ × ℤ := fun z => (z.1, z.2)
  have heq : fiberPairs.image forget = aliasFrequencyPairs N T d q := by
    ext i
    rcases i with ⟨nu, t⟩
    simp [fiberPairs, forget, ns, aliasFrequencyPairs, aliasFiber, and_assoc]
  have hinj : Function.Injective forget := by
    rintro ⟨a, b⟩ ⟨c, e⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  have hn : (ns.card : ℝ) = 2 * (N : ℝ) + 1 := by
    have h : (ns.card : ℤ) = (2 * (N : ℤ) + 1) := by
      simpa [ns, sub_neg_eq_add, two_mul, add_assoc, add_left_comm, add_comm] using
        (Int.card_Icc_of_le (a := -(N : ℤ)) (b := (N : ℤ)) (by omega))
    exact_mod_cast h
  rw [← heq, Finset.card_image_of_injective _ hinj, Finset.card_sigma, Nat.cast_sum]
  calc
    (∑ nu ∈ ns, ((aliasFiber T d q nu).card : ℝ)) ≤
        ∑ _nu ∈ ns, (1 + 2 * (T : ℝ) / (d : ℝ)) :=
      Finset.sum_le_sum (fun nu _ => aliasFiber_card T d q nu hd)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hn]

theorem alias_divisibility_count_weighted (N T : ℕ) (p r : ℕ) (q : ℤ)
    (hp : 0 < p) (hr : 0 < r) :
    (∑ d ∈ (p * r).divisors, Real.sqrt (d : ℝ) *
      ((aliasFrequencyPairs N T (d : ℤ) q).card : ℝ)) ≤
      (2 * (N : ℝ) + 1) * ∑ d ∈ (p * r).divisors,
        Real.sqrt (d : ℝ) * (1 + 2 * (T : ℝ) / (d : ℝ)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (Nat.mul_pos hp hr)
  have hdposZ : (0 : ℤ) < d := by exact_mod_cast hdpos
  have hbound := alias_divisibility_count N T (d : ℤ) q hdposZ
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [Int.cast_natCast] using hbound) (Real.sqrt_nonneg _)

theorem prime_pair_variance (P : Finset ℕ) (D : ℕ × ℕ → ℂ) :
    ∑ pr ∈ P.offDiag, ‖D pr‖ ≤
      Real.sqrt ((P.card * (P.card - 1) : ℕ) : ℝ) *
        Real.sqrt (∑ pr ∈ P.offDiag, ‖D pr‖ ^ 2) := by
  by_cases hP : P.Nonempty
  · have hcard : P.offDiag.card = P.card * (P.card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    rw [← hcard]
    have hsum :=
      Finset.sum_mul_sq_le_sq_mul_sq P.offDiag (fun _ => (1 : ℝ)) (fun pr => ‖D pr‖)
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    simpa using hsum
  · simp [Finset.not_nonempty_iff_eq_empty.mp hP]

theorem weighted_prime_pair_expansion (P rows : Finset ℕ) (w : ℕ → ℝ)
    (F : ℕ → ℕ → ℂ) :
    (∑ n ∈ rows, (w n : ℂ) * (‖∑ p ∈ P, F p n‖ ^ 2 : ℝ)) =
      ∑ p ∈ P, ∑ r ∈ P, ∑ n ∈ rows, (w n : ℂ) * (F p n * star (F r n)) := by
  classical
  calc
    _ = ∑ n ∈ rows, (w n : ℂ) * ((∑ p ∈ P, F p n) * ∑ r ∈ P, star (F r n)) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [← star_sum]
      simpa [mul_pow] using congrArg ((w n : ℂ) * ·) (RCLike.mul_conj (∑ p ∈ P, F p n)).symm
    _ = ∑ n ∈ rows, ∑ p ∈ P, ∑ r ∈ P, (w n : ℂ) * (F p n * star (F r n)) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      exact Finset.sum_comm

/-- Both the sample length and the number of long primes multiply the off-diagonal budget. -/
theorem prime_pair_variance_rescale (P longPrimes : Finset ℕ) (D : ℕ × ℕ → ℂ)
    (X : ℝ) (hX : 0 ≤ X) :
    (longPrimes.card : ℝ) * (∑ pr ∈ P.offDiag, ‖(X : ℂ) * D pr‖) ≤
      (longPrimes.card : ℝ) * X * Real.sqrt ((P.card * (P.card - 1) : ℕ) : ℝ) *
        Real.sqrt (∑ pr ∈ P.offDiag, ‖D pr‖ ^ 2) := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hX, ← Finset.mul_sum]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (prime_pair_variance P D)
      (mul_nonneg (show 0 ≤ (longPrimes.card : ℝ) by positivity) hX)

theorem prime_pair_variance_haar_budget (P longPrimes : Finset ℕ)
    (D Haar : ℕ × ℕ → ℂ) (X : ℝ) (hX : 0 ≤ X) :
    (longPrimes.card : ℝ) *
      (∑ pr ∈ P.offDiag, ‖(X : ℂ) * (D pr + Haar pr)‖) ≤
      (longPrimes.card : ℝ) * X *
        (Real.sqrt ((P.card * (P.card - 1) : ℕ) : ℝ) *
          Real.sqrt (∑ pr ∈ P.offDiag, ‖D pr‖ ^ 2) +
        ∑ pr ∈ P.offDiag, ‖Haar pr‖) := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hX, ← Finset.mul_sum]
  calc
    (longPrimes.card : ℝ) * (X * ∑ pr ∈ P.offDiag, ‖D pr + Haar pr‖) ≤
        (longPrimes.card : ℝ) * X * (∑ pr ∈ P.offDiag, (‖D pr‖ + ‖Haar pr‖)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun pr _ => norm_add_le _ _))
        (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (prime_pair_variance P D) le_rfl) (by positivity)

/-- Remove the positive gcd from an oriented integer pair with positive first coordinate. -/
theorem primitive_ray_index (d : ℕ) (k : ℤ) (hd : 0 < d) :
    ∃! z : ℕ × ℕ × ℤ, 0 < z.1 ∧ 0 < z.2.1 ∧
      z.2.1.Coprime z.2.2.natAbs ∧
      d = z.1 * z.2.1 ∧ k = (z.1 : ℤ) * z.2.2 := by
  let g := d.gcd k.natAbs
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hgD : g ∣ d := Nat.gcd_dvd_left _ _
  have hgK : (g : ℤ) ∣ k := Int.natAbs_dvd_natAbs.mp
    (by simpa only [Int.natAbs_natCast] using (Nat.gcd_dvd_right d k.natAbs))
  have hgm : g * (d / g) = d :=
    (mul_comm _ _).trans (Nat.div_mul_cancel hgD)
  have hgKmul : (g : ℤ) * (k / (g : ℤ)) = k :=
    (mul_comm _ _).trans (Int.ediv_mul_cancel hgK)
  have hd' : 0 < d / g := by
    exact Nat.div_pos (Nat.le_of_dvd hd hgD) hg
  have hc : (d / g).Coprime (k / (g : ℤ)).natAbs := by
    rw [Int.natAbs_ediv_of_dvd hgK, Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd hg
  refine ⟨(g, d / g, k / (g : ℤ)), ⟨hg, hd', hc, hgm.symm, hgKmul.symm⟩, ?_⟩
  rintro ⟨g', d', k'⟩ ⟨_, _, hc', hD, hK⟩
  change d = g' * d' at hD
  change k = (g' : ℤ) * k' at hK
  have hg' : g' = g := by
    change g' = d.gcd k.natAbs
    rw [hD, hK, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left, hc'.gcd_eq_one, mul_one]
  subst g'
  have hdeq : d' = d / g := mul_left_cancel₀ hg.ne' (hD.symm.trans hgm.symm)
  have hgZ : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hkeq : k' = k / (g : ℤ) := mul_left_cancel₀ hgZ (hK.symm.trans hgKmul.symm)
  exact Prod.ext rfl (Prod.ext hdeq hkeq)

/-- Match the numerator of the rational center to the primitive ray's signed coordinate. -/
theorem primitive_ray_center (d : ℕ) (t q k : ℤ) (hq : q ≠ 0)
    (hcop : Int.gcd (d : ℤ) q = 1) :
    let s := t * (d : ℤ) + q * k
    (t * (d : ℤ) - s) / q = -k ∧ Int.gcd (d : ℤ) s = Int.gcd (d : ℤ) k := by
  dsimp only
  constructor
  · have h : t * (d : ℤ) - (t * (d : ℤ) + q * k) = q * -k := by ring
    rw [h]
    exact Int.mul_ediv_cancel_left (-k) hq
  · rw [mul_comm t, Int.gcd_mul_left_add_right]
    rw [mul_comm q]
    exact Int.gcd_mul_left_right_of_gcd_eq_one hcop

theorem primitive_ray_center_real (d : ℕ) (t q : ℝ) (k : ℤ)
    (hd : 0 < d) (hq : q ≠ 0) :
    let s := t * (d : ℝ) + q * (k : ℝ)
    (t * (d : ℝ) - s) / q = -(k : ℝ) ∧
      t - q * (-(k : ℝ)) / (d : ℝ) = s / (d : ℝ) := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  dsimp only
  constructor <;> field_simp <;> ring

theorem primitive_ray_scalar (q M : ℝ) (hq : q = M ^ 2) (hM : M ≠ 0)
    (d : ℕ) (hd : 0 < d) :
    q / (M * (d : ℝ)) = 1 / ((d : ℝ) / M) := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [hq]
  field_simp

end FareyGoldbach.HorocycleSemiprimeSpectrum.Finite

namespace FareyGoldbach.HorocycleSemiprimeSpectrum.Finite

noncomputable section

open FareyGoldbach.HorocycleMoebiusBalanced.Sieve
open FareyGoldbach.HorocycleMoebiusBalanced.Arithmetic

/-- The support of the truncated upper Möbius transform. -/
theorem selberg_coeff_off_cutoff (s : BoundingSieve) {Q v : ℕ} (hv : Q < v) :
    selbergCoeff s Q v = 0 := by
  unfold selbergCoeff upperMobius
  rw [Finset.sum_eq_zero, zero_div]
  intro u hu
  by_cases h : v ∣ u
  · have hpos := Nat.pos_of_mem_divisors hu
    have hlt := hv.trans_le (Nat.le_of_dvd hpos h)
    simp [h, selbergTarget, not_le_of_gt hlt]
  · simp [h]

/-- The transform, density and normalization of the truncated Selberg square. -/
theorem selberg_density (s : BoundingSieve) {Q : ℕ} (hQ : 1 ≤ Q) :
    selbergCoeff s Q 1 = 1 ∧
    s.mainSum (BoundingSieve.lambdaSquared (selbergCoeff s Q)) = 1 / selbergMass s Q ∧
    (∀ v, v ∣ s.prodPrimes → |selbergCoeff s Q v| ≤ 1) ∧
    (∀ u ∈ s.prodPrimes.divisors,
      ∑ v ∈ s.prodPrimes.divisors.filter (fun v => u ∣ v),
        s.nu v * selbergCoeff s Q v = selbergTarget s Q u) :=
  ⟨selbergCoeff_one s hQ, selberg_density_exact s hQ,
    fun _ hv => abs_selbergCoeff_le_one s hQ hv,
    fun _ hu => selbergCoeff_upper_transform s Q hu⟩

theorem selberg_pair_budget (s : BoundingSieve) (Q : ℕ) :
    let C := s.prodPrimes.divisors.filter (· ≤ Q)
    (C ×ˢ C).card ≤ Q ^ 2 ∧
      ∀ vw ∈ C ×ˢ C, vw.1.lcm vw.2 ≤ Q ^ 2 := by
  dsimp only
  have hC : (s.prodPrimes.divisors.filter (· ≤ Q)).card ≤ Q := by
    simpa using Finset.card_le_card (show s.prodPrimes.divisors.filter (· ≤ Q) ⊆
        Finset.Icc 1 Q from fun v hv => by
      obtain ⟨hd, hb⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hb⟩)
  constructor
  · rw [Finset.card_product, pow_two]
    exact Nat.mul_le_mul hC hC
  · intro vw h
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp h
    obtain ⟨hd₁, hb₁⟩ := Finset.mem_filter.mp h₁
    obtain ⟨hd₂, hb₂⟩ := Finset.mem_filter.mp h₂
    rw [pow_two]
    exact (Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors hd₁)
      (Nat.pos_of_mem_divisors hd₂)) (Nat.lcm_dvd_mul _ _)).trans (Nat.mul_le_mul hb₁ hb₂)

/-- Sum a supplied uniform sampling error against the Selberg pair coefficients. -/
theorem selberg_sampling_error (s : BoundingSieve) {Q : ℕ} (hQ : 1 ≤ Q)
    (sample main : ℕ → ℝ) (E : ℝ) (hE : 0 ≤ E)
    (h : ∀ l, l ≤ Q ^ 2 → |sample l - main l| ≤ E) :
    let C := s.prodPrimes.divisors.filter (· ≤ Q)
    |∑ vw ∈ C ×ˢ C, selbergCoeff s Q vw.1 * selbergCoeff s Q vw.2 *
      (sample (vw.1.lcm vw.2) - main (vw.1.lcm vw.2))| ≤ (Q : ℝ)^2 * E := by
  dsimp only
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _vw ∈ (s.prodPrimes.divisors.filter (· ≤ Q)) ×ˢ
        (s.prodPrimes.divisors.filter (· ≤ Q)), E := by
      apply Finset.sum_le_sum
      intro vw hvw
      obtain ⟨hv, hw⟩ := Finset.mem_product.mp hvw
      have hb₁ := abs_selbergCoeff_le_one s hQ (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hv).1)
      have hb₂ := abs_selbergCoeff_le_one s hQ (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hw).1)
      rw [abs_mul, abs_mul]
      have hm : |selbergCoeff s Q vw.1| * |selbergCoeff s Q vw.2| ≤ 1 := by
        simpa using mul_le_mul hb₁ hb₂ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      simpa using mul_le_mul hm (h _ ((selberg_pair_budget s Q).2 vw hvw)) (abs_nonneg _) zero_le_one
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hc := (selberg_pair_budget s Q).1
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hE

/-- The two Poisson variables after removing the common gcd. -/
theorem gcd_completion (b₁ b₂ m₁ m₂ : ℕ) (hb₁ : 0 < b₁) (hm₁ : 0 < m₁) :
    let g := (b₁ * m₁).gcd (b₂ * m₂)
    let g₁ := g.gcd b₁
    let g₂ := g.gcd b₂
    let r := b₁ / g₁
    let v := b₂ / g₂
    let U := (b₁ * m₁) / g
    let V := (b₂ * m₂) / g
    g / g₁ ∣ m₁ ∧ g / g₂ ∣ m₂ ∧
    U = r * (m₁ / (g / g₁)) ∧ V = v * (m₂ / (g / g₂)) ∧
    v ∣ V ∧ r.Coprime V := by
  dsimp only
  set g := (b₁ * m₁).gcd (b₂ * m₂)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hb₁ hm₁)
  have h₁ : g ∣ b₁ * m₁ := Nat.gcd_dvd_left _ _
  have h₂ : g ∣ b₂ * m₂ := Nat.gcd_dvd_right _ _
  have hc₁ := (bilinear_factor_dvd g b₁ m₁ hg).mp h₁
  have hc₂ := (bilinear_factor_dvd g b₂ m₂ hg).mp h₂
  have hsplit (b m : ℕ) (hc : g / g.gcd b ∣ m) :
      (b * m) / g = (b / g.gcd b) * (m / (g / g.gcd b)) := by
    apply Nat.div_eq_of_eq_mul_left hg
    calc
      b * m = (g.gcd b * (b / g.gcd b)) * ((g / g.gcd b) * (m / (g / g.gcd b))) := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right g b), Nat.mul_div_cancel' hc]
      _ = (g.gcd b * (g / g.gcd b)) * ((b / g.gcd b) * (m / (g / g.gcd b))) := by ac_rfl
      _ = _ := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left g b), mul_comm]
  have hs₁ := hsplit b₁ m₁ hc₁
  have hs₂ := hsplit b₂ m₂ hc₂
  have hU : b₁ / g.gcd b₁ ∣ (b₁*m₁)/g := ⟨_, hs₁⟩
  exact ⟨hc₁, hc₂, hs₁, hs₂, ⟨_, hs₂⟩, (Nat.coprime_div_gcd_div_gcd hg).of_dvd_left hU⟩

/-- The determinant equation gives the inverse of the product in every residue ring. -/
theorem gcd_completion_inverse (V : ℕ) [NeZero V] (r A₀ B₀ D₀ : ℤ)
    (h : r * A₀ * D₀ - B₀ * V = 1) :
    (r : ZMod V) * (A₀ : ZMod V) * (D₀ : ZMod V) = 1 := by
  have hc := congrArg (fun n : ℤ => (n : ZMod V)) h
  simpa using hc

theorem gcd_completion_split_inverse (V : ℕ) [NeZero V] (r a : (ZMod V)ˣ)
    (D₀ : ZMod V) (h : (r : ZMod V) * (a : ZMod V) * D₀ = 1) :
    D₀ = (r⁻¹ : (ZMod V)ˣ) * (a⁻¹ : (ZMod V)ˣ) := by
  have hr : ((r⁻¹ : (ZMod V)ˣ) : ZMod V) * (r : ZMod V) = 1 := r.inv_mul
  have ha : ((a⁻¹ : (ZMod V)ˣ) : ZMod V) * (a : ZMod V) = 1 := a.inv_mul
  calc
    D₀ = (((r⁻¹ : (ZMod V)ˣ) : ZMod V) * (r : ZMod V)) *
      (((a⁻¹ : (ZMod V)ˣ) : ZMod V) * (a : ZMod V)) * D₀ := by rw [hr, ha, one_mul, one_mul]
    _ = ((r⁻¹ : (ZMod V)ˣ) : ZMod V) * ((a⁻¹ : (ZMod V)ˣ) : ZMod V) *
        ((r : ZMod V) * (a : ZMod V) * D₀) := by ac_rfl
    _ = _ := by rw [h, mul_one]

theorem gcd_completion_mod_one (a : ZMod 1) : a = 0 := Subsingleton.elim _ _

/-- Positive multiples up to a natural upper endpoint, with the empty case included. -/
theorem p22_card_positive_multiples (X d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 X).filter (fun n => d ∣ n)).card = X / d := by
  have heq : (Finset.Icc 1 X).filter (fun n => d ∣ n) =
      (Finset.Icc 1 (X/d)).image (fun k => d*k) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hnI, k, rfl⟩ := Finset.mem_filter.mp hn
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hnI
      have hk : 1 ≤ k := by
        by_contra! h
        have hkzero : k = 0 := by omega
        simp [hkzero] at hlo
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk,
        (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hhi)⟩, rfl⟩
    · intro hn
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd hlo,
        by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hhi⟩, dvd_mul_right _ _⟩
  simp [heq, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h)]

theorem gcd_eq_totient_divisor_sum (v n : ℕ) :
    v.gcd n = ∑ d ∈ (v.gcd n).divisors, d.totient := (Nat.sum_totient _).symm

/-- The all-positive-multiple Ramanujan bound with the original modulus restriction. -/
theorem ramanujan_divisibility (c : ℕ → ℂ) (X v n : ℕ) (hv : 0 < v) (hn : n ≠ 0)
    (hformula : ∀ V ∈ Finset.Icc 1 X, c V = ∑ d ∈ (V.gcd n).divisors,
      (d : ℂ) * (ArithmeticFunction.moebius (V/d) : ℂ)) :
    ∑ V ∈ (Finset.Icc 1 X).filter (fun V => v ∣ V), ‖c V‖ ≤
      (X : ℝ) / v * (v.gcd n : ℕ) * n.divisors.card := by
  have hterm (V : ℕ) (hV : V ∈ (Finset.Icc 1 X).filter (fun V => v ∣ V)) :
      ‖c V‖ ≤ ∑ d ∈ n.divisors, if d ∣ V then (d : ℝ) else 0 := by
    have hVi := (Finset.mem_filter.mp hV).1
    rw [hformula V hVi]
    refine (norm_sum_le _ _).trans ?_
    have heq : (V.gcd n).divisors = n.divisors.filter (fun d => d ∣ V) := by
      ext d
      have hVnz : V ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hVi).1
      simp [Nat.mem_divisors, Nat.dvd_gcd_iff, Nat.gcd_ne_zero_left hVnz, hn, and_comm]
    rw [heq, Finset.sum_filter]
    refine Finset.sum_le_sum fun d hd => ?_
    by_cases hdV : d ∣ V
    · simp only [hdV, ite_true, norm_mul, Complex.norm_natCast]
      have hm : ‖(ArithmeticFunction.moebius (V/d) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast (show |ArithmeticFunction.moebius (V/d)| ≤ 1 from
          ArithmeticFunction.abs_moebius_le_one)
      simpa using mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    · simp [hdV]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_comm]
  calc
      _ = ∑ d ∈ n.divisors, (d : ℝ) * (X / v.lcm d : ℕ) := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [← Finset.sum_filter, Finset.filter_filter]
        simp only [← Nat.lcm_dvd_iff, Finset.sum_const, nsmul_eq_mul]
        rw [p22_card_positive_multiples X (v.lcm d) (Nat.lcm_pos hv (Nat.pos_of_mem_divisors hd))]
        ring
      _ ≤ ∑ _d ∈ n.divisors, (X : ℝ) / v * (v.gcd n : ℕ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hdpos := Nat.pos_of_mem_divisors hd
        have hlr : (0 : ℝ) < v.lcm d := by exact_mod_cast Nat.lcm_pos hv hdpos
        have hvr : (0 : ℝ) < v := by exact_mod_cast hv
        have hg : (v.gcd d : ℝ) * (v.lcm d : ℝ) = (v : ℝ) * d := by
          exact_mod_cast Nat.gcd_mul_lcm v d
        calc
          _ ≤ (d : ℝ) * ((X : ℝ) / (v.lcm d : ℕ)) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            apply (le_div_iff₀ hlr).mpr
            exact_mod_cast Nat.div_mul_le_self X (v.lcm d)
          _ = (X : ℝ) / v * (v.gcd d : ℕ) := by
            field_simp
            nlinarith [congrArg (fun s : ℝ => (X : ℝ) * s) hg]
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n hv)
              (Nat.dvd_gcd (Nat.gcd_dvd_left v d) ((Nat.gcd_dvd_right v d).trans
                (Nat.dvd_of_mem_divisors hd)))
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- An exactly uniform harmonic bound on any proportional positive interval. -/
theorem p22_proportional_harmonic (L U C : ℕ) (hL : 0 < L) (hU : U ≤ C * L) :
    ∑ m ∈ Finset.Icc L U, (1 : ℝ) / m ≤ C := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  calc
    _ ≤ ∑ _m ∈ Finset.Icc L U, (1 : ℝ) / L := by
      refine Finset.sum_le_sum fun m hm => ?_
      exact one_div_le_one_div_of_le hLr (by exact_mod_cast (Finset.mem_Icc.mp hm).1)
    _ ≤ (U : ℝ) * (1 / L) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.Icc L U).card ≤ U := by
        rw [Nat.card_Icc]
        omega
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ (C : ℝ) * (L : ℝ) * (1 / L) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hU) (by positivity)
    _ = C := by field_simp

theorem ramanujan_harmonic (L U C n : ℕ) (hL : 0 < L) (hU : U ≤ C * L) (hn : n ≠ 0) :
    ∑ v ∈ Finset.Icc L U, (v.gcd n : ℝ) / v ≤ (C : ℝ) * n.divisors.card := by
  have hrewrite (v : ℕ) (hv : v ∈ Finset.Icc L U) :
      (v.gcd n : ℝ) / v = ∑ d ∈ n.divisors, if d ∣ v then (d.totient : ℝ) / v else 0 := by
    have hEq : (v.gcd n).divisors = n.divisors.filter (fun d => d ∣ v) := by
      ext d
      have hv0 : v ≠ 0 := (hL.trans_le (Finset.mem_Icc.mp hv).1).ne'
      simp [Nat.mem_divisors, Nat.dvd_gcd_iff, Nat.gcd_ne_zero_left hv0, hn, and_comm]
    rw [← Finset.sum_filter, ← hEq, ← Finset.sum_div]
    exact congrArg (fun x : ℝ => x / v) (by exact_mod_cast gcd_eq_totient_divisor_sum v n)
  calc
    _ = ∑ v ∈ Finset.Icc L U, ∑ d ∈ n.divisors, if d ∣ v then (d.totient : ℝ) / v else 0 :=
      Finset.sum_congr rfl hrewrite
    _ = ∑ d ∈ n.divisors, ∑ v ∈ (Finset.Icc L U).filter (fun v => d ∣ v), (d.totient : ℝ) / v := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ _d ∈ n.divisors, (C : ℝ) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd0 := Nat.pos_of_mem_divisors hd
      have hLr : (0 : ℝ) < L := by exact_mod_cast hL
      have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
      have hcard : (((Finset.Icc L U).filter (fun v => d ∣ v)).card : ℝ) ≤ (U : ℝ) / d := by
        have hc := Finset.card_le_card (show (Finset.Icc L U).filter (fun v => d ∣ v) ⊆
            (Finset.Icc 1 U).filter (fun v => d ∣ v) from fun v hv => by
          obtain ⟨hm, hv⟩ := Finset.mem_filter.mp hv
          obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hL.trans_le hlo, hhi⟩, hv⟩)
        rw [p22_card_positive_multiples U d hd0] at hc
        apply (le_div_iff₀ hdr).mpr
        exact_mod_cast (Nat.mul_le_mul_right d hc).trans (Nat.div_mul_le_self U d)
      calc
        _ ≤ ∑ _v ∈ (Finset.Icc L U).filter (fun v => d ∣ v), (d : ℝ) / L := by
          refine Finset.sum_le_sum fun v hv => ?_
          exact div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.totient_le d) hLr
            (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1)
        _ ≤ (U : ℝ) / d * (d / L) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (U : ℝ) / L := by field_simp
        _ ≤ C := (div_le_iff₀ hLr).mpr (by exact_mod_cast hU)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The conductor factors are the two gcds and are uniquely determined. -/
theorem allocated_divisor (r v w : ℕ) (hc : r.Coprime v)
    (hw : w ^ 2 ∣ r * v) :
    let w₁ := w.gcd r
    let w₂ := w.gcd v
    w = w₁ * w₂ ∧ w₁ ^ 2 ∣ r ∧ w₂ ^ 2 ∣ v ∧
      ∀ a b : ℕ, w = a * b → a ^ 2 ∣ r → b ^ 2 ∣ v → a = w₁ ∧ b = w₂ := by
  dsimp only
  have hwrv : w ∣ r * v := (by simp [pow_two] : w ∣ w ^ 2).trans hw
  have hwr := ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).mpr hwrv).symm
  have h1v := hc.of_dvd_left (Nat.gcd_dvd_right w r)
  have h2r := hc.symm.of_dvd_left (Nat.gcd_dvd_right w v)
  have hleft : (w.gcd r) ^ 2 ∣ r := (h1v.pow_left 2).dvd_of_dvd_mul_right
    ((pow_dvd_pow_of_dvd (Nat.gcd_dvd_left w r) 2).trans hw)
  have hright : (w.gcd v) ^ 2 ∣ v := (h2r.pow_left 2).dvd_of_dvd_mul_right
    (by rw [mul_comm]; exact (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left w v) 2).trans hw)
  refine ⟨hwr, hleft, hright, ?_⟩
  intro a b hab ha hb
  have ha' : a ∣ r := (by simp [pow_two] : a ∣ a ^ 2).trans ha
  have hb' : b ∣ v := (by simp [pow_two] : b ∣ b ^ 2).trans hb
  constructor
  · rw [hab, mul_comm, Nat.gcd_mul_of_coprime_of_dvd (hc.symm.of_dvd_left hb') ha']
  · rw [hab, Nat.gcd_mul_of_coprime_of_dvd (hc.of_dvd_left ha') hb']

theorem allocate_stripped_divisor {r v w₁ w₂ e j : ℕ}
    (he : e ∣ j.gcd ((r / w₁ ^ 2) * (v / w₂ ^ 2))) :
    ∃ e₁ e₂ : ℕ, e = e₁ * e₂ ∧ e₁ ∣ r / w₁ ^ 2 ∧ e₂ ∣ v / w₂ ^ 2 := by
  obtain ⟨e₁, e₂, h₁, h₂, heq⟩ := divisor_allocate (he.trans (Nat.gcd_dvd_right _ _))
  exact ⟨e₁, e₂, heq, h₁, h₂⟩

/-- The two stripped factors reproduce the level divided by the square of the conductor. -/
theorem allocated_divisor_stripped_modulus {r v w₁ w₂ : ℕ}
    (h₁ : w₁^2 ∣ r) (h₂ : w₂^2 ∣ v) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    (r*v) / (w₁*w₂)^2 = (r/w₁^2)*(v/w₂^2) := by
  rw [mul_pow]
  apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos (pow_pos hw₁ _) (pow_pos hw₂ _))
  calc
    r*v = (w₁^2 * (r/w₁^2)) * (w₂^2 * (v/w₂^2)) := by
      rw [Nat.mul_div_cancel' h₁, Nat.mul_div_cancel' h₂]
    _ = _ := by ac_rfl

theorem allocated_divisor_sqrt_gcd_bound (j L : ℕ) (hj : j ≠ 0) :
    Real.sqrt (j.gcd L : ℝ) ≤
      ∑ e ∈ j.divisors.filter (fun e => e ∣ L), Real.sqrt e := by
  have hmem : j.gcd L ∈ j.divisors.filter (fun e => e ∣ L) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hj⟩, Nat.gcd_dvd_right _ _⟩
  exact Finset.single_le_sum (f := fun e : ℕ => Real.sqrt e)
    (fun _ _ => Real.sqrt_nonneg _) hmem

/-- The cardinality bound for one allocation, before summing its conductor weights. -/
theorem allocated_divisor_pair_count (R V w₁ w₂ e₁ e₂ : ℕ)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (he₁ : 0 < e₁) (he₂ : 0 < e₂) :
    let S := (Finset.Icc 1 R).filter (fun r => w₁ ^ 2 * e₁ ∣ r)
    let T := (Finset.Icc 1 V).filter (fun v => w₂ ^ 2 * e₂ ∣ v)
    ((S ×ˢ T).card : ℝ) ≤ (R : ℝ) * V / ((w₁ : ℝ)^2 * (w₂ : ℝ)^2 * e₁ * e₂) := by
  dsimp only
  have hd₁ : 0 < w₁ ^ 2 * e₁ := Nat.mul_pos (pow_pos hw₁ _) he₁
  have hd₂ : 0 < w₂ ^ 2 * e₂ := Nat.mul_pos (pow_pos hw₂ _) he₂
  rw [Finset.card_product, p22_card_positive_multiples R _ hd₁,
    p22_card_positive_multiples V _ hd₂, Nat.cast_mul]
  have hdiv (X d : ℕ) (hd : 0 < d) : (↑(X / d) : ℝ) ≤ (X : ℝ) / d := by
    apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
    exact_mod_cast Nat.div_mul_le_self X d
  calc
    _ ≤ (R : ℝ) / (w₁ ^ 2 * e₁ : ℕ) * ((V : ℝ) / (w₂ ^ 2 * e₂ : ℕ)) :=
      mul_le_mul (hdiv R _ hd₁) (hdiv V _ hd₂) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by push_cast; ring

/-- Sum over the possible allocations of a single divisor to the two columns. -/
theorem allocated_divisor_allocation_count (R V a b e : ℕ)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < e) :
    let S := ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 V)).filter
      (fun rv => a^2 ∣ rv.1 ∧ b^2 ∣ rv.2 ∧ e ∣ (rv.1 / a^2) * (rv.2 / b^2))
    (S.card : ℝ) ≤ (e.divisors.card : ℝ) * ((R : ℝ) * V / ((a : ℝ)^2 * (b : ℝ)^2 * e)) := by
  dsimp only
  let box := fun d : ℕ => (Finset.Icc 1 R).filter (fun r => a^2*d ∣ r) ×ˢ
    (Finset.Icc 1 V).filter (fun v => b^2*(e/d) ∣ v)
  have hcover : ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 V)).filter
      (fun rv => a^2 ∣ rv.1 ∧ b^2 ∣ rv.2 ∧ e ∣ (rv.1 / a^2) * (rv.2 / b^2)) ⊆
      e.divisors.biUnion box := by
    intro rv hrv
    obtain ⟨hrv, har, hbv, hd⟩ := Finset.mem_filter.mp hrv
    obtain ⟨hr, hv⟩ := Finset.mem_product.mp hrv
    obtain ⟨d₁, d₂, h₁, h₂, hd'⟩ := divisor_allocate hd
    have hd₁ : d₁ ∣ e := ⟨d₂, hd'⟩
    have hd₂ : e / d₁ = d₂ := Nat.div_eq_of_eq_mul_left
      (Nat.pos_of_dvd_of_pos hd₁ he) (by simpa [Nat.mul_comm] using hd')
    have hr' : a^2*d₁ ∣ rv.1 := by
      have hc : a^2 * (rv.1 / a^2) = rv.1 := Nat.mul_div_cancel' har
      exact hc ▸ Nat.mul_dvd_mul_left (a^2) h₁
    have hv' : b^2*(e/d₁) ∣ rv.2 := by
      rw [hd₂]
      have hc : b^2 * (rv.2 / b^2) = rv.2 := Nat.mul_div_cancel' hbv
      exact hc ▸ Nat.mul_dvd_mul_left (b^2) h₂
    exact Finset.mem_biUnion.mpr ⟨d₁, Nat.mem_divisors.mpr ⟨hd₁, he.ne'⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hr, hr'⟩, Finset.mem_filter.mpr ⟨hv, hv'⟩⟩⟩
  calc
    _ ≤ ((e.divisors.biUnion box).card : ℝ) := by exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ d ∈ e.divisors, ((box d).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ e.divisors, (R : ℝ) * V / ((a : ℝ)^2 * (b : ℝ)^2 * e) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hdd := Nat.dvd_of_mem_divisors hd
      have hddpos := Nat.pos_of_mem_divisors hd
      have hdiv := Nat.div_pos (Nat.le_of_dvd he hdd) hddpos
      have hmul : (d : ℝ) * ((e / d : ℕ) : ℝ) = e := by exact_mod_cast Nat.mul_div_cancel' hdd
      exact (allocated_divisor_pair_count R V a b d (e/d) ha hb hddpos hdiv).trans_eq (by
        rw [mul_assoc ((a : ℝ)^2 * (b : ℝ)^2), hmul])
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem allocated_divisor_weight (R V w₁ w₂ e : ℝ)
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (he : 0 < e) :
    R * V / (w₁^2 * w₂^2 * e) * (w₁ * w₂ * Real.sqrt e) =
      R * V * (1 / w₁) * (1 / w₂) * (1 / Real.sqrt e) := by
  have hs : 0 < Real.sqrt e := Real.sqrt_pos.2 he
  field_simp
  rw [Real.sq_sqrt he.le]

/-- Sum the residual harmonic weights after a fixed-divisor allocation. -/
theorem allocated_divisor_harmonic_budget (J W₁ W₂ : Finset ℕ) (C : ℝ)
    (term : ℕ → ℕ → ℕ → ℝ) (τ : ℕ → ℝ)
    (hterm : ∀ e ∈ J, ∀ a ∈ W₁, ∀ b ∈ W₂,
      term e a b ≤ C * (τ e / Real.sqrt e) * (1 / (a : ℝ)) * (1 / (b : ℝ))) :
    (∑ e ∈ J, ∑ a ∈ W₁, ∑ b ∈ W₂, term e a b) ≤
      C * (∑ e ∈ J, τ e / Real.sqrt e) *
        (∑ a ∈ W₁, (1 : ℝ) / a) * (∑ b ∈ W₂, (1 : ℝ) / b) := by
  calc
    _ ≤ ∑ e ∈ J, ∑ a ∈ W₁, ∑ b ∈ W₂,
        C * (τ e / Real.sqrt e) * (1 / (a : ℝ)) * (1 / (b : ℝ)) := by
      exact Finset.sum_le_sum fun e he => Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
        hterm e he a ha b hb
    _ = ∑ e ∈ J, ∑ a ∈ W₁,
        C * (τ e / Real.sqrt e) * (1 / (a : ℝ)) * (∑ b ∈ W₂, (1 : ℝ) / b) := by
      simp_rw [Finset.mul_sum]
    _ = (∑ e ∈ J, ∑ a ∈ W₁,
        C * (τ e / Real.sqrt e) * (1 / (a : ℝ))) * (∑ b ∈ W₂, (1 : ℝ) / b) := by
      simp_rw [Finset.sum_mul]
    _ = (∑ e ∈ J, C * (τ e / Real.sqrt e)) * (∑ a ∈ W₁, (1 : ℝ) / a) *
        (∑ b ∈ W₂, (1 : ℝ) / b) := by
      have hfactor : (∑ e ∈ J, ∑ a ∈ W₁, C * (τ e / Real.sqrt e) * (1 / (a : ℝ))) =
          (∑ e ∈ J, C * (τ e / Real.sqrt e)) * (∑ a ∈ W₁, (1 : ℝ) / a) := by
        calc
          _ = ∑ e ∈ J, (C * (τ e / Real.sqrt e)) * (∑ a ∈ W₁, (1 : ℝ) / a) := by
            simp_rw [Finset.mul_sum]
          _ = _ := (Finset.sum_mul ..).symm
      rw [hfactor]
    _ = _ := by
      have hf : (∑ e ∈ J, C * (τ e / Real.sqrt e)) = C * ∑ e ∈ J, τ e / Real.sqrt e :=
        (Finset.mul_sum ..).symm
      rw [hf]

theorem allocated_divisor_truncated_harmonic (X : ℕ) :
    ∑ a ∈ Finset.Icc 1 X, (1 : ℝ) / a ≤ 1 + Real.log X := by
  have hset : (Finset.range X).image Nat.succ = Finset.Icc 1 X := by
    ext n
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨Nat.succ_pos _, Nat.succ_le_of_lt ha⟩
    · intro hn
      exact ⟨n-1, by omega, by omega⟩
  rw [← hset, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
  have h := harmonic_le_one_add_log X
  simpa [harmonic, Rat.cast_sum, one_div] using h

set_option maxHeartbeats 1500000 in
/-- The full finite harmonic budget for copied conductor/divisor incidences. -/
theorem allocated_divisor_aggregation (R V j : ℕ) :
    let term := fun e a b : ℕ =>
      (((((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 V)).filter
        (fun rv => a^2 ∣ rv.1 ∧ b^2 ∣ rv.2 ∧
          e ∣ (rv.1 / a^2) * (rv.2 / b^2))).card : ℕ) : ℝ) *
        (a * b * Real.sqrt e)
    (∑ e ∈ j.divisors, ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 V, term e a b) ≤
      (R : ℝ) * V * (∑ e ∈ j.divisors, (e.divisors.card : ℝ) / Real.sqrt e) *
        (1 + Real.log R) * (1 + Real.log V) := by
  dsimp only
  let term := fun e a b : ℕ =>
    ((((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 V)).filter
      (fun rv => a^2 ∣ rv.1 ∧ b^2 ∣ rv.2 ∧
        e ∣ (rv.1 / a^2) * (rv.2 / b^2))).card : ℝ) *
      (a * b * Real.sqrt e)
  have hterm : ∀ e ∈ j.divisors, ∀ a ∈ Finset.Icc 1 R, ∀ b ∈ Finset.Icc 1 V,
      term e a b ≤ ((R : ℝ) * V) * ((e.divisors.card : ℝ) / Real.sqrt e) *
        (1 / (a : ℝ)) * (1 / (b : ℝ)) := by
    intro e he a ha b hb
    have he' := Nat.pos_of_mem_divisors he
    have ha' := (Finset.mem_Icc.mp ha).1
    have hb' := (Finset.mem_Icc.mp hb).1
    calc
      _ ≤ (e.divisors.card : ℝ) * ((R : ℝ) * V / ((a : ℝ)^2 * (b : ℝ)^2 * e)) *
          (a * b * Real.sqrt e) := by
        exact mul_le_mul_of_nonneg_right (allocated_divisor_allocation_count R V a b e ha' hb' he')
          (by positivity)
      _ = _ := by
        rw [mul_assoc, allocated_divisor_weight _ _ _ _ _ (by exact_mod_cast Nat.ne_of_gt ha')
          (by exact_mod_cast Nat.ne_of_gt hb') (by exact_mod_cast he')]
        ring
  change (∑ e ∈ j.divisors, ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 V, term e a b) ≤ _
  apply (allocated_divisor_harmonic_budget j.divisors (Finset.Icc 1 R) (Finset.Icc 1 V)
    ((R : ℝ) * V) term (fun e => e.divisors.card) hterm).trans
  have hR := allocated_divisor_truncated_harmonic R
  have hV := allocated_divisor_truncated_harmonic V
  have hS : 0 ≤ ∑ e ∈ j.divisors, (e.divisors.card : ℝ) / Real.sqrt e :=
    Finset.sum_nonneg fun e _ => div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hbase : 0 ≤ (R : ℝ) * V * (∑ e ∈ j.divisors, (e.divisors.card : ℝ) / Real.sqrt e) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hS
  have hR₀ : 0 ≤ ∑ a ∈ Finset.Icc 1 R, (1 : ℝ) / a :=
    Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hV₀ : 0 ≤ ∑ b ∈ Finset.Icc 1 V, (1 : ℝ) / b :=
    Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hR hbase) hV hV₀
    (mul_nonneg hbase (hR₀.trans hR))

/-- There are at most `cap/q + 1` positive products in one residue class. -/
theorem centered_residue_product_count (cap q u : ℕ) :
    ((Finset.Icc 1 cap).filter (fun z => z % q = u)).card ≤ cap / q + 1 := by
  rw [← Finset.card_range (cap / q + 1)]
  apply Finset.card_le_card_of_injOn (fun z => z / q)
  · intro z hz
    have hz' := Finset.mem_filter.mp (show z ∈ (Finset.Icc 1 cap).filter _ from hz)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp hz'.1).2))
  · intro x hx y hy hxy
    change x / q = y / q at hxy
    have hx' := (Finset.mem_filter.mp (show x ∈ (Finset.Icc 1 cap).filter _ from hx)).2
    have hy' := (Finset.mem_filter.mp (show y ∈ (Finset.Icc 1 cap).filter _ from hy)).2
    calc
      x = x % q + q * (x / q) := (Nat.mod_add_div x q).symm
      _ = y % q + q * (y / q) := by rw [hx', hy', hxy]
      _ = y := Nat.mod_add_div y q

/-- Factor pairs over the residue class, counted through their product fibers. -/
theorem centered_residue_fibres (A q u D : ℕ) (hq : 0 < q)
    (hD : ∀ z ∈ (Finset.Icc 1 (4*A*q)).filter (fun z => z % q = u), z.divisors.card ≤ D) :
    (((Finset.Icc 1 A) ×ˢ (Finset.Icc q (4*q))).filter (fun an => (an.1 * an.2) % q = u)).card
      ≤ (4*A + 1) * D := by
  let S := ((Finset.Icc 1 A) ×ˢ (Finset.Icc q (4*q))).filter (fun an => (an.1 * an.2) % q = u)
  let T := (Finset.Icc 1 (4*A*q)).filter (fun z => z % q = u)
  let f : ℕ × ℕ → ℕ := fun an => an.1 * an.2
  have hmap : ∀ an ∈ S, f an ∈ T := by
    intro an han
    obtain ⟨hI, hres⟩ := Finset.mem_filter.mp han
    obtain ⟨ha, hn⟩ := Finset.mem_product.mp hI
    obtain ⟨ha₀, ha₁⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hn₀, hn₁⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha₀ (hq.trans_le hn₀), by
      change an.1 * an.2 ≤ 4 * A * q
      simpa [mul_assoc, mul_left_comm] using Nat.mul_le_mul ha₁ hn₁⟩, hres⟩
  change S.card ≤ _
  calc
    S.card = ∑ z ∈ T, (S.filter (fun an => f an = z)).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _z ∈ T, D := by
      refine Finset.sum_le_sum fun z hz => le_trans ?_ (hD z hz)
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro an han
        obtain ⟨_, hp⟩ := Finset.mem_filter.mp (show an ∈ S.filter _ from han)
        exact Nat.mem_divisors.mpr ⟨⟨an.2, hp.symm⟩,
          Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1⟩
      · intro an han bn hbn heq
        obtain ⟨has, ha⟩ := Finset.mem_filter.mp (show an ∈ S.filter _ from han)
        obtain ⟨_, hb⟩ := Finset.mem_filter.mp (show bn ∈ S.filter _ from hbn)
        have hpos := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp has).1).1).1
        apply Prod.ext heq
        apply Nat.eq_of_mul_eq_mul_left hpos
        have heq' : an.1 = bn.1 := heq
        have hprod : an.1 * an.2 = bn.1 * bn.2 := ha.trans hb.symm
        simpa only [← heq'] using hprod
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply Nat.mul_le_mul_right
      have hT := centered_residue_product_count (4*A*q) q u
      simpa [T, hq.ne'] using hT

theorem centered_residue_zero_bound (I : Finset ℤ) (B : ℕ) (hI : I.card ≤ B) :
    ‖∑ _b ∈ I, (1 : ℂ)‖ ≤ (B : ℝ) := by
  simpa using (show (I.card : ℝ) ≤ B by exact_mod_cast hI)

/-- The product of the primes strictly below a natural threshold. -/
def sectorSmallProduct (Y : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range Y).filter Nat.Prime, p

/-- A squarefree integer with no factors in `[Y,P]` has one small/rough sector. -/
theorem rough_sector_factorization (n Y P : ℕ) (hP : Y ≤ P) (hn : Squarefree n)
    (hgap : ∀ p, Nat.Prime p → p ∣ n → ¬ (Y ≤ p ∧ p ≤ P)) :
    ∃! su : ℕ × ℕ, n = su.1 * su.2 ∧ su.1 ∣ sectorSmallProduct Y ∧
      (∀ p, Nat.Prime p → p ∣ su.2 → P < p) ∧ su.1.Coprime su.2 ∧
      ArithmeticFunction.moebius n = ArithmeticFunction.moebius su.1 * ArithmeticFunction.moebius su.2 := by
  let L := sectorSmallProduct Y
  have hL : L ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    exact fun p hp => (Finset.mem_filter.mp hp).2.ne_zero
  have hps : ∀ p, Nat.Prime p → p ∣ L → p < Y := by
    intro p hp hpd
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpd, hL⟩
    rw [show L.primeFactors = (Finset.range Y).filter Nat.Prime from
      Nat.primeFactors_prod (fun p hp => (Finset.mem_filter.mp hp).2)] at hmem
    exact Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
  let s := n.gcd L
  let u := n / s
  have hsu : n = s * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n L)).symm
  have hs : s ∣ L := Nat.gcd_dvd_right n L
  have huL : u.Coprime L := Nat.coprime_div_gcd_of_squarefree hn
  have hcop := (huL.of_dvd_right hs).symm
  refine ⟨(s,u), ⟨hsu, hs, ?_, hcop, ?_⟩, ?_⟩
  · intro p hp hpu
    by_contra! hpP
    have hpn : p ∣ n := hpu.trans (by rw [hsu]; exact dvd_mul_left _ _)
    have hpY : p < Y := by
      by_contra! hY
      exact hgap p hp hpn ⟨hY, hpP⟩
    have hpL : p ∣ L := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpY, hp⟩)
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes huL hpu hpL)
  · rw [hsu, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
  · rintro ⟨s',u'⟩ ⟨hsu', hs', hrough, _, _⟩
    have huL' : u'.Coprime L := by
      by_contra hc
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show u'.gcd L ≠ 1 from hc)
      exact (not_lt_of_ge hP) ((hrough p hp (hpd.trans (Nat.gcd_dvd_left _ _))).trans
        (hps p hp (hpd.trans (Nat.gcd_dvd_right _ _))))
    have hss : s' = s := by
      change s' = n.gcd L
      rw [hsu', mul_comm, Nat.gcd_mul_of_coprime_of_dvd huL' hs']
    apply Prod.ext hss
    have hspos : 0 < s := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn.ne_zero)
    apply Nat.eq_of_mul_eq_mul_left hspos
    have hh : n = s * u' := by simpa [hss] using hsu'
    exact hh.symm.trans hsu

theorem rough_sector_window (I : Finset ℕ) {n s u : ℕ} (h : n = s * u) :
    n ∈ I ↔ s * u ∈ I := by rw [h]

end



noncomputable section

/-- The weight of a divisor incidence for two positive column factors. -/
private def conductorIncidence (rv : ℕ × ℕ) (e a b : ℕ) : ℝ :=
  if a^2 ∣ rv.1 ∧ b^2 ∣ rv.2 ∧ e ∣ (rv.1 / a^2) * (rv.2 / b^2) then
    (a : ℝ) * b * Real.sqrt e
  else 0

private theorem conductorIncidence_nonneg (rv : ℕ × ℕ) (e a b : ℕ) :
    0 ≤ conductorIncidence rv e a b := by
  unfold conductorIncidence
  split <;> positivity

set_option maxHeartbeats 1200000 in
private theorem conductor_sum_at_pair (R V j : ℕ) (rv : ℕ × ℕ)
    (hrv : rv ∈ Finset.Icc 1 R ×ˢ Finset.Icc 1 V) (hcop : rv.1.Coprime rv.2)
    (hj : j ≠ 0) :
    (∑ w ∈ (rv.1 * rv.2).divisors.filter (fun w => w^2 ∣ rv.1 * rv.2),
      (w : ℝ) * Real.sqrt (j.gcd ((rv.1 * rv.2) / w^2) : ℝ)) ≤
      ∑ e ∈ j.divisors, ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 V, conductorIncidence rv e a b := by
  let W := (rv.1 * rv.2).divisors.filter (fun w => w^2 ∣ rv.1 * rv.2)
  let T := Finset.Icc 1 R ×ˢ Finset.Icc 1 V
  let factor : ℕ → ℕ × ℕ := fun w => (w.gcd rv.1, w.gcd rv.2)
  have hr := Finset.mem_Icc.mp (Finset.mem_product.mp hrv).1
  have hv := Finset.mem_Icc.mp (Finset.mem_product.mp hrv).2
  have hfac (w : ℕ) (hw : w ∈ W) : w = (factor w).1 * (factor w).2 ∧
      (factor w).1^2 ∣ rv.1 ∧ (factor w).2^2 ∣ rv.2 := by
    obtain ⟨h₁, h₂, h₃, _⟩ := allocated_divisor rv.1 rv.2 w hcop (Finset.mem_filter.mp hw).2
    exact ⟨h₁, h₂, h₃⟩
  have hpos (w : ℕ) : 0 < (factor w).1 ∧ 0 < (factor w).2 :=
    ⟨Nat.gcd_pos_of_pos_right _ hr.1, Nat.gcd_pos_of_pos_right _ hv.1⟩
  have hsub : W.image factor ⊆ T := by
    intro ab hab
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hab
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨(hpos w).1,
      (Nat.le_of_dvd hr.1 (Nat.gcd_dvd_right w rv.1)).trans hr.2⟩,
      Finset.mem_Icc.mpr ⟨(hpos w).2, (Nat.le_of_dvd hv.1 (Nat.gcd_dvd_right w rv.2)).trans hv.2⟩⟩
  have hinj : Set.InjOn factor ↑W := by
    intro w hw w' hw' h
    exact (hfac w hw).1.trans ((congrArg (fun ab : ℕ × ℕ => ab.1 * ab.2) h).trans (hfac w' hw').1.symm)
  change (∑ w ∈ W, (w : ℝ) * Real.sqrt (j.gcd ((rv.1 * rv.2) / w^2) : ℝ)) ≤ _
  calc
    _ ≤ ∑ w ∈ W, ∑ e ∈ j.divisors, conductorIncidence rv e (factor w).1 (factor w).2 := by
      refine Finset.sum_le_sum fun w hw => ?_
      obtain ⟨hprod, h₁, h₂⟩ := hfac w hw
      have hstrip : (rv.1 * rv.2) / w^2 =
          (rv.1 / (factor w).1^2) * (rv.2 / (factor w).2^2) := by
        rw [show w^2 = ((factor w).1 * (factor w).2)^2 from congrArg (·^2) hprod]
        exact allocated_divisor_stripped_modulus h₁ h₂ (hpos w).1 (hpos w).2
      rw [hstrip]
      apply (mul_le_mul_of_nonneg_left (allocated_divisor_sqrt_gcd_bound j _ hj) (Nat.cast_nonneg w)).trans
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      by_cases he : e ∣ (rv.1 / (factor w).1^2) * (rv.2 / (factor w).2^2)
      · rw [show (w : ℝ) = ((factor w).1 : ℝ) * (factor w).2 from by exact_mod_cast hprod]
        simp [conductorIncidence, h₁, h₂, he]
      · simp [conductorIncidence, he]
    _ = ∑ ab ∈ W.image factor, ∑ e ∈ j.divisors, conductorIncidence rv e ab.1 ab.2 :=
      (Finset.sum_image (f := fun ab : ℕ × ℕ =>
        ∑ e ∈ j.divisors, conductorIncidence rv e ab.1 ab.2) hinj).symm
    _ ≤ ∑ ab ∈ T, ∑ e ∈ j.divisors, conductorIncidence rv e ab.1 ab.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun ab _ _ =>
        Finset.sum_nonneg fun e _ => conductorIncidence_nonneg rv e ab.1 ab.2
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      exact Finset.sum_product ..

set_option maxHeartbeats 1500000 in
/-- The original coprime column sum, reindexed into the divisor-incidence budget. -/
theorem allocated_divisor_original_sum (R V : ℕ) (j : ℤ) (hj : j ≠ 0) :
    (∑ rv ∈ ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 V)).filter (fun rv => rv.1.Coprime rv.2),
      ∑ w ∈ (rv.1 * rv.2).divisors.filter (fun w => w^2 ∣ rv.1 * rv.2),
        (w : ℝ) * Real.sqrt (j.natAbs.gcd ((rv.1 * rv.2) / w^2) : ℝ)) ≤
      (R : ℝ) * V * (1 + Real.log R) * (1 + Real.log V) *
        (∑ e ∈ j.natAbs.divisors, (e.divisors.card : ℝ) / Real.sqrt e) := by
  let T := Finset.Icc 1 R ×ˢ Finset.Icc 1 V
  let W := T.filter (fun rv => rv.1.Coprime rv.2)
  let J := j.natAbs.divisors
  have hj' : j.natAbs ≠ 0 := by simpa using hj
  calc
    _ ≤ ∑ rv ∈ W, ∑ e ∈ J, ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 V,
        conductorIncidence rv e a b := by
      refine Finset.sum_le_sum fun rv hrv => ?_
      obtain ⟨ht, hc⟩ := Finset.mem_filter.mp hrv
      exact conductor_sum_at_pair R V j.natAbs rv ht hc hj'
    _ ≤ ∑ rv ∈ T, ∑ e ∈ J, ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 V,
        conductorIncidence rv e a b :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun rv _ _ =>
        Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
          conductorIncidence_nonneg rv e a b)
    _ = ∑ e ∈ J, ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 V,
        (((T.filter (fun rv => a^2 ∣ rv.1 ∧ b^2 ∣ rv.2 ∧
          e ∣ (rv.1 / a^2) * (rv.2 / b^2))).card : ℝ) * (a * b * Real.sqrt e)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [conductorIncidence]
      rw [← Finset.sum_filter]
      simp [nsmul_eq_mul]
    _ ≤ (R : ℝ) * V * (∑ e ∈ J, (e.divisors.card : ℝ) / Real.sqrt e) *
        (1 + Real.log R) * (1 + Real.log V) := allocated_divisor_aggregation R V j.natAbs
    _ = _ := by unfold J; ring

/-- The unsigned index in `range q` for a signed residue. -/
def signedResidueIndex (q : ℕ) (u : ℤ) : ℕ := (u % (q : ℤ)).toNat

theorem signed_residue_index_lt (q : ℕ) (hq : 0 < q) (u : ℤ) :
    signedResidueIndex q u < q := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hu := Int.toNat_of_nonneg (Int.emod_nonneg u hq'.ne')
  have hlt := Int.emod_lt_of_pos u hq'
  unfold signedResidueIndex
  exact_mod_cast (show ((u % (q : ℤ)).toNat : ℤ) < q by rwa [hu])

theorem signed_residue_index_center (q : ℕ) (hq : 0 < q) (u : ℤ)
    (hlo : -(q : ℤ) ≤ 2*u) (hhi : 2*u < (q : ℤ)) :
    (signedResidueIndex q u : ℤ) = if u < 0 then u + q else u := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  unfold signedResidueIndex
  rw [Int.toNat_of_nonneg (Int.emod_nonneg u hq'.ne')]
  split_ifs with hu
  · calc
      _ = (u + (q : ℤ)) % (q : ℤ) := by simp
      _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
  · exact Int.emod_eq_of_lt (by omega) (by omega)

theorem signed_residue_index_zero (q : ℕ) : signedResidueIndex q 0 = 0 := by
  simp [signedResidueIndex]

theorem signed_residue_congr_iff (q z : ℕ) (hq : 0 < q) (u : ℤ) :
    ((z : ℤ) ≡ u [ZMOD (q : ℤ)]) ↔ z % q = signedResidueIndex q u := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hu := Int.toNat_of_nonneg (Int.emod_nonneg u hq'.ne')
  change ((z : ℤ) % (q : ℤ) = u % (q : ℤ)) ↔ z % q = (u % (q : ℤ)).toNat
  rw [← Int.natCast_mod, ← hu, Int.natCast_inj, Int.toNat_natCast]

/-- Equality of every signed product residue fiber with its unsigned index. -/
theorem centered_residue_fibres_signed_eq (A q : ℕ) (hq : 0 < q) (u : ℤ) :
    (((Finset.Icc 1 A) ×ˢ (Finset.Icc q (4*q))).filter
      (fun an => ((an.1 * an.2 : ℕ) : ℤ) ≡ u [ZMOD (q : ℤ)])) =
    (((Finset.Icc 1 A) ×ˢ (Finset.Icc q (4*q))).filter
      (fun an => (an.1 * an.2) % q = signedResidueIndex q u)) := by
  ext an
  simp only [Finset.mem_filter, signed_residue_congr_iff q (an.1 * an.2) hq u]

theorem centered_residue_fibres_signed_zero (A q : ℕ) (hq : 0 < q) :
    (((Finset.Icc 1 A) ×ˢ (Finset.Icc q (4*q))).filter
      (fun an => ((an.1 * an.2 : ℕ) : ℤ) ≡ 0 [ZMOD (q : ℤ)])) =
    (((Finset.Icc 1 A) ×ˢ (Finset.Icc q (4*q))).filter
      (fun an => (an.1 * an.2) % q = 0)) := by
  simpa only [signed_residue_index_zero] using centered_residue_fibres_signed_eq A q hq 0

theorem centered_residue_fibres_signed (A q D : ℕ) (hq : 0 < q) (u : ℤ)
    (hD : ∀ z ∈ (Finset.Icc 1 (4*A*q)).filter (fun z : ℕ => (z : ℤ) ≡ u [ZMOD (q : ℤ)]),
      z.divisors.card ≤ D) :
    (((Finset.Icc 1 A) ×ˢ (Finset.Icc q (4*q))).filter
      (fun an => ((an.1 * an.2 : ℕ) : ℤ) ≡ u [ZMOD (q : ℤ)])).card ≤ (4*A+1)*D := by
  rw [centered_residue_fibres_signed_eq A q hq u]
  apply centered_residue_fibres A q (signedResidueIndex q u) D hq
  intro z hz
  obtain ⟨hrange, hresidue⟩ := Finset.mem_filter.mp hz
  exact hD z (Finset.mem_filter.mpr ⟨hrange, (signed_residue_congr_iff q z hq u).mpr hresidue⟩)

end




/-- Every squarefree divisor built from primes below the threshold, including one. -/
def smoothSquarefreeDivisors (Y : ℕ) : Finset ℕ :=
  (sectorSmallProduct Y).divisors

theorem sectorSmallProduct_squarefree (Y : ℕ) : Squarefree (sectorSmallProduct Y) := by
  classical
  have h := Nat.squarefree_prod_primeFactors (sectorSmallProduct Y)
  change Squarefree (∏ p ∈ (∏ x ∈ (Finset.range Y).filter Nat.Prime, x).primeFactors, p) at h
  rwa [Nat.primeFactors_prod (fun p hp => (Finset.mem_filter.mp hp).2)] at h

theorem mem_smoothSquarefreeDivisors (s Y : ℕ) :
    s ∈ smoothSquarefreeDivisors Y ↔ s ∣ sectorSmallProduct Y := by
  simp [smoothSquarefreeDivisors, Nat.mem_divisors, (sectorSmallProduct_squarefree Y).ne_zero]

theorem smoothSquarefreeDivisors_valid (s Y : ℕ) (hs : s ∈ smoothSquarefreeDivisors Y) :
    Squarefree s ∧ 0 < s := by
  have h := (sectorSmallProduct_squarefree Y).squarefree_of_dvd
    ((mem_smoothSquarefreeDivisors s Y).mp hs)
  exact ⟨h, Nat.pos_of_ne_zero h.ne_zero⟩

theorem one_mem_smoothSquarefreeDivisors (Y : ℕ) : 1 ∈ smoothSquarefreeDivisors Y :=
  (mem_smoothSquarefreeDivisors 1 Y).mpr (one_dvd _)

theorem prime_lt_of_dvd_sectorSmallProduct {p Y : ℕ} (hp : p.Prime)
    (hdiv : p ∣ sectorSmallProduct Y) : p < Y := by
  classical
  rcases (hp.prime.dvd_finsetProd_iff _).mp hdiv with ⟨r, hr, hpr⟩
  obtain ⟨hrY, hrp⟩ := Finset.mem_filter.mp hr
  exact ((Nat.prime_dvd_prime_iff_eq hp hrp).mp hpr).symm ▸ Finset.mem_range.mp hrY

def roughAbove (P u : ℕ) : Prop :=
  ∀ p, p.Prime → p ∣ u → P < p

def noGap (Y P n : ℕ) : Prop :=
  ∀ p, p.Prime → p ∣ n → ¬ (Y ≤ p ∧ p ≤ P)

theorem smoothSquarefreeDivisors_exact (s Y : ℕ) :
    s ∈ smoothSquarefreeDivisors Y ↔
      Squarefree s ∧ ∀ p, p.Prime → p ∣ s → p < Y := by
  classical
  constructor
  · intro hs
    exact ⟨(smoothSquarefreeDivisors_valid s Y hs).1, fun p hp hpd =>
      prime_lt_of_dvd_sectorSmallProduct hp
        (hpd.trans ((mem_smoothSquarefreeDivisors s Y).mp hs))⟩
  · rintro ⟨hs, hp⟩
    apply (mem_smoothSquarefreeDivisors s Y).mpr
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    apply Finset.prod_dvd_prod_of_subset _ _ _
    intro p hps
    obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hps
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hp p hprime hdiv), hprime⟩

private theorem smooth_rough_coprime {Y P s u : ℕ} (hP : Y ≤ P)
    (hs : s ∈ smoothSquarefreeDivisors Y) (hu : roughAbove P u) : s.Coprime u := by
  by_contra hcop
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show s.gcd u ≠ 1 from hcop)
  have hpY := ((smoothSquarefreeDivisors_exact s Y).mp hs).2 p hp
    (hpd.trans (Nat.gcd_dvd_left _ _))
  have hpP := hu p hp (hpd.trans (Nat.gcd_dvd_right _ _))
  omega

/-- The product window is imposed on the twisted term itself. -/
def roughTwistRows (I : Finset ℕ) (s P : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (I.sup id)).filter fun u => s * u ∈ I ∧ roughAbove P u

def twistedRoughSum (I : Finset ℕ) (s P : ℕ) (K : ℕ → ℝ) : ℝ :=
  ∑ u ∈ roughTwistRows I s P, (ArithmeticFunction.moebius s : ℝ) *
    (ArithmeticFunction.moebius u : ℝ) * K (s * u)

def roughSectorSum (I : Finset ℕ) (Y P : ℕ) (K : ℕ → ℝ) : ℝ := by
  classical
  exact ∑ n ∈ I.filter (noGap Y P), (ArithmeticFunction.moebius n : ℝ) * K n

theorem twistedRoughSum_one (I : Finset ℕ) (P : ℕ) (K : ℕ → ℝ) :
    twistedRoughSum I 1 P K =
      ∑ n ∈ roughTwistRows I 1 P, (ArithmeticFunction.moebius n : ℝ) * K n := by
  simp [twistedRoughSum]

theorem mem_roughTwistRows (I : Finset ℕ) {s P u : ℕ} (hs : 0 < s) :
    u ∈ roughTwistRows I s P ↔ 0 < u ∧ s * u ∈ I ∧ roughAbove P u := by
  classical
  simp only [roughTwistRows, Finset.mem_filter, Finset.mem_Icc, Nat.one_le_iff_ne_zero]
  constructor
  · rintro ⟨⟨hu, _⟩, hm, hr⟩
    exact ⟨Nat.pos_of_ne_zero hu, hm, hr⟩
  · rintro ⟨hu, hm, hr⟩
    have hm' : s * u ≤ I.sup id := Finset.le_sup (f := id) hm
    have hle : u ≤ s * u := by
      simpa using Nat.mul_le_mul_right u (Nat.one_le_of_lt hs)
    exact ⟨⟨hu.ne', hle.trans hm'⟩, hm, hr⟩

theorem rough_sector_sum_reindex (I : Finset ℕ) (Y P : ℕ) (hP : Y ≤ P)
    (K : ℕ → ℝ) :
    roughSectorSum I Y P K = ∑ s ∈ smoothSquarefreeDivisors Y, twistedRoughSum I s P K := by
  classical
  let orig := I.filter (noGap Y P)
  let origSq := orig.filter Squarefree
  let pairs := (smoothSquarefreeDivisors Y).sigma fun s => roughTwistRows I s P
  let pairsSq := pairs.filter fun su => Squarefree (su.1 * su.2)
  let f n := (ArithmeticFunction.moebius n : ℝ) * K n
  let g (su : Sigma (fun _ : ℕ => ℕ)) :=
    (ArithmeticFunction.moebius su.1 : ℝ) * (ArithmeticFunction.moebius su.2 : ℝ) *
      K (su.1 * su.2)
  have hrow {su : Sigma (fun _ : ℕ => ℕ)} (hsu : su ∈ pairs) :
      su.1 ∈ smoothSquarefreeDivisors Y ∧ 0 < su.2 ∧
        su.1 * su.2 ∈ I ∧ roughAbove P su.2 := by
    obtain ⟨hs, hu⟩ := Finset.mem_sigma.mp hsu
    exact ⟨hs, (mem_roughTwistRows I (smoothSquarefreeDivisors_valid _ _ hs).2).mp hu⟩
  have hsector {su : Sigma (fun _ : ℕ => ℕ)} (hsu : su ∈ pairsSq) :
      su.1 * su.2 ∈ origSq ∧
        su.1 ∣ sectorSmallProduct Y ∧ roughAbove P su.2 ∧ su.1.Coprime su.2 ∧
        ArithmeticFunction.moebius (su.1 * su.2) =
          ArithmeticFunction.moebius su.1 * ArithmeticFunction.moebius su.2 := by
    obtain ⟨hpair, hsq⟩ := Finset.mem_filter.mp hsu
    obtain ⟨hs, _, hI, hu⟩ := hrow hpair
    have hcop := Nat.coprime_of_squarefree_mul hsq
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hI, ?_⟩, hsq⟩,
      (mem_smoothSquarefreeDivisors _ _).mp hs, hu, hcop,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop⟩
    intro p hp hdiv ⟨hYp, hpP⟩
    rcases hp.dvd_mul.mp hdiv with hd | hd
    · exact (not_lt_of_ge hYp) (((smoothSquarefreeDivisors_exact _ _).mp hs).2 p hp hd)
    · exact (not_lt_of_ge hpP) (hu p hp hd)
  have horig : ∑ n ∈ origSq, f n = ∑ n ∈ orig, f n := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnot
    have hsq : ¬ Squarefree n := fun h => hnot (Finset.mem_filter.mpr ⟨hn, h⟩)
    simp [f, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
  have hpairs : ∑ su ∈ pairsSq, g su = ∑ su ∈ pairs, g su := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro su hsu hnot
    obtain ⟨hs, _, _, hu⟩ := hrow hsu
    have hsq : ¬ Squarefree su.2 := by
      intro h
      exact hnot (Finset.mem_filter.mpr ⟨hsu, (Nat.squarefree_mul_iff).mpr
        ⟨smooth_rough_coprime hP hs hu, (smoothSquarefreeDivisors_valid _ _ hs).1, h⟩⟩)
    simp [g, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
  have hreindex : ∑ su ∈ pairsSq, g su = ∑ n ∈ origSq, f n := by
    refine Finset.sum_bij (fun su _ => su.1 * su.2) (fun _ h => (hsector h).1) ?_ ?_ ?_
    · intro su hsu sv hsv heq
      obtain ⟨hs₁, hs₂, hs₃, hs₄, hs₅⟩ := hsector hsu
      obtain ⟨_, ht₂, ht₃, ht₄, ht₅⟩ := hsector hsv
      obtain ⟨hgap, hsq⟩ := Finset.mem_filter.mp hs₁
      obtain ⟨_, hgap⟩ := Finset.mem_filter.mp hgap
      obtain ⟨_, _, hunique⟩ := rough_sector_factorization _ Y P hP hsq hgap
      have hsp := hunique (su.1, su.2) ⟨rfl, hs₂, hs₃, hs₄, hs₅⟩
      have htp := hunique (sv.1, sv.2) ⟨heq, ht₂, ht₃, ht₄, heq.symm ▸ ht₅⟩
      let toSigma (p : ℕ × ℕ) : Sigma (fun _ : ℕ => ℕ) := ⟨p.1, p.2⟩
      exact congrArg toSigma (hsp.trans htp.symm)
    · intro n hn
      obtain ⟨hnOrig, hsq⟩ := Finset.mem_filter.mp hn
      obtain ⟨hI, hgap⟩ := Finset.mem_filter.mp hnOrig
      obtain ⟨⟨s, u⟩, ⟨hprod, hsmall, hrough, _, _⟩, _⟩ :=
        rough_sector_factorization n Y P hP hsq hgap
      have hs := (mem_smoothSquarefreeDivisors s Y).mpr hsmall
      have hu : 0 < u := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hsq.ne_zero (by simpa [hz] using hprod)
      refine ⟨⟨s, u⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hs, ?_⟩, ?_⟩, hprod.symm⟩
      · exact (mem_roughTwistRows I (smoothSquarefreeDivisors_valid s Y hs).2).mpr
          ⟨hu, hprod ▸ hI, hrough⟩
      · exact hprod ▸ hsq
    · intro su hsu
      have hmu := (hsector hsu).2.2.2.2
      change ((ArithmeticFunction.moebius su.1 : ℝ) * (ArithmeticFunction.moebius su.2 : ℝ)) *
        K (su.1 * su.2) = _
      rw [show (ArithmeticFunction.moebius su.1 : ℝ) * (ArithmeticFunction.moebius su.2 : ℝ) =
        (ArithmeticFunction.moebius (su.1 * su.2) : ℝ) by exact_mod_cast hmu.symm]
  change (∑ n ∈ orig, f n) = ∑ s ∈ smoothSquarefreeDivisors Y, twistedRoughSum I s P K
  rw [← horig, ← hreindex, hpairs]
  exact Finset.sum_sigma _ _ _

def roughHighSectorSum (I : Finset ℕ) (Y P : ℕ) (K : ℕ → ℝ) : ℝ := by
  classical
  exact ∑ n ∈ I.filter (fun n => ¬ noGap Y P n), (ArithmeticFunction.moebius n : ℝ) * K n

theorem rough_sector_discrepancy_eq_high (I : Finset ℕ) (Y P : ℕ) (hP : Y ≤ P)
    (K : ℕ → ℝ) :
    (∑ n ∈ I, (ArithmeticFunction.moebius n : ℝ) * K n) -
        ∑ s ∈ smoothSquarefreeDivisors Y, twistedRoughSum I s P K =
      roughHighSectorSum I Y P K := by
  classical
  rw [← rough_sector_sum_reindex I Y P hP K]
  have h := Finset.sum_filter_add_sum_filter_not I (noGap Y P)
    (fun n => (ArithmeticFunction.moebius n : ℝ) * K n)
  change _ - (∑ n ∈ I.filter (noGap Y P), (ArithmeticFunction.moebius n : ℝ) * K n) =
    ∑ n ∈ I.filter (fun n => ¬ noGap Y P n), (ArithmeticFunction.moebius n : ℝ) * K n
  linarith

def weightedPrimeMoment (rows : Finset ℕ) (w : ℕ → ℝ) (F : ℕ → ℕ → ℂ)
    (pr : ℕ × ℕ) : ℂ :=
  ∑ n ∈ rows, (w n : ℂ) * (F pr.1 n * star (F pr.2 n))

/-- Cauchy–Schwarz on the signed outer sum, with a row majorant and normalized pair errors. -/
theorem prime_pair_variance_full_budget (P longPrimes rows : Finset ℕ)
    (α : ℕ → ℂ) (w : ℕ → ℝ) (F : ℕ → ℕ → ℂ) (D Haar : ℕ × ℕ → ℂ)
    (X diagonalBudget : ℝ) (hX : 0 ≤ X) (hsub : longPrimes ⊆ rows)
    (hα : ∀ n ∈ longPrimes, ‖α n‖ ≤ 1)
    (hw : ∀ n ∈ rows, 0 ≤ w n) (hmajor : ∀ n ∈ longPrimes, 1 ≤ w n)
    (hdiag : (∑ p ∈ P, ∑ n ∈ rows, w n * ‖F p n‖ ^ 2) ≤ diagonalBudget)
    (hpair : ∀ pr ∈ P.offDiag, weightedPrimeMoment rows w F pr =
      (X : ℂ) * (D pr + Haar pr)) :
    ‖∑ n ∈ longPrimes, α n * ∑ p ∈ P, F p n‖ ^ 2 ≤
      (longPrimes.card : ℝ) * diagonalBudget +
      (longPrimes.card : ℝ) * X *
        (Real.sqrt ((P.card * (P.card - 1) : ℕ) : ℝ) *
          Real.sqrt (∑ pr ∈ P.offDiag, ‖D pr‖ ^ 2) +
        ∑ pr ∈ P.offDiag, ‖Haar pr‖) := by
  classical
  let Inner n := ∑ p ∈ P, F p n
  let Z := weightedPrimeMoment rows w F
  have houter : ‖∑ n ∈ longPrimes, α n * Inner n‖ ≤ ∑ n ∈ longPrimes, ‖Inner n‖ := by
    calc
      _ ≤ ∑ n ∈ longPrimes, ‖α n * Inner n‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun n hn => by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hα n hn) (norm_nonneg _)).trans_eq (one_mul _)
  have hcs : (∑ n ∈ longPrimes, ‖Inner n‖) ^ 2 ≤
      (longPrimes.card : ℝ) * ∑ n ∈ longPrimes, ‖Inner n‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq longPrimes
      (fun _ => (1 : ℝ)) (fun n => ‖Inner n‖)
  have hrow : ∑ n ∈ longPrimes, ‖Inner n‖ ^ 2 ≤ ∑ n ∈ rows, w n * ‖Inner n‖ ^ 2 := by
    calc
      _ ≤ ∑ n ∈ longPrimes, w n * ‖Inner n‖ ^ 2 := Finset.sum_le_sum fun n hn =>
        (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (hmajor n hn) (sq_nonneg _))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ =>
        mul_nonneg (hw n hn) (sq_nonneg _)
  have hreal (x y : ℝ) : ((x : ℂ) * (y : ℂ)).re = x * y := by
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hsplit :
      (∑ n ∈ rows, w n * ‖Inner n‖ ^ 2) =
        (∑ pr ∈ P.diag, (Z pr).re) + ∑ pr ∈ P.offDiag, (Z pr).re := by
    have h :
        (∑ n ∈ rows, (w n : ℂ) * (‖Inner n‖ ^ 2 : ℝ)) =
          ∑ pr ∈ P.product P, Z pr := by
      dsimp only [Inner, Z]
      rw [weighted_prime_pair_expansion]
      exact (Finset.sum_product (s := P) (t := P) (f := weightedPrimeMoment rows w F)).symm
    have hcover : P.diag ∪ P.offDiag = P.product P := Finset.diag_union_offDiag P
    rw [← hcover, Finset.sum_union (Finset.disjoint_diag_offDiag P)] at h
    simpa only [Complex.add_re, Complex.re_sum, hreal] using congrArg Complex.re h
  have hdiag' :
      (∑ pr ∈ P.diag, (Z pr).re) = ∑ p ∈ P, ∑ n ∈ rows, w n * ‖F p n‖ ^ 2 := by
    have hnorm (p n : ℕ) : F p n * star (F p n) = (‖F p n‖ ^ 2 : ℝ) := by
      rw [Complex.sq_norm]
      exact Complex.mul_conj (F p n)
    rw [Finset.diag, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro p _
    change (weightedPrimeMoment rows w F (p, p)).re = _
    simp only [weightedPrimeMoment, Complex.re_sum, hnorm, hreal]
  have hoff :
      (∑ pr ∈ P.offDiag, (Z pr).re) ≤
        ∑ pr ∈ P.offDiag, ‖(X : ℂ) * (D pr + Haar pr)‖ := by
    apply Finset.sum_le_sum
    intro pr hpr
    change (weightedPrimeMoment rows w F pr).re ≤ _
    rw [hpair pr hpr]
    exact Complex.re_le_norm _
  have hlong : 0 ≤ (longPrimes.card : ℝ) := by positivity
  change ‖∑ n ∈ longPrimes, α n * Inner n‖ ^ 2 ≤ _
  calc
    _ ≤ (∑ n ∈ longPrimes, ‖Inner n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) houter 2
    _ ≤ (longPrimes.card : ℝ) * ∑ n ∈ longPrimes, ‖Inner n‖ ^ 2 := hcs
    _ ≤ (longPrimes.card : ℝ) * ∑ n ∈ rows, w n * ‖Inner n‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hrow hlong
    _ ≤ (longPrimes.card : ℝ) * (diagonalBudget +
        ∑ pr ∈ P.offDiag, ‖(X : ℂ) * (D pr + Haar pr)‖) := by
      rw [hsplit, hdiag']
      exact mul_le_mul_of_nonneg_left (add_le_add hdiag hoff) hlong
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add le_rfl (prime_pair_variance_haar_budget P longPrimes D Haar X hX)

/-- Divide the signed squared-norm bound by the outer count and sample length. -/
theorem prime_pair_variance_normalize (P longPrimes : Finset ℕ) (D Haar : ℕ × ℕ → ℂ)
    (signedSum : ℂ) (X diagonalBudget cp : ℝ) (hX : 0 < X)
    (hlong : longPrimes.Nonempty) (hcp : Real.sqrt ((P.card * (P.card - 1) : ℕ) : ℝ) ≤ cp)
    (hbudget : ‖signedSum‖ ^ 2 ≤
      (longPrimes.card : ℝ) * diagonalBudget +
      (longPrimes.card : ℝ) * X *
        (Real.sqrt ((P.card * (P.card - 1) : ℕ) : ℝ) *
          Real.sqrt (∑ pr ∈ P.offDiag, ‖D pr‖ ^ 2) +
        ∑ pr ∈ P.offDiag, ‖Haar pr‖)) :
    ‖signedSum‖ ^ 2 / ((longPrimes.card : ℝ) * X) ≤
      diagonalBudget / X + (∑ pr ∈ P.offDiag, ‖Haar pr‖) +
        cp * Real.sqrt (∑ pr ∈ P.offDiag, ‖D pr‖ ^ 2) := by
  have hc : 0 < (longPrimes.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hlong
  apply (div_le_iff₀ (mul_pos hc hX)).mpr
  calc
    _ ≤ _ := hbudget
    _ ≤ (longPrimes.card : ℝ) * diagonalBudget +
        (longPrimes.card : ℝ) * X *
          (cp * Real.sqrt (∑ pr ∈ P.offDiag, ‖D pr‖ ^ 2) +
            ∑ pr ∈ P.offDiag, ‖Haar pr‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hcp (Real.sqrt_nonneg _)) le_rfl)
        (mul_nonneg hc.le hX.le))
    _ = _ := by
      field_simp
      ring


end FareyGoldbach.HorocycleSemiprimeSpectrum.Finite

namespace FareyGoldbach.HorocycleSemiprimeSpectrum.Exponents

theorem critical_chain {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (25 : F) / 167 < 3 / 19 ∧ (3 : F) / 19 < 1 / 6 ∧
      (1 : F) / 6 < 1 / 3 ∧ (1 : F) / 3 < 1 / 2 := by
  norm_num

theorem sarnak_ubis_exponent {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (γ σ δ : F) :
    (-1 / 2 + (9 / 4) * γ + (1 + γ - σ) / 8 = (19 * γ - 3 - σ) / 8) ∧
    ((19 * (1 / 6 : F) - 3 - 0) / 8 = 1 / 48) ∧
    ((19 * (1 / 6 + δ) - 3 - σ) / 8 < 0 ↔ 1 / 6 + 19 * δ < σ) ∧
    (-1 / 2 + (9 / 4) * γ + (2 * γ) / 8 = (5 * γ - 1) / 2) := by
  refine ⟨by ring, by norm_num, ?_, by ring⟩
  constructor <;> intro h <;> linarith

theorem sieve_cutoff_exponents :
    ((1 : ℚ) / 2 - 2 = -(3 / 2)) ∧
    (-(1 : ℚ) / 2 - 1 = -(3 / 2)) ∧
    ((0 : ℚ) - 2 = -2) ∧
    (-(1 : ℚ) / 2 + 1 = 1 / 2) ∧
    (-(-(1 : ℚ) / 2) = 1 / 2) ∧
    (∀ c η : ℝ, 0 < η →
      (fun x : ℝ => Real.rpow (Real.log x) c) =o[Filter.atTop]
        (fun x : ℝ => Real.rpow x η)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro c η hη
  exact isLittleO_log_rpow_rpow_atTop c hη

theorem continuous_bilinear_exponent {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (γ : F) :
    (((1 - γ) + (3 / 2 + (5 / 2) * γ)) / 2 = 5 / 4 + (3 / 4) * γ) ∧
    (5 / 4 + (3 / 4) * γ < 3 / 2 ↔ γ < 1 / 3) := by
  refine ⟨by ring, ?_⟩
  constructor <;> intro h <;> linarith

theorem completed_zero_exponent {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (γ : F) :
    (((1 - γ) + (3 / 2 + 2 * γ)) / 2 = 5 / 4 + γ / 2) ∧
    (5 / 4 + γ / 2 < 3 / 2 ↔ γ < 1 / 2) := by
  refine ⟨by ring, ?_⟩
  constructor <;> intro h <;> linarith

theorem kim_sarnak_threshold (γ θ : ℚ) (hθ : 0 ≤ θ) :
    ((1 - 2 * ((7 : ℚ) / 64)) / (5 + 2 * (7 / 64)) = 25 / 167) ∧
    (5 / 4 + θ / 2 + (5 / 4 + θ / 2) * γ < 3 / 2 ↔
      γ < (1 - 2 * θ) / (5 + 2 * θ)) := by
  refine ⟨by norm_num, ?_⟩
  rw [lt_div_iff₀ (by linarith : 0 < 5 + 2 * θ)]
  constructor <;> intro h <;> linarith

theorem joint_loss_exponent {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (γ lam : F) :
    (((1 - γ) + (3 / 2 + (5 / 2) * γ + lam / 2)) / 2 =
      5 / 4 + (3 / 4) * γ + lam / 4) ∧
    (5 / 4 + (3 / 4) * γ + lam / 4 < 3 / 2 ↔ 3 * γ + lam < 1) := by
  refine ⟨by ring, ?_⟩
  constructor <;> intro h <;> linarith

theorem continuous_alias_exponent {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (γ α : F) :
    (-(1 + γ) / 2 + 2 * γ - α * γ = -1 / 2 + (3 / 2 - α) * γ) ∧
    ((-1 : F) / 2 + (3 / 2 - 1 / 2) * (1 / 6) = -1 / 3) ∧
    ((-1 : F) / 2 + (3 / 2 - 1) * (1 / 6) = -5 / 12) := by
  exact ⟨by ring, by norm_num, by norm_num⟩

theorem old_cusp_exponents (γ θ : ℚ) (hγ : 0 ≤ γ) (hθ : θ ≤ 1 / 8) :
    (-3 / 8 + (19 / 8) * γ - γ / 2 = -3 / 8 + (15 / 8) * γ) ∧
    (-3 / 8 + (11 / 8) * γ ≤ -3 / 8 + (15 / 8) * γ) ∧
    ((-3 : ℚ) / 8 + (15 / 8) * (1 / 6) = -1 / 16) ∧
    (-1 / 2 + θ + 3 * γ / 2 ≤ -3 / 8 + (15 / 8) * γ) := by
  exact ⟨by ring, by linarith, by norm_num, by linarith⟩

theorem variance_log_budget (γ : ℚ) :
    (γ + (2 * γ) / 2 = 2 * γ) ∧ ((-1 : ℚ) + (-4) / 2 = -3) ∧
    (2 * (1 - γ) + 2 * γ = 2) ∧ ((-1 : ℚ) - 3 = -4) ∧
    ((2 : ℚ) / 2 = 1) ∧ ((-4 : ℚ) / 2 + 1 = -1) ∧
    ((1 : ℚ) + 1 / 2 = 3 / 2) := by
  exact ⟨by ring, by norm_num, by ring, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem principal_cover_models (σ b γ : ℚ) (hσ : 0 < σ) (hb : 0 ≤ b) :
    (-σ + γ * (3 + b + σ) < 0 ↔ γ < σ / (3 + b + σ)) ∧
    (((1 : ℚ) / 2) / (3 + 0 + 1 / 2) = 1 / 7) ∧
    (((1 : ℚ) / 2) / (3 + 2 + 1 / 2) = 1 / 11) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [lt_div_iff₀ (by linarith : 0 < 3 + b + σ)]
  constructor <;> intro h <;> linarith

theorem rough_sieve_error_budget (C κ ρ β : ℚ)
    (hC : 2 ≤ C) (hκ : κ ≤ 1 / 2) (hρ : 0 < ρ) (hβ : 0 < β)
    (hmargin : (2 * C + 2) * ρ + (9 * C / 8 + 2) * β < κ / 2) :
    (1 - κ + (2 * C + 2) * ρ + C * β / 8 < 1 - κ / 2) ∧
    (1 - κ + (2 * C + 2) * ρ + (9 * C / 8 + 2) * β < 1 - κ / 2) ∧
    (2 * ρ + 9 * β / 8 < κ / 2) ∧
    (2 * ρ + 9 * β / 4 < κ / 2) ∧
    (2 * ρ + β < 1) ∧
    ((1 + (1 - κ / 2)) / 2 = 1 - κ / 4) := by
  have hCβ := mul_nonneg (sub_nonneg.mpr hC) hβ.le
  have hCρ := mul_nonneg (show 0 ≤ C by linarith) hρ.le
  refine ⟨?_, ?_, ?_, ?_, ?_, by ring⟩ <;> nlinarith

private theorem finite_weighted_geometric (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, a ^ j) ≤ (1 - a)⁻¹ ∧
    (∑ j ∈ Finset.range n, (j : ℝ) * a ^ j) ≤ a / (1 - a) ^ 2 := by
  have hden : 0 < 1 - a := sub_pos.mpr ha'
  have hgeom (m : ℕ) :
      (∑ j ∈ Finset.range m, a ^ j) + a ^ m / (1 - a) = (1 - a)⁻¹ := by
    induction m with
    | zero =>
      simp [one_div]
    | succ m hm =>
      rw [Finset.sum_range_succ, pow_succ, ← hm]
      ring_nf
      field_simp
      ring
  have hweight (m : ℕ) :
      (∑ j ∈ Finset.range m, (j : ℝ) * a ^ j) +
        (m : ℝ) * a ^ m / (1 - a) + a ^ (m + 1) / (1 - a) ^ 2 =
        a / (1 - a) ^ 2 := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [Finset.sum_range_succ, Nat.cast_succ, pow_succ a m, pow_succ a (m + 1),
        pow_succ a m, ← hm, pow_succ a m]
      field_simp
      ring
  have hgeomTail : 0 ≤ a ^ n / (1 - a) := by positivity
  have hweightTail : 0 ≤ (n : ℝ) * a ^ n / (1 - a) := by positivity
  have hweightTail' : 0 ≤ a ^ (n + 1) / (1 - a) ^ 2 := by positivity
  exact ⟨by linarith [hgeom n], by linarith [hweight n]⟩

private theorem finite_geometric_linear (a A B : ℝ)
    (ha : 0 ≤ a) (ha' : a < 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (n : ℕ) :
    (∑ j ∈ Finset.range n, (A + B * (j : ℝ)) * a ^ j) ≤
      A * (1 - a)⁻¹ + B * (a / (1 - a) ^ 2) := by
  rcases finite_weighted_geometric a ha ha' n with ⟨hg, hw⟩
  calc
    _ = A * (∑ j ∈ Finset.range n, a ^ j) +
        B * (∑ j ∈ Finset.range n, (j : ℝ) * a ^ j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, add_mul, mul_assoc]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hg hA) (mul_le_mul_of_nonneg_left hw hB)

theorem rough_sieve_tail_budget (β : ℚ) :
    (1 - β / 8 + (1 / 2 : ℚ) = 3 / 2 - β / 8) ∧
    (∀ Y : ℝ, 0 < Y → ∀ j : ℕ,
      Real.rpow (Y * (2 : ℝ) ^ j) (-1 / 8 : ℝ) =
        Real.rpow Y (-1 / 8 : ℝ) * (Real.rpow 2 (-1 / 8 : ℝ)) ^ j) ∧
    (∀ n : ℕ,
      (∑ j ∈ Finset.range n, (Real.rpow 2 (-1 / 8 : ℝ)) ^ j) ≤
        (1 - Real.rpow 2 (-1 / 8 : ℝ))⁻¹ ∧
      (∑ j ∈ Finset.range n, (j : ℝ) * (Real.rpow 2 (-1 / 8 : ℝ)) ^ j) ≤
        Real.rpow 2 (-1 / 8 : ℝ) / (1 - Real.rpow 2 (-1 / 8 : ℝ)) ^ 2) ∧
    (∀ (Y : ℝ) (n : ℕ), 1 ≤ Y →
      let a := Real.rpow 2 (-1 / 8 : ℝ)
      (∑ j ∈ Finset.range n, Real.log (2 * (Y * (2 : ℝ) ^ j)) * a ^ j) ≤
        (Real.log 2 + Real.log Y) * (1 - a)⁻¹ + Real.log 2 * (a / (1 - a) ^ 2)) := by
  have ha : 0 ≤ Real.rpow 2 (-1 / 8 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have ha' : Real.rpow 2 (-1 / 8 : ℝ) < 1 := by
    change (2 : ℝ) ^ (-1 / 8 : ℝ) < 1
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  refine ⟨by ring, ?_, fun n => finite_weighted_geometric _ ha ha' n, ?_⟩
  · intro Y hY j
    change (Y * (2 : ℝ) ^ j) ^ (-1 / 8 : ℝ) =
      Y ^ (-1 / 8 : ℝ) * ((2 : ℝ) ^ (-1 / 8 : ℝ)) ^ j
    have htwo : (0 : ℝ) ≤ 2 := by norm_num
    rw [Real.mul_rpow hY.le (pow_nonneg htwo _),
      ← Real.rpow_natCast_mul htwo, ← Real.rpow_mul_natCast htwo, mul_comm (j : ℝ)]
  · intro Y n hY
    have hY' : 0 < Y := zero_lt_one.trans_le hY
    have htwo : (0 : ℝ) < 2 := by norm_num
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY
    simp only [Real.log_mul htwo.ne' (mul_ne_zero hY'.ne' (pow_ne_zero _ htwo.ne')),
      Real.log_mul hY'.ne' (pow_ne_zero _ htwo.ne'), Real.log_pow]
    simpa only [← add_assoc, mul_comm (Real.log 2)] using
      finite_geometric_linear _ _ _ ha ha' (add_nonneg hlog2 hlogY) hlog2 n

end FareyGoldbach.HorocycleSemiprimeSpectrum.Exponents

namespace FareyGoldbach.HorocycleSemiprimeSpectrum

def oddPrimeFilter : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {q : ℕ | q.Prime ∧ Odd q}

def uniformPowerBound
    (Block : ℕ → Type) (admissible : (q : ℕ) → Block q → Prop)
    (error : (q : ℕ) → Block q → ℝ) (power : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ q in oddPrimeFilter,
      ∀ b : Block q, admissible q b →
        |error q b| ≤ C * Real.rpow (q : ℝ) (power + ε)

def littleOOnOddPrimes (error scale : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∀ᶠ q in oddPrimeFilter, |error q| ≤ η * |scale q|

def bigOOnOddPrimes (error scale : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ᶠ q in oddPrimeFilter, |error q| ≤ C * |scale q|

structure KernelData where
  γ : ℝ
  lam : ℝ
  σ : ℝ
  hγ_pos : 0 < γ
  hγ_half : γ < 1 / 2
  hlam_nonneg : 0 ≤ lam
  hσ_nonneg : 0 ≤ σ
  γI : ℝ
  hγI_pos : 0 < γI
  hγI_one : γI ≤ 1
  W₁ : ℝ → ℂ
  W₂ : ℝ → ℂ
  smooth₁ : ContDiff ℝ ∞ W₁
  smooth₂ : ContDiff ℝ ∞ W₂
  support₁ : Function.support W₁ ⊆ Set.Icc 1 2
  support₂ : Function.support W₂ ⊆ Set.Icc 1 2
  c₁ : ℝ
  c₂ : ℝ
  hc₁ : 0 < c₁
  hc₂ : c₁ < c₂
  imaginary : Bool
  stripped : ℕ → ℝ → ℝ → ℂ
  stripTheta : ℝ
  stripTheta_pos : 0 < stripTheta
  stripTheta_lt_half : stripTheta < 1 / 2
  stripLogPower : ℝ
  stripLogPower_gt_one : 1 < stripLogPower
  roughExponent : ℝ
  hroughExponent : 0 < roughExponent
  roughBandScale : ℕ → ℝ
  roughBandRatio : ℝ
  hroughBandRatio : 1 < roughBandRatio
  roughBandMargin : ℝ
  hroughBandMargin : 0 < roughBandMargin
  hroughBandMarginHalf : roughBandMargin < 1 / 2
  E_cont : ℕ → ℝ
  E_l0 : ℕ → ℝ
  E_cusp : ℕ → ℝ
  typeI_err : ℕ → ℝ
  projNormAt : ℕ → ℕ → ℕ → ℕ → ℝ
  projNorm_nonneg : ∀ q s p r : ℕ, 0 ≤ projNormAt q s p r
  projNorm_mono_order : ∀ q s₁ s₂ p r : ℕ, s₁ ≤ s₂ → projNormAt q s₁ p r ≤ projNormAt q s₂ p r
  primeFamily : ℕ → ℕ × ℕ
  contNonzero : ℕ → ℝ
  oldCusp : ℕ → ℝ
  fullMassSq : ℕ → ℝ
  cuspMassSq : ℕ → ℝ
  FD_normSq : ℕ → ℝ
  Dyad : ℕ → Type
  admissibleDyad : (q : ℕ) → Dyad q → Prop
  dyadScale : (q : ℕ) → Dyad q → ℝ
  dyadPrimes : (q : ℕ) → Dyad q → ℕ × ℕ
  newSparseEighth : (q : ℕ) → Dyad q → ℝ
  shortArcNewMaass : (q : ℕ) → Dyad q → ℝ
  shortArcRest : (q : ℕ) → Dyad q → ℝ
  shortArcDisc : (q : ℕ) → Dyad q → ℝ
  shortArcBase : (q : ℕ) → Dyad q → ℝ
  shortArcSum : (q : ℕ) → Dyad q → ℝ
  shortArcVariance : (q : ℕ) → Dyad q → ℝ
  Block : ℕ → Type
  admissible : (q : ℕ) → Block q → Prop
  blockCuspNorm : (q : ℕ) → Block q → ℝ
  blockModuli : (q : ℕ) → Block q → ℕ × ℕ

def KernelData.weightsNonzero (D : KernelData) : Prop :=
  (∃ x, D.W₁ x ≠ 0) ∧ (∃ y, D.W₂ y ≠ 0)

def comparablePrimePair (p r : ℕ) (R : ℝ) : Prop :=
  p.Prime ∧ r.Prime ∧ p ≠ r ∧
  R / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * R ∧ R / 2 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2 * R

def KernelData.admissiblePrimePair (D : KernelData) (q p r : ℕ) : Prop :=
  comparablePrimePair p r ((q : ℝ) ^ D.γ)

def KernelData.familyNorm (D : KernelData) (q : ℕ) : ℝ :=
  D.projNormAt q 0 (D.primeFamily q).1 (D.primeFamily q).2

/-- The real and imaginary components can be certified with the same hypotheses. -/
def KernelData.component (D : KernelData) (z : ℂ) : ℝ :=
  if D.imaginary then z.im else z.re

noncomputable def KernelData.kernel (D : KernelData) (q : ℕ) (t : ℝ) : ℂ :=
  let M := Real.sqrt (q : ℝ)
  ∑ m ∈ Finset.Icc 1 ⌈2 * M⌉₊, ∑ a ∈ Finset.Icc 1 ⌈2 * M⌉₊,
    D.W₁ ((m : ℝ) / M) * D.W₂ ((a : ℝ) / M) *
      Complex.exp (2 * Real.pi * (t * (m : ℝ) * a / q) * Complex.I)

noncomputable def KernelData.window (D : KernelData) (q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌈D.c₂ * (q : ℝ)⌉₊).filter
    (fun n : ℕ => D.c₁ * (q : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ D.c₂ * (q : ℝ))

noncomputable def KernelData.band (D : KernelData) (q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 ⌈D.c₂ * (q : ℝ)⌉₊) ×ˢ (Finset.Icc 1 ⌈D.c₂ * (q : ℝ)⌉₊)).filter
    (fun a : ℕ × ℕ => a.1.Prime ∧ a.2.Prime ∧ a.1 ≤ a.2 ∧ a.1 * a.2 ∈ D.window q ∧
      (q : ℝ) ^ (25 / 167 : ℝ) ≤ (a.1 : ℝ) ∧ (a.1 : ℝ) ≤ (q : ℝ) ^ (3 / 19 : ℝ))

noncomputable def KernelData.bandCount (D : KernelData) (q : ℕ) : ℕ := (D.band q).card

noncomputable def KernelData.bandSumK (D : KernelData) (q : ℕ) : ℝ :=
  D.component (∑ a ∈ D.band q, D.kernel q (a.1 * a.2 : ℕ))

/-- The fixed-power major-arc cutoff of Theorem 1. -/
noncomputable def KernelData.bandStripCutoff (D : KernelData) (q : ℕ) : ℝ :=
  (q : ℝ) ^ (1 / 2 - D.stripTheta)

/-- The logarithmic major-arc cutoff used for the Eisenstein sample in Theorem 4. -/
noncomputable def KernelData.stripCutoff (D : KernelData) (q : ℕ) : ℝ :=
  Real.sqrt (q : ℝ) / (Real.log (q : ℝ)) ^ D.stripLogPower

noncomputable def KernelData.bandSumJD (D : KernelData) (q : ℕ) : ℝ :=
  D.component (∑ a ∈ D.band q, D.stripped q (D.bandStripCutoff q) (a.1 * a.2 : ℕ))

noncomputable def KernelData.roughRows (D : KernelData) (q : ℕ) : Finset ℕ := by
  classical
  exact (D.window q).filter fun n => ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p * r = n ∧
    D.roughBandScale q ≤ (p : ℝ) ∧ (p : ℝ) ≤ D.roughBandRatio * D.roughBandScale q

noncomputable def KernelData.beyondBandSum (D : KernelData) (q : ℕ) : ℝ := by
  classical
  exact D.component (∑ n ∈ (D.window q).filter (fun n => ∃ p r : ℕ,
    p.Prime ∧ r.Prime ∧ p ≤ r ∧ p * r = n ∧
      (q : ℝ) ^ (1 / 6 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (q : ℝ) ^ D.γ),
    D.kernel q n)

noncomputable def KernelData.roughAbsSum (D : KernelData) (q : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ n ∈ A, ‖D.kernel q n‖

noncomputable def KernelData.roughAbsBand (D : KernelData) (q : ℕ) : ℝ :=
  D.roughAbsSum q (D.roughRows q)

noncomputable def KernelData.fullMoebius (D : KernelData) (q : ℕ) : ℝ :=
  ∑ n ∈ D.window q, (ArithmeticFunction.moebius n : ℝ) * D.component (D.kernel q n)

noncomputable def KernelData.roughCutoff (D : KernelData) (q : ℕ) : ℕ :=
  ⌊(q : ℝ) ^ D.roughExponent⌋₊

noncomputable def KernelData.twistedRough (D : KernelData) (s q : ℕ) : ℝ :=
  Finite.twistedRoughSum (D.window q) s (D.roughCutoff q)
    (fun n => D.component (D.kernel q n))

/-- Coverage of the sampled dyads and the fixed-level coprime blocks. -/
def IndexCoverage (D : KernelData) : Prop :=
  ∀ᶠ q : ℕ in oddPrimeFilter,
    (∃ d : D.Dyad q, D.admissibleDyad q d) ∧
    (∀ d : D.Dyad q, D.admissibleDyad q d →
      0 < D.dyadScale q d ∧
      comparablePrimePair (D.dyadPrimes q d).1 (D.dyadPrimes q d).2 (D.dyadScale q d)) ∧
    (∀ p r : ℕ, D.admissiblePrimePair q p r →
      ∃ d : D.Dyad q, D.admissibleDyad q d ∧ D.dyadPrimes q d = (p,r)) ∧
    (∀ (j p r : ℕ), (q : ℝ) ^ (25 / 167 : ℝ) ≤ (2 : ℝ) ^ j →
      (2 : ℝ) ^ j ≤ (q : ℝ) ^ D.γ → comparablePrimePair p r ((2 : ℝ) ^ j) →
      ∃ d : D.Dyad q, D.admissibleDyad q d ∧
        D.dyadScale q d = (2 : ℝ) ^ j ∧ D.dyadPrimes q d = (p, r)) ∧
    (q : ℝ) ^ D.roughBandMargin ≤ D.roughBandScale q ∧
    D.roughBandScale q ≤ (q : ℝ) ^ (1 - D.roughBandMargin) ∧
    (∀ d : D.Dyad q, D.admissibleDyad q d → ∃ b : D.Block q, D.admissible q b) ∧
    (∀ b : D.Block q, D.admissible q b →
      0 < (D.blockModuli q b).1 ∧ 0 < (D.blockModuli q b).2 ∧
        (D.blockModuli q b).1.Coprime (D.blockModuli q b).2) ∧
    (∀ r v : ℕ, 0 < r → 0 < v → r.Coprime v →
      (r : ℝ) ≤ (q : ℝ) ^ D.γ → (v : ℝ) ≤ (q : ℝ) ^ D.γ →
      ∃ b : D.Block q, D.admissible q b ∧ D.blockModuli q b = (r, v))

noncomputable def scaleSemiprime (q : ℕ) : ℝ :=
  Real.rpow (q : ℝ) (3 / 2 : ℝ) / Real.log (q : ℝ)

noncomputable def scaleRoughBand (q : ℕ) : ℝ :=
  Real.rpow (q : ℝ) (3 / 2 : ℝ) / Real.rpow (Real.log (q : ℝ)) (3 / 2 : ℝ)

def uniformDyadLittleO
    (Dyad : ℕ → Type) (admissibleDyad : (q : ℕ) → Dyad q → Prop)
    (error scale : (q : ℕ) → Dyad q → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∀ᶠ q : ℕ in oddPrimeFilter,
      ∀ d : Dyad q, admissibleDyad q d →
        |error q d| ≤ η * |scale q d|

def FiniteSpec (D : KernelData) : Prop :=
  ((25 : ℝ) / 167 < 3 / 19 ∧ (3 : ℝ) / 19 < 1 / 6 ∧
    (1 : ℝ) / 6 < 1 / 3 ∧ (1 : ℝ) / 3 < 1 / 2) ∧
  ((1 - D.γ) + (3 / 2 + (5 / 2) * D.γ)) / 2 = 5 / 4 + (3 / 4) * D.γ ∧
  ((1 - D.γ) + (3 / 2 + 2 * D.γ)) / 2 = 5 / 4 + D.γ / 2 ∧
  ((1 - D.γ) + (3 / 2 + (5 / 2) * D.γ + D.lam / 2)) / 2 =
    5 / 4 + (3 / 4) * D.γ + D.lam / 4 ∧
  (-1 / 2 + (9 / 4) * D.γ + (1 + D.γ - D.σ) / 8 = (19 * D.γ - 3 - D.σ) / 8)

def SemiprimeCount (D : KernelData) : Prop :=
  littleOOnOddPrimes (fun q => (D.bandCount q : ℝ) -
    (D.c₂ - D.c₁) * ((q : ℝ) / Real.log q) * Real.log (213 / 200 : ℝ))
    (fun q => q / Real.log q)

def Theorem1 (D : KernelData) : Prop :=
  SemiprimeCount D ∧
  littleOOnOddPrimes D.bandSumK scaleSemiprime ∧
  littleOOnOddPrimes D.bandSumJD scaleSemiprime

/-- The uniform rough-set estimate, with the sieve and height parameters kept separate. -/
def RoughSieveEstimate (D : KernelData) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ β : ℝ, 0 < β → ∃ C a U₀ : ℝ, 0 < C ∧ 1 ≤ U₀ ∧
    ∀ᶠ q : ℕ in oddPrimeFilter, ∀ A : Finset ℕ,
      A ⊆ D.window q → (∀ n ∈ A, ∀ p : ℕ, p.Prime → p ∣ n → (q : ℝ)^β < (p : ℝ)) →
      ∀ U T : ℝ, U₀ ≤ U → U ≤ T →
        D.roughAbsSum q A ≤ C * Real.sqrt (q : ℝ) *
          (U * A.card + (q : ℝ) / (U * Real.log q) +
            (q : ℝ) ^ (1 - κ / 2) * T ^ a + (q : ℝ) / T)

def RoughUnionBound (D : KernelData) : Prop :=
  ∀ β : ℝ, 0 < β → ∀ A : ℕ → Finset ℕ, ∀ m : ℕ → ℕ,
    littleOOnOddPrimes (fun q => (m q : ℝ)) (fun q => Real.log q) →
    (∀ᶠ q : ℕ in oddPrimeFilter, 1 ≤ m q ∧ A q ⊆ D.window q ∧
      (∀ n ∈ A q, ∀ p : ℕ, p.Prime → p ∣ n → (q : ℝ)^β < (p : ℝ))) →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      ((A q).card : ℝ) ≤ C * (m q : ℝ) * (q : ℝ) / (Real.log q)^2) →
    bigOOnOddPrimes (fun q => D.roughAbsSum q (A q))
      (fun q => Real.sqrt (m q : ℝ) * scaleRoughBand q)

def Theorem2 (D : KernelData) : Prop :=
  RoughSieveEstimate D ∧ RoughUnionBound D ∧
    bigOOnOddPrimes D.roughAbsBand scaleRoughBand

def PowerSavingTypeI (D : KernelData) : Prop :=
  1 / 2 < D.γI →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      |D.typeI_err q| ≤ C * (q : ℝ) ^ (3 / 2 - δ)

def SquareRootBudget (D : KernelData) (E : ℕ → ℝ) (e : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    Real.sqrt ((q : ℝ) ^ (1 - D.γ) * |E q|) ≤ C * (q : ℝ) ^ (e + ε)

def Theorem3 (D : KernelData) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    |D.E_cont q| ≤ C * Real.rpow (q : ℝ) (3 / 2 + (5 / 2) * D.γ + ε)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    |D.E_l0 q| ≤ C * Real.rpow (q : ℝ) (3 / 2 + 2 * D.γ + ε)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    |D.typeI_err q| ≤ C * Real.rpow (q : ℝ) (2 - D.γI + ε)) ∧
  SquareRootBudget D D.E_cont (5 / 4 + (3 / 4) * D.γ) ∧
  SquareRootBudget D D.E_l0 (5 / 4 + D.γ / 2) ∧ PowerSavingTypeI D

def ProjectionUpper (D : KernelData) (α : ℝ) : Prop :=
  ∀ s : ℕ, ∃ k C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    ∀ p r : ℕ, D.admissiblePrimePair q p r →
      D.projNormAt q s p r ≤ C * (q : ℝ) ^ (-α * D.γ) * (Real.log (q : ℝ)) ^ k

def FamilyProjectionLower (D : KernelData) : Prop :=
  D.weightsNonzero → ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    D.admissiblePrimePair q (D.primeFamily q).1 (D.primeFamily q).2 ∧
    c * (q : ℝ) ^ (-D.γ / 2) ≤ D.familyNorm q

def FamilyProjectionAllOrders (D : KernelData) : Prop :=
  D.weightsNonzero → ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    D.admissiblePrimePair q (D.primeFamily q).1 (D.primeFamily q).2 ∧
    0 < c * (q : ℝ) ^ (-D.γ / 2) ∧
    ∀ s : ℕ, c * (q : ℝ) ^ (-D.γ / 2) ≤
      D.projNormAt q s (D.primeFamily q).1 (D.primeFamily q).2

def EisensteinNonzero (D : KernelData) : Prop :=
  D.weightsNonzero → ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : ℕ in oddPrimeFilter, c ≤ D.FD_normSq q

def Theorem4 (D : KernelData) : Prop :=
  ProjectionUpper D (1 / 2) ∧ FamilyProjectionLower D ∧ EisensteinNonzero D ∧
  (D.weightsNonzero → ¬ ProjectionUpper D 1) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    |D.contNonzero q| ≤ C * Real.rpow (q : ℝ) (-1 / 2 + D.γ + ε)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    |D.oldCusp q| ≤ C * Real.rpow (q : ℝ) (-3 / 8 + (15 / 8) * D.γ + ε)) ∧
  littleOOnOddPrimes (fun q => D.cuspMassSq q - (D.FD_normSq q) ^ 2) (fun _ => 1) ∧
  FamilyProjectionAllOrders D

def JointCuspBudgetSpec (D : KernelData) : Prop :=
  uniformPowerBound D.Block D.admissible D.blockCuspNorm (D.lam / 2)

def EnhancedTypeII (D : KernelData) : Prop :=
  3 * D.γ + D.lam < 1 →
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      Real.sqrt (Real.rpow (q : ℝ) (1 - D.γ) * |D.E_cusp q|) ≤
        C * Real.rpow (q : ℝ) (3 / 2 - δ)

def SparseNewEighthSpec (D : KernelData) : Prop :=
  19 * D.γ - 3 - D.σ < 0 ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    ∀ d : D.Dyad q, D.admissibleDyad q d →
      |D.newSparseEighth q d| ≤
        C * Real.rpow (q : ℝ) (1 - D.σ + ε) * D.dyadScale q d)

def PrimeShortArcVarianceSpec (D : KernelData) : Prop :=
  uniformDyadLittleO D.Dyad D.admissibleDyad D.shortArcVariance
    (fun q d => (D.dyadScale q d) ^ 2 / Real.rpow (Real.log (q : ℝ)) 4)

def BeyondOneSixth (D : KernelData) : Prop :=
  littleOOnOddPrimes D.beyondBandSum scaleSemiprime

def TwistedRoughCancellationSpec (D : KernelData) : Prop :=
  ∀ s : ℕ, Squarefree s → 0 < s →
    littleOOnOddPrimes (fun q => D.twistedRough s q) scaleSemiprime

def FullMoebius (D : KernelData) : Prop :=
  littleOOnOddPrimes D.fullMoebius scaleSemiprime

structure UnconditionalAnalyticSpec (D : KernelData) : Prop where
  indices : IndexCoverage D
  semiprime_count : SemiprimeCount D
  semiprime_limit_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U → ∀ η δ : ℝ, 0 < η → 0 < δ →
      ∀ᶠ q : ℕ in oddPrimeFilter,
        |D.bandSumK q| ≤ C * (U * (η + δ) + U⁻¹) * |scaleSemiprime q|
  major_arc_strip_band :
    littleOOnOddPrimes (fun q => D.bandSumJD q - D.bandSumK q) scaleSemiprime
  rough_band_sieve : RoughSieveEstimate D
  rough_band_rows :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      D.roughRows q ⊆ D.window q ∧
      (∀ n ∈ D.roughRows q, ∀ p : ℕ, p.Prime → p ∣ n → (q : ℝ)^β < (p : ℝ)) ∧
      ((D.roughRows q).card : ℝ) ≤ C * (q : ℝ) / (Real.log q)^2
  continuous_and_zero_and_typeI :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      |D.E_cont q| ≤ C * (q : ℝ) ^ (2 * (5 / 4 + (3 / 4) * D.γ) - (1 - D.γ) + ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      |D.E_l0 q| ≤ C * (q : ℝ) ^ ((1 - D.γ) + 1 / 2 + 3 * D.γ + ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      |D.typeI_err q| ≤ C * Real.rpow (q : ℝ) (1 - D.γI + ε) *
        (Real.rpow (q : ℝ) D.γI + (q : ℝ) * Real.log (q : ℝ)))
  cusp_block_aggregation :
    ∀ α : ℝ,
      uniformPowerBound D.Block D.admissible D.blockCuspNorm α →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
        |D.E_cusp q| ≤ C * Real.rpow (q : ℝ) ((1 - D.γ) + 1 / 2 + (7 / 2) * D.γ + α + ε)
  projNorm_nonneg : ∀ q s p r : ℕ, 0 ≤ D.projNormAt q s p r
  projNorm_mono_order : ∀ q s₁ s₂ p r : ℕ,
    s₁ ≤ s₂ → D.projNormAt q s₁ p r ≤ D.projNormAt q s₂ p r
  eisenstein_projection_and_traces :
    ProjectionUpper D (1 / 2) ∧ FamilyProjectionLower D ∧ EisensteinNonzero D ∧
    (∀ᶠ q : ℕ in oddPrimeFilter,
      D.admissiblePrimePair q (D.primeFamily q).1 (D.primeFamily q).2) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      |D.contNonzero q| ≤ C * Real.rpow (q : ℝ) (-(1 + D.γ) / 2 + 2 * D.γ + ε) * D.familyNorm q) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      |D.oldCusp q| ≤ C * Real.rpow (q : ℝ) (-3 / 8 + (15 / 8) * D.γ + ε))
  cusp_mass_decomposition :
    littleOOnOddPrimes (fun q => D.fullMassSq q - (D.FD_normSq q) ^ 2) (fun _ => 1) ∧
    littleOOnOddPrimes (fun q => D.fullMassSq q - D.cuspMassSq q) (fun _ => 1)
  dyad_scale_range :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      ∀ d : D.Dyad q, D.admissibleDyad q d →
        c₁ ≤ D.dyadScale q d ∧ D.dyadScale q d ≤ C₁ * Real.rpow (q : ℝ) D.γ
  short_arc_spectral_split :
    (∀ᶠ q : ℕ in oddPrimeFilter, ∀ d : D.Dyad q, D.admissibleDyad q d →
      |D.shortArcDisc q d| ≤ |D.shortArcNewMaass q d| + |D.shortArcRest q d|) ∧
    (∃ η_rest C : ℝ, 0 < η_rest ∧ 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      ∀ d : D.Dyad q, D.admissibleDyad q d →
        |D.shortArcRest q d| ≤ C * Real.rpow (q : ℝ) (-η_rest))
  sparse_holder_to_new_maass :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      ∀ d : D.Dyad q, D.admissibleDyad q d →
        |D.shortArcNewMaass q d| ≤
          C * Real.rpow (q : ℝ) (-1 / 2 + ε) * Real.rpow (D.dyadScale q d) (9 / 4 : ℝ) *
            Real.rpow |D.newSparseEighth q d| (1 / 8 : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      ∀ d : D.Dyad q, D.admissibleDyad q d →
        |D.shortArcSum q d| ≤ |D.shortArcBase q d| +
          C * ((D.dyadScale q d) ^ 2 / (Real.log (q : ℝ)) ^ 2) * |D.shortArcDisc q d|)
  diagonal_haar_small :
    uniformDyadLittleO D.Dyad D.admissibleDyad D.shortArcBase
      (fun q d => (D.dyadScale q d)^2 / (Real.log q)^3)
  variance_to_short_arc_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      ∀ d : D.Dyad q, D.admissibleDyad q d →
        |D.shortArcSum q d| ≤ |D.shortArcBase q d| +
          C * (D.dyadScale q d / Real.log (q : ℝ)) * Real.sqrt |D.shortArcVariance q d|
  short_arc_sum_to_beyond_band :
    uniformDyadLittleO D.Dyad D.admissibleDyad D.shortArcSum
      (fun q d => (D.dyadScale q d) ^ 2 / (Real.log (q : ℝ)) ^ 3) →
    BeyondOneSixth D
  rough_sector_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 4 ≤ Y →
      ∀ η : ℝ, 0 < η → ∀ᶠ q : ℕ in oddPrimeFilter,
        |D.fullMoebius q -
          ∑ s ∈ Finite.smoothSquarefreeDivisors Y, D.twistedRough s q| ≤
          (C * (1 + Real.log (Y : ℝ)) * Real.rpow (Y : ℝ) (-1 / 8 : ℝ) + η) *
            |scaleSemiprime q|

theorem oddPrimeFilter_neBot : NeBot oddPrimeFilter := by
  rw [oddPrimeFilter, inf_principal_neBot_iff]
  intro U hU
  obtain ⟨N, hN⟩ := eventually_atTop.1 hU
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (max 3 N)
  refine ⟨q, hN q ((le_max_right _ _).trans hq), hp, ?_⟩
  rcases hp.eq_two_or_odd with he | ho
  · have := (le_max_left 3 N).trans hq
    omega
  · exact Nat.odd_iff.mpr ho

private theorem natReal_tendsto : Tendsto (fun n : ℕ => (n : ℝ)) oddPrimeFilter atTop :=
  tendsto_natCast_atTop_atTop.mono_left (inf_le_left : oddPrimeFilter ≤ atTop)

private theorem eventually_log_one : ∀ᶠ q : ℕ in oddPrimeFilter, 1 ≤ Real.log (q : ℝ) :=
  (Real.tendsto_log_atTop.comp natReal_tendsto).eventually (eventually_ge_atTop 1)

private theorem eventually_base_one : ∀ᶠ q : ℕ in oddPrimeFilter, 1 ≤ (q : ℝ) :=
  natReal_tendsto.eventually (eventually_ge_atTop 1)

private theorem logPowerBound (k : ℝ) {e c : ℝ} (he : 0 < e) (hc : 0 < c) :
    ∀ᶠ q : ℕ in oddPrimeFilter,
      Real.rpow (Real.log (q : ℝ)) k ≤ c * Real.rpow (q : ℝ) e := by
  have h := ((Exponents.sieve_cutoff_exponents.2.2.2.2.2 k e he).comp_tendsto
    natReal_tendsto).bound hc
  filter_upwards [h, eventually_log_one, eventually_base_one] with q hq hl hb
  change Real.log (q : ℝ) ^ k ≤ c * (q : ℝ) ^ e
  change ‖Real.log (q : ℝ) ^ k‖ ≤ c * ‖(q : ℝ) ^ e‖ at hq
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (show 0 ≤ Real.log (q : ℝ) by linarith) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (show 0 ≤ (q : ℝ) by linarith) _)] at hq
  exact hq

theorem finiteSpec_holds (D : KernelData) : FiniteSpec D := by
  unfold FiniteSpec
  exact ⟨Exponents.critical_chain (F := ℝ), (Exponents.continuous_bilinear_exponent D.γ).1,
    (Exponents.completed_zero_exponent D.γ).1, (Exponents.joint_loss_exponent D.γ D.lam).1,
    (Exponents.sarnak_ubis_exponent D.γ D.σ 0).1⟩

theorem theorem1_assembly (D : KernelData) (A : UnconditionalAnalyticSpec D) :
    Theorem1 D := by
  obtain ⟨C, hC, hbound⟩ := A.semiprime_limit_bound
  have hK : littleOOnOddPrimes D.bandSumK scaleSemiprime := by
    intro tol ht
    let U := 1 + 4 * C / tol
    have hU : 1 ≤ U := by
      dsimp [U]
      have : 0 ≤ 4 * C / tol := by positivity
      linarith
    have hUp : 0 < U := lt_of_lt_of_le zero_lt_one hU
    let width := tol / (8 * C * U)
    have hw : 0 < width := by dsimp [width]; positivity
    have htinv : C * U⁻¹ ≤ tol / 4 := by
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ hUp).2
      dsimp [U]
      field_simp
      nlinarith
    have htwidth : C * (U * (width + width)) = tol / 4 := by
      dsimp [width]
      field_simp
      ring
    filter_upwards [hbound U hU width width hw hw] with q hq
    refine hq.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [mul_add, htwidth]
    linarith
  refine ⟨A.semiprime_count, hK, ?_⟩
  intro tol ht
  filter_upwards [hK (tol / 2) (by positivity),
    A.major_arc_strip_band (tol / 2) (by positivity)] with q hk hs
  calc
    |D.bandSumJD q| = |D.bandSumK q + (D.bandSumJD q - D.bandSumK q)| := by
      congr 1
      ring
    _ ≤ |D.bandSumK q| + |D.bandSumJD q - D.bandSumK q| := abs_add_le ..
    _ ≤ tol * |scaleSemiprime q| := by linarith

private theorem typeII_and_typeI_powers (D : KernelData) (A : UnconditionalAnalyticSpec D) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      |D.E_cont q| ≤ C * (q : ℝ) ^ (3 / 2 + (5 / 2) * D.γ + ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      |D.E_l0 q| ≤ C * (q : ℝ) ^ (3 / 2 + 2 * D.γ + ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      |D.typeI_err q| ≤ C * (q : ℝ) ^ (2 - D.γI + ε)) := by
  obtain ⟨hc, hz, hi⟩ := A.continuous_and_zero_and_typeI
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨C, hC, h⟩ := hc ε hε
    refine ⟨C, hC, ?_⟩
    have ep : 2 * (5 / 4 + (3 / 4) * D.γ) - (1 - D.γ) + ε =
        3 / 2 + (5 / 2) * D.γ + ε := by ring
    simpa only [ep] using h
  · intro ε hε
    obtain ⟨C, hC, h⟩ := hz ε hε
    refine ⟨C, hC, ?_⟩
    have ep : (1 - D.γ) + 1 / 2 + 3 * D.γ + ε =
        3 / 2 + 2 * D.γ + ε := by ring
    simpa only [ep] using h
  · intro ε hε
    obtain ⟨C, hC, hI⟩ := hi (ε / 2) (by positivity)
    refine ⟨2 * C, by positivity, ?_⟩
    filter_upwards [hI, eventually_base_one, logPowerBound 1 (half_pos hε) zero_lt_one]
      with q hI hq hl
    let x : ℝ := q
    change |D.typeI_err q| ≤ 2 * C * x ^ (2 - D.γI + ε)
    have hx : 0 ≤ x := by positivity
    have hγ : D.γI ≤ 1 + ε / 2 := by linarith [D.hγI_one]
    change Real.log x ^ (1 : ℝ) ≤ 1 * x ^ (ε / 2) at hl
    rw [Real.rpow_one, one_mul] at hl
    have ha : x ^ D.γI ≤ x ^ (1 + ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hq hγ
    have hb : x * Real.log x ≤ x ^ (1 + ε / 2) := by
      rw [Real.rpow_add (by linarith : 0 < x), Real.rpow_one]
      exact mul_le_mul_of_nonneg_left hl hx
    calc
      |D.typeI_err q| ≤ C * x ^ (1 - D.γI + ε / 2) *
          (x ^ D.γI + x * Real.log x) := hI
      _ ≤ C * x ^ (1 - D.γI + ε / 2) * (2 * x ^ (1 + ε / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * C * x ^ (2 - D.γI + ε) := by
        rw [show 2 - D.γI + ε = (1 - D.γI + ε / 2) + (1 + ε / 2) by ring,
          Real.rpow_add (by linarith : 0 < x) (1 - D.γI + ε / 2) (1 + ε / 2)]
        ring


private theorem sqrt_power_budget (D : KernelData) (E : ℕ → ℝ) (e f : ℝ)
    (he : ((1 - D.γ) + e) / 2 = f)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      |E q| ≤ C * (q : ℝ) ^ (e + ε)) : SquareRootBudget D E f := by
  intro ε hε
  obtain ⟨C, hC, hm⟩ := h (2 * ε) (by positivity)
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, ?_⟩
  filter_upwards [hm, eventually_base_one] with q hq hbase
  have hx : 0 < (q : ℝ) := by linarith
  calc
    _ ≤ Real.sqrt ((q : ℝ) ^ (1 - D.γ) * (C * (q : ℝ) ^ (e + 2 * ε))) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hq (by positivity))
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add hx, Real.sqrt_mul hC.le]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
      congr 1
      linarith

theorem typeI_saving_above_half (D : KernelData)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      |D.typeI_err q| ≤ C * (q : ℝ) ^ (2 - D.γI + ε)) : PowerSavingTypeI D := by
  intro hγ
  let δ := (D.γI - 1 / 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨C, hC, hq⟩ := h δ hδ
  refine ⟨δ, C, hδ, hC, ?_⟩
  have he : 2 - D.γI + δ = 3 / 2 - δ := by dsimp [δ]; ring
  simpa only [he] using hq

theorem theorem3_assembly (D : KernelData) (F : FiniteSpec D)
    (A : UnconditionalAnalyticSpec D) : Theorem3 D := by
  obtain ⟨hc, hz, hi⟩ := typeII_and_typeI_powers D A
  exact ⟨hc, hz, hi, sqrt_power_budget D D.E_cont _ _ F.2.1 hc,
    sqrt_power_budget D D.E_l0 _ _ F.2.2.1 hz, typeI_saving_above_half D hi⟩

theorem projNorm_pos_all_orders (D : KernelData)
    (hmono : ∀ q s₁ s₂ p r : ℕ, s₁ ≤ s₂ → D.projNormAt q s₁ p r ≤ D.projNormAt q s₂ p r)
    (hl : FamilyProjectionLower D) : FamilyProjectionAllOrders D := by
  intro hw
  obtain ⟨c, hc, hlow⟩ := hl hw
  refine ⟨c, hc, ?_⟩
  filter_upwards [hlow, eventually_base_one] with q hq hbase
  have hqpos : 0 < (q : ℝ) := lt_of_lt_of_le zero_lt_one hbase
  refine ⟨hq.1, mul_pos hc (Real.rpow_pos_of_pos hqpos _), ?_⟩
  intro s
  exact hq.2.trans (hmono q 0 s _ _ (Nat.zero_le s))

/-- The family attaining the lower bound is tested against the very same uniform norm. -/
theorem projNorm_rules_out_alpha_one (D : KernelData) (hl : FamilyProjectionLower D)
    (hw : D.weightsNonzero) : ¬ ProjectionUpper D 1 := by
  intro hu
  obtain ⟨c, hc, hl⟩ := hl hw
  obtain ⟨k, C, hC, hu⟩ := hu 0
  have hγ : 0 < D.γ / 2 := by linarith [D.hγ_pos]
  have hcoef : 0 < c / (2 * C) := by positivity
  have hn := logPowerBound k hγ hcoef
  have contra : ∀ᶠ q : ℕ in oddPrimeFilter, False := by
    filter_upwards [hl, hu, hn, eventually_base_one] with q hl hu hlog hq
    let x : ℝ := q
    have hx : 0 < x := by linarith
    have hh := hl.2.trans (hu _ _ hl.1)
    change c * x ^ (-D.γ / 2) ≤ C * x ^ (-1 * D.γ) * Real.log x ^ k at hh
    have hgap : -1 * D.γ + D.γ / 2 = -D.γ / 2 := by
      have h₁ := (Exponents.continuous_alias_exponent D.γ (1 : ℝ)).1
      have h₂ := (Exponents.continuous_alias_exponent D.γ (1 / 2 : ℝ)).1
      linarith
    have hupper : C * x ^ (-1 * D.γ) * Real.log x ^ k ≤ (c / 2) * x ^ (-D.γ / 2) := by
      calc
        _ ≤ C * x ^ (-1 * D.γ) * ((c / (2 * C)) * x ^ (D.γ / 2)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = _ := by
          have har : C * (c / (2 * C)) = c / 2 := by field_simp
          rw [show C * x ^ (-1 * D.γ) * (c / (2 * C) * x ^ (D.γ / 2)) =
            (C * (c / (2 * C))) * (x ^ (-1 * D.γ) * x ^ (D.γ / 2)) by ring,
            har, ← Real.rpow_add hx, hgap]
    have hxpos := Real.rpow_pos_of_pos hx (-D.γ / 2)
    have hle := (le_of_mul_le_mul_right (hh.trans hupper) hxpos)
    linarith
  let _ : NeBot oddPrimeFilter := oddPrimeFilter_neBot
  exact contra.exists.choose_spec

theorem unconditional_outputs_nonzero (D : KernelData) (h : Theorem4 D)
    (hw : D.weightsNonzero) :
    ∀ᶠ q : ℕ in oddPrimeFilter, 0 < D.FD_normSq q ∧ 0 < D.cuspMassSq q := by
  obtain ⟨_, _, hfd, _, _, _, hmass, _⟩ := h
  obtain ⟨c, hc, hf⟩ := hfd hw
  filter_upwards [hf, hmass (c^2 / 2) (by positivity)] with q hfd hmass
  have hsq : c ^ 2 ≤ D.FD_normSq q ^ 2 := by nlinarith
  have hm := (abs_le.mp (by simpa using hmass :
      |D.cuspMassSq q - D.FD_normSq q ^ 2| ≤ c ^ 2 / 2)).1
  exact ⟨hc.trans_le hfd, by nlinarith⟩

private theorem rough_sieve_optimized (D : KernelData) (A : RoughSieveEstimate D)
    (β : ℝ) (hβ : 0 < β) (S : ℕ → Finset ℕ) (m : ℕ → ℕ)
    (hm : littleOOnOddPrimes (fun q => (m q : ℝ)) (fun q => Real.log q))
    (hrough : ∀ᶠ q : ℕ in oddPrimeFilter, 1 ≤ m q ∧ S q ⊆ D.window q ∧
      (∀ n ∈ S q, ∀ p : ℕ, p.Prime → p ∣ n → (q : ℝ)^β < (p : ℝ)))
    (hcard : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      ((S q).card : ℝ) ≤ C * (m q : ℝ) * (q : ℝ) / (Real.log q)^2) :
    bigOOnOddPrimes (fun q => D.roughAbsSum q (S q))
      (fun q => Real.sqrt (m q : ℝ) * scaleRoughBand q) := by
  obtain ⟨κ, hκ, hβEstimate⟩ := A
  obtain ⟨C, a, U₀, hC, hU₀, ha⟩ := hβEstimate β hβ
  obtain ⟨C₁, hC₁, hc⟩ := hcard
  have hU₀p : 0 < U₀ := by linarith
  have ht : 0 < (U₀ ^ 2)⁻¹ := by positivity
  refine ⟨C * (C₁ + 3), by positivity, ?_⟩
  filter_upwards [ha, hc, hrough, hm _ ht, eventually_base_one, eventually_log_one,
    logPowerBound (2 * a + 2) (half_pos hκ) zero_lt_one] with q ha hc hr hm hq hl hlog
  let x : ℝ := q
  let L := Real.log x
  let z := Real.sqrt (m q : ℝ)
  let b := Real.sqrt L
  let U := b / z
  let T := L ^ 2
  let scale := x * z / (b * L)
  have hxp : 0 < x := by linarith
  have hLp : 0 < L := by linarith
  have hz : 0 < z := Real.sqrt_pos.2 (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hr.1)
  have hb := Real.sqrt_pos.2 hLp
  have hz2 : z^2 = (m q : ℝ) := Real.sq_sqrt (by positivity)
  have hb2 : b^2 = L := Real.sq_sqrt hLp.le
  have hz1 : 1 ≤ z := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hr.1)
  have hbL : b ≤ L := by nlinarith
  have hUlo : U₀ ≤ U := by
    have hmul : U₀^2 * (m q : ℝ) ≤ L := by
      change |(m q : ℝ)| ≤ (U₀^2)⁻¹ * |L| at hm
      rw [abs_of_nonneg (by positivity), abs_of_pos hLp, ← div_eq_inv_mul] at hm
      have h := (le_div_iff₀ (by positivity : 0 < U₀^2)).1 hm
      nlinarith
    have hmul' : U₀ * z ≤ b := by
      apply le_of_sq_le_sq _ hb.le
      rw [mul_pow, hz2, hb2]
      exact hmul
    exact (le_div_iff₀ hz).2 hmul'
  have hUhi : U ≤ T := by
    apply (div_le_iff₀ hz).2
    have hLb : L ≤ L ^ 2 := by nlinarith
    calc
      b ≤ L := hbL
      _ ≤ L^2 := hLb
      _ ≤ T * z := by
        simpa [T] using (mul_le_mul_of_nonneg_left hz1 (by positivity : 0 ≤ L^2))
  have hscale : 0 < scale := by dsimp [scale]; positivity
  have hcard' : U * ((S q).card : ℝ) ≤ C₁ * scale := by
    calc
      _ ≤ U * (C₁ * (m q : ℝ) * x / L^2) :=
        mul_le_mul_of_nonneg_left hc (by dsimp [U]; positivity)
      _ = C₁ * scale := by
        dsimp [U, scale]
        rw [← hz2]
        field_simp [show b ≠ 0 from hb.ne']
        exact hb2
  have huTerm : x / (U * L) = scale := by dsimp [U, scale]; field_simp
  have hlarge : x / T ≤ scale := by
    dsimp [T, scale]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hm' : b * L ≤ z * L^2 := by
      calc
        _ ≤ L * L := mul_le_mul_of_nonneg_right hbL hLp.le
        _ = L^2 := by ring
        _ ≤ z * L^2 := by simpa using mul_le_mul_of_nonneg_right hz1 (by positivity : 0 ≤ L^2)
    nlinarith [mul_le_mul_of_nonneg_left hm' hxp.le]
  have hsmall : x ^ (1 - κ / 2) * T ^ a ≤ x / T := by
    change L ^ (2 * a + 2) ≤ 1 * x ^ (κ / 2) at hlog
    rw [one_mul] at hlog
    have ht' : T ^ a * T = L ^ (2 * a + 2) := by
      dsimp [T]
      rw [← Real.rpow_natCast_mul hLp.le, ← Real.rpow_natCast L 2, ← Real.rpow_add hLp]
      norm_num
    rw [le_div_iff₀ (by dsimp [T]; positivity), mul_assoc, ht']
    calc
      _ ≤ x ^ (1 - κ / 2) * x ^ (κ / 2) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = x := by rw [← Real.rpow_add hxp]; ring_nf; simp
  have hrp : b * L = L ^ (3 / 2 : ℝ) := by
    dsimp [b]
    calc
      Real.sqrt L * L = L ^ (1 / 2 : ℝ) * L ^ (1 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_one]
      _ = L ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hLp]; norm_num
  have hxp' : Real.sqrt x * x = x ^ (3 / 2 : ℝ) := by
    calc
      Real.sqrt x * x = x ^ (1 / 2 : ℝ) * x ^ (1 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_one]
      _ = x ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hxp]; norm_num
  change |D.roughAbsSum q (S q)| ≤ C * (C₁ + 3) * |z * scaleRoughBand q|
  have hrn : 0 ≤ D.roughAbsSum q (S q) := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [abs_of_nonneg hrn]
  have hsc : Real.sqrt x * scale = z * scaleRoughBand q := by
    dsimp [scale, scaleRoughBand]
    rw [hrp, ← hxp']
    ring
  calc
    _ ≤ C * Real.sqrt x *
        (U * ((S q).card : ℝ) + x / (U * L) + x ^ (1 - κ / 2) * T ^ a + x / T) :=
      ha (S q) hr.2.1 hr.2.2 U T hUlo hUhi
    _ ≤ C * Real.sqrt x * ((C₁ + 3) * scale) :=
      mul_le_mul_of_nonneg_left (by rw [huTerm]; linarith [hsmall.trans hlarge]) (by positivity)
    _ = C * (C₁ + 3) * |z * scaleRoughBand q| := by
      rw [← hsc, abs_of_nonneg (by positivity)]
      ring

theorem theorem2_assembly (D : KernelData) (A : UnconditionalAnalyticSpec D) :
    Theorem2 D := by
  refine ⟨A.rough_band_sieve, rough_sieve_optimized D A.rough_band_sieve, ?_⟩
  obtain ⟨β, C, hβ, hC, hr⟩ := A.rough_band_rows
  have hm : littleOOnOddPrimes (fun _ => ((1 : ℕ) : ℝ)) (fun q => Real.log q) := by
    intro η hη
    filter_upwards [(Real.tendsto_log_atTop.comp natReal_tendsto).eventually
      (eventually_ge_atTop η⁻¹), eventually_log_one] with q hq hl
    rw [Nat.cast_one, abs_one, abs_of_nonneg (by linarith : 0 ≤ Real.log (q : ℝ))]
    rw [mul_comm η]
    have hh : η⁻¹ ≤ Real.log (q : ℝ) := hq
    exact (inv_le_iff_one_le_mul₀ hη).1 hh
  have he : ∀ᶠ q : ℕ in oddPrimeFilter, 1 ≤ (1 : ℕ) ∧ D.roughRows q ⊆ D.window q ∧
      ∀ n ∈ D.roughRows q, ∀ p : ℕ, p.Prime → p ∣ n → (q : ℝ)^β < (p : ℝ) :=
    hr.mono fun _ h => ⟨le_rfl, h.1, h.2.1⟩
  have hc : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      ((D.roughRows q).card : ℝ) ≤ C * ((1 : ℕ) : ℝ) * (q : ℝ) / (Real.log q)^2 :=
    ⟨C, hC, hr.mono fun _ h => by simpa using h.2.2⟩
  have h := rough_sieve_optimized D A.rough_band_sieve β hβ D.roughRows (fun _ => 1) hm he hc
  have hscale : (fun q => Real.sqrt ((1 : ℕ) : ℝ) * scaleRoughBand q) = scaleRoughBand := by
    funext q
    simp
  rw [hscale] at h
  exact h


theorem theorem4_assembly (D : KernelData) (A : UnconditionalAnalyticSpec D) :
    Theorem4 D := by
  obtain ⟨hp, hl, hfd, hfamily, hc, ho⟩ := A.eisenstein_projection_and_traces
  refine ⟨hp, hl, hfd, projNorm_rules_out_alpha_one D hl, ?_, ho, ?_,
    projNorm_pos_all_orders D A.projNorm_mono_order hl⟩
  · obtain ⟨k, Cp, hCp, hp'⟩ := hp 0
    intro ε hε
    obtain ⟨Cc, hCc, hc'⟩ := hc (ε / 2) (by positivity)
    refine ⟨Cc * Cp, by positivity, ?_⟩
    filter_upwards [hp', hc', hfamily, eventually_base_one,
      logPowerBound k (half_pos hε) zero_lt_one] with q hpq hcq hfam hq hlog
    have hpq' := hpq _ _ hfam
    have heq : -(1 / 2 : ℝ) * D.γ = -D.γ / 2 := by ring
    rw [heq] at hpq'
    let x : ℝ := q
    have hx : 0 < x := by linarith
    rw [one_mul] at hlog
    calc
      |D.contNonzero q| ≤ Cc * x ^ (-(1 + D.γ) / 2 + 2 * D.γ + ε / 2) *
          D.familyNorm q := hcq
      _ ≤ Cc * x ^ (-(1 + D.γ) / 2 + 2 * D.γ + ε / 2) *
          (Cp * x ^ (-D.γ / 2) * Real.log x ^ k) :=
        mul_le_mul_of_nonneg_left hpq' (by positivity)
      _ ≤ Cc * x ^ (-(1 + D.γ) / 2 + 2 * D.γ + ε / 2) *
          (Cp * x ^ (-D.γ / 2) * x ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by positivity)) (by positivity)
      _ = Cc * Cp * x ^ (-1 / 2 + D.γ + ε) := by
        have hpow : x ^ (-(1 + D.γ) / 2 + 2 * D.γ + ε / 2) *
            (x ^ (-D.γ / 2) * x ^ (ε / 2)) = x ^ (-1 / 2 + D.γ + ε) := by
          rw [← Real.rpow_add hx, ← Real.rpow_add hx]
          congr 1
          have he := (Exponents.continuous_alias_exponent D.γ (1 / 2)).1
          linarith
        linear_combination Cc * Cp * hpow
  · obtain ⟨hm, hcusp⟩ := A.cusp_mass_decomposition
    intro ε hε
    filter_upwards [hm (ε / 2) (by positivity), hcusp (ε / 2) (by positivity)]
      with q hm hc
    calc
      |D.cuspMassSq q - (D.FD_normSq q) ^ 2| =
          |(D.fullMassSq q - (D.FD_normSq q) ^ 2) -
            (D.fullMassSq q - D.cuspMassSq q)| := by congr 1; ring
      _ ≤ |D.fullMassSq q - (D.FD_normSq q) ^ 2| +
          |D.fullMassSq q - D.cuspMassSq q| := by
        rw [sub_eq_add_neg (D.fullMassSq q - (D.FD_normSq q) ^ 2)]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      _ ≤ ε * |(1 : ℝ)| := by
        norm_num at hm hc ⊢
        linarith

theorem enhancedTypeII_assembly (D : KernelData) (A : UnconditionalAnalyticSpec D)
    (J : JointCuspBudgetSpec D) : EnhancedTypeII D := by
  intro h
  let δ := (1 - 3 * D.γ - D.lam) / 8
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨C, hC, he⟩ := A.cusp_block_aggregation (D.lam / 2) J (2 * δ) (by positivity)
  refine ⟨δ, hδ, Real.sqrt C, Real.sqrt_pos.2 hC, ?_⟩
  filter_upwards [he, eventually_base_one] with q hq hbase
  let x : ℝ := q
  have hx : 0 < x := by linarith
  have hexp : (1 - D.γ) + ((1 - D.γ) + 1 / 2 + (7 / 2) * D.γ + D.lam / 2 + 2 * δ) =
      2 * (3 / 2 - δ) := by dsimp [δ]; ring
  calc
    Real.sqrt (x ^ (1 - D.γ) * |D.E_cusp q|) ≤
        Real.sqrt (x ^ (1 - D.γ) *
          (C * x ^ ((1 - D.γ) + 1 / 2 + (7 / 2) * D.γ + D.lam / 2 + 2 * δ))) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hq (by positivity))
    _ = Real.sqrt C * x ^ (3 / 2 - δ) := by
      rw [mul_left_comm, ← Real.rpow_add hx, hexp, Real.sqrt_mul hC.le]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
      congr 1
      ring


private theorem log_times_saving (a : ℝ) (ha : 0 < a) {tol : ℝ} (ht : 0 < tol) :
    ∀ᶠ q : ℕ in oddPrimeFilter,
      Real.log (q : ℝ) * (q : ℝ) ^ (-a) ≤ tol := by
  filter_upwards [logPowerBound 1 ha ht, eventually_base_one] with q hlog hq
  change Real.log (q : ℝ) ^ (1 : ℝ) ≤ tol * (q : ℝ) ^ a at hlog
  rw [Real.rpow_one] at hlog
  calc
    Real.log (q : ℝ) * (q : ℝ) ^ (-a)
        ≤ (tol * (q : ℝ) ^ a) * (q : ℝ) ^ (-a) :=
      mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = tol := by
      rw [mul_assoc, ← Real.rpow_add (by linarith : 0 < (q : ℝ))]
      simp

private theorem sparse_to_uniform (D : KernelData) (A : UnconditionalAnalyticSpec D)
    (S : SparseNewEighthSpec D) :
    uniformDyadLittleO D.Dyad D.admissibleDyad D.shortArcSum
      (fun q d => (D.dyadScale q d) ^ 2 / (Real.log (q : ℝ)) ^ 3) := by
  obtain ⟨hne, hm⟩ := S
  obtain ⟨c₁, C₁, hc₁, hC₁, hr⟩ := A.dyad_scale_range
  obtain ⟨hholder, hsum⟩ := A.sparse_holder_to_new_maass
  obtain ⟨htri, a, Ca, ha, hCa, hra⟩ := A.short_arc_spectral_split
  obtain ⟨Cs, hCs, hs⟩ := hsum
  let e : ℝ := (19 * D.γ - 3 - D.σ) / 8
  let τ : ℝ := -e / 4
  have hτ : 0 < τ := by dsimp [τ, e]; linarith
  obtain ⟨Cm, hCm, hm⟩ := hm τ hτ
  obtain ⟨Ch, hCh, hh⟩ := hholder τ hτ
  let Cp := Ch * C₁ ^ (9 / 4 : ℝ) * (Cm * C₁) ^ (1 / 8 : ℝ)
  have hCp : 0 < Cp := by dsimp [Cp]; positivity
  have hnew : ∀ᶠ q : ℕ in oddPrimeFilter,
      ∀ d : D.Dyad q, D.admissibleDyad q d →
        |D.shortArcNewMaass q d| ≤ Cp * (q : ℝ) ^ (-τ) := by
    filter_upwards [hr, hm, hh, eventually_base_one] with q hr hm hh hbase
    intro d hd
    let x : ℝ := q
    let R := D.dyadScale q d
    have hx : 0 < x := by linarith
    have hR : 0 < R := lt_of_lt_of_le hc₁ (hr d hd).1
    have hRup : R ≤ C₁ * x ^ D.γ := (hr d hd).2
    have hm' : |D.newSparseEighth q d| ≤ (Cm * C₁) * x ^ (1 - D.σ + τ + D.γ) := by
      calc
        |D.newSparseEighth q d| ≤ Cm * x ^ (1 - D.σ + τ) * R := hm d hd
        _ ≤ Cm * x ^ (1 - D.σ + τ) * (C₁ * x ^ D.γ) := by gcongr
        _ = _ := by rw [Real.rpow_add hx (1 - D.σ + τ) D.γ]; ring
    have hb : e + (9 / 8) * τ ≤ -τ := by dsimp [τ]; linarith [show e < 0 by dsimp [e]; linarith]
    calc
      |D.shortArcNewMaass q d| ≤ Ch * x ^ (-1 / 2 + τ) * R ^ (9 / 4 : ℝ) *
          |D.newSparseEighth q d| ^ (1 / 8 : ℝ) := hh d hd
      _ ≤ Ch * x ^ (-1 / 2 + τ) * (C₁ * x ^ D.γ) ^ (9 / 4 : ℝ) *
          ((Cm * C₁) * x ^ (1 - D.σ + τ + D.γ)) ^ (1 / 8 : ℝ) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hR.le hRup (by norm_num)) (by positivity)
        · exact Real.rpow_le_rpow (abs_nonneg _) hm' (by norm_num)
        · positivity
        · positivity
      _ = Cp * x ^ (e + (9 / 8) * τ) := by
        rw [Real.mul_rpow hC₁.le (by positivity), Real.mul_rpow (by positivity : 0 ≤ Cm * C₁)
          (by positivity), ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le]
        have hpow : x ^ (-1 / 2 + τ) * x ^ (D.γ * (9 / 4)) *
            x ^ ((1 - D.σ + τ + D.γ) * (1 / 8)) = x ^ (e + (9 / 8) * τ) := by
          rw [← Real.rpow_add hx, ← Real.rpow_add hx]
          congr 1
          dsimp [e]
          ring
        dsimp [Cp]
        linear_combination (Ch * C₁ ^ (9 / 4 : ℝ) * (Cm * C₁) ^ (1 / 8 : ℝ)) * hpow
      _ ≤ Cp * x ^ (-τ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase hb) hCp.le
  intro η hη
  filter_upwards [hnew, hra, htri, hs, eventually_log_one,
    A.diagonal_haar_small (η / 2) (by positivity),
    log_times_saving τ hτ (show 0 < η / (4 * Cs * Cp) by positivity),
    log_times_saving a ha (show 0 < η / (4 * Cs * Ca) by positivity)]
    with q hn hra ht hs hlog hbase hl₁ hl₂
  intro d hd
  let x : ℝ := q
  let L := Real.log x
  let R := D.dyadScale q d
  have hL : 0 < L := by linarith
  have hn' := hn d hd
  have ha' := hra d hd
  have hD : L * |D.shortArcDisc q d| ≤ η / (2 * Cs) := by
    have h₁ := mul_le_mul_of_nonneg_left hl₁ hCp.le
    have h₂ := mul_le_mul_of_nonneg_left hl₂ hCa.le
    have hnum₁ : Cp * (η / (4 * Cs * Cp)) = η / (4 * Cs) := by field_simp
    have hnum₂ : Ca * (η / (4 * Cs * Ca)) = η / (4 * Cs) := by field_simp
    have hnum : η / (4 * Cs) + η / (4 * Cs) = η / (2 * Cs) := by ring
    calc
      L * |D.shortArcDisc q d| ≤ L * (|D.shortArcNewMaass q d| + |D.shortArcRest q d|) :=
        mul_le_mul_of_nonneg_left (ht d hd) hL.le
      _ ≤ L * (Cp * x ^ (-τ) + Ca * x ^ (-a)) :=
        mul_le_mul_of_nonneg_left (add_le_add hn' ha') hL.le
      _ = Cp * (L * x ^ (-τ)) + Ca * (L * x ^ (-a)) := by ring
      _ ≤ η / (2 * Cs) := (add_le_add h₁ h₂).trans_eq ((congrArg₂ (· + ·) hnum₁ hnum₂).trans hnum)
  have hdisc : |D.shortArcDisc q d| ≤ η / (2 * Cs) / L := by
    apply (le_div_iff₀ hL).2
    simpa [mul_comm] using hD
  rw [abs_of_nonneg (by positivity : 0 ≤ R ^ 2 / L ^ 3)]
  have hbase' := hbase d hd
  change |D.shortArcBase q d| ≤ (η / 2) * |R^2 / L^3| at hbase'
  rw [abs_of_nonneg (by positivity : 0 ≤ R ^ 2 / L ^ 3)] at hbase'
  calc
    |D.shortArcSum q d| ≤ |D.shortArcBase q d| +
        Cs * (R ^ 2 / L ^ 2) * |D.shortArcDisc q d| := hs d hd
    _ ≤ (η / 2) * (R ^ 2 / L ^ 3) +
        Cs * (R ^ 2 / L ^ 2) * (η / (2 * Cs) / L) :=
      add_le_add hbase' (mul_le_mul_of_nonneg_left hdisc (by positivity))
    _ = η * (R ^ 2 / L ^ 3) := by field_simp; ring

private theorem variance_to_uniform (D : KernelData) (A : UnconditionalAnalyticSpec D)
    (V : PrimeShortArcVarianceSpec D) :
    uniformDyadLittleO D.Dyad D.admissibleDyad D.shortArcSum
      (fun q d => (D.dyadScale q d) ^ 2 / (Real.log (q : ℝ)) ^ 3) := by
  obtain ⟨C, hC, hs⟩ := A.variance_to_short_arc_sum
  obtain ⟨c, _, hc, _, hr⟩ := A.dyad_scale_range
  intro η hη
  let k := η / (2 * C)
  have hk : 0 < k := div_pos hη (by positivity)
  filter_upwards [V (k ^ 2) (by positivity), hs, hr, eventually_log_one,
    A.diagonal_haar_small (η / 2) (by positivity)]
    with q hv hs hr hlog hbase
  intro d hd
  let L := Real.log (q : ℝ)
  let R := D.dyadScale q d
  have hL : 0 < L := by linarith
  have hR : 0 < R := hc.trans_le (hr d hd).1
  have hv' := hv d hd
  change |D.shortArcVariance q d| ≤ k ^ 2 * |R ^ 2 / Real.rpow L 4| at hv'
  have hfour : Real.rpow L 4 = L ^ (4 : ℕ) := by exact Real.rpow_natCast L 4
  rw [hfour] at hv'
  rw [abs_of_nonneg (by positivity : 0 ≤ R ^ 2 / L ^ 4)] at hv'
  have hsqrt : Real.sqrt |D.shortArcVariance q d| ≤ k * R / L ^ 2 := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    convert hv' using 1
    field_simp
  change |D.shortArcSum q d| ≤ η * |R ^ 2 / L ^ 3|
  rw [abs_of_nonneg (by positivity : 0 ≤ R ^ 2 / L ^ 3)]
  have hbase' := hbase d hd
  change |D.shortArcBase q d| ≤ (η / 2) * |R^2 / L^3| at hbase'
  rw [abs_of_nonneg (by positivity : 0 ≤ R ^ 2 / L ^ 3)] at hbase'
  calc
    |D.shortArcSum q d| ≤ |D.shortArcBase q d| +
        C * (R / L) * Real.sqrt |D.shortArcVariance q d| := hs d hd
    _ ≤ (η / 2) * (R ^ 2 / L ^ 3) + C * (R / L) * (k * R / L ^ 2) :=
      add_le_add hbase' (mul_le_mul_of_nonneg_left hsqrt (by positivity))
    _ = η * (R ^ 2 / L ^ 3) := by dsimp [k]; field_simp; ring

theorem beyondOneSixth_assembly (D : KernelData) (A : UnconditionalAnalyticSpec D)
    (h : SparseNewEighthSpec D ∨ PrimeShortArcVarianceSpec D) : BeyondOneSixth D := by
  apply A.short_arc_sum_to_beyond_band
  exact h.elim (sparse_to_uniform D A) (variance_to_uniform D A)

private theorem roughTailBound {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∃ Y : ℕ, 4 ≤ Y ∧
      C * (1 + Real.log (Y : ℝ)) * (Y : ℝ) ^ (-1 / 8 : ℝ) ≤ η / 3 := by
  have hsmall : 0 < η / (6 * C) := by positivity
  have hh := ((isLittleO_log_rpow_rpow_atTop (1 : ℝ)
    (show (0 : ℝ) < 1 / 8 by norm_num)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))).bound hsmall
  have hevent : ∀ᶠ Y : ℕ in atTop,
      4 ≤ Y ∧ C * (1 + Real.log (Y : ℝ)) * (Y : ℝ) ^ (-1 / 8 : ℝ) ≤ η / 3 := by
    filter_upwards [hh, eventually_ge_atTop (4 : ℕ),
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
        (eventually_ge_atTop (1 : ℝ))] with Y hY h4 hl
    refine ⟨h4, ?_⟩
    let y : ℝ := Y
    have hy : 0 < y := by positivity
    change 1 ≤ Real.log y at hl
    have hlog : Real.log y ≤ (η / (6 * C)) * y ^ (1 / 8 : ℝ) := by
      change ‖Real.log y ^ (1 : ℝ)‖ ≤ (η / (6 * C)) * ‖y ^ (1 / 8 : ℝ)‖ at hY
      rw [Real.rpow_one, Real.norm_of_nonneg (zero_le_one.trans hl),
        Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)] at hY
      exact hY
    calc
      C * (1 + Real.log y) * y ^ (-1 / 8 : ℝ)
          ≤ (2 * C * Real.log y) * y ^ (-1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ (2 * C * ((η / (6 * C)) * y ^ (1 / 8 : ℝ))) * y ^ (-1 / 8 : ℝ) := by
        gcongr
      _ = η / 3 := by
        have hpow : y ^ (1 / 8 : ℝ) * y ^ (-1 / 8 : ℝ) = 1 := by
          rw [← Real.rpow_add hy]
          norm_num
        rw [show 2 * C * (η / (6 * C) * y ^ (1 / 8 : ℝ)) * y ^ (-1 / 8 : ℝ) =
          (2 * C * (η / (6 * C))) * (y ^ (1 / 8 : ℝ) * y ^ (-1 / 8 : ℝ)) by ring,
          hpow]
        field_simp
        norm_num
  exact hevent.exists

theorem fullMoebius_assembly (D : KernelData) (A : UnconditionalAnalyticSpec D)
    (T : TwistedRoughCancellationSpec D) : FullMoebius D := by
  obtain ⟨C, hC, htail⟩ := A.rough_sector_tail
  intro η hη
  obtain ⟨Y, hY, hsmall⟩ := roughTailBound hC (half_pos hη)
  have htailStrict : C * (1 + Real.log (Y : ℝ)) * (Y : ℝ) ^ (-1 / 8 : ℝ) < η / 3 := by
    linarith
  let S := Finite.smoothSquarefreeDivisors Y
  have hs := htail Y hY
  let tol : ℝ := η / (3 * ((S.card : ℝ) + 1))
  have htol : 0 < tol := by dsimp [tol]; positivity
  have hterms : ∀ᶠ q : ℕ in oddPrimeFilter, ∀ s ∈ S,
      |D.twistedRough s q| ≤ tol * |scaleSemiprime q| := by
    rw [Filter.eventually_all_finset]
    intro s hs
    obtain ⟨hsq, hpos⟩ := Finite.smoothSquarefreeDivisors_valid s Y hs
    exact T s hsq hpos tol htol
  filter_upwards [hs (η / 3) (by positivity), hterms] with q hq ht
  let scale := |scaleSemiprime q|
  have hscale : 0 ≤ scale := abs_nonneg _
  have hsum : |∑ s ∈ S, D.twistedRough s q| ≤ (η / 3) * scale := by
    calc
      |∑ s ∈ S, D.twistedRough s q| ≤ ∑ s ∈ S, |D.twistedRough s q| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ S, tol * scale := sum_le_sum ht
      _ = (S.card : ℝ) * tol * scale := by simp [mul_assoc]
      _ ≤ η / 3 * scale := by
        apply mul_le_mul_of_nonneg_right _ hscale
        dsimp [tol]
        have hc : 0 ≤ (S.card : ℝ) := by positivity
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2
        have hd : (0 : ℝ) < 3 * ((S.card : ℝ) + 1) := by positivity
        rw [mul_right_comm, ← mul_div_assoc]
        apply (div_le_iff₀ hd).2
        nlinarith
  calc
    |D.fullMoebius q| =
        |(D.fullMoebius q - ∑ s ∈ S, D.twistedRough s q) +
          ∑ s ∈ S, D.twistedRough s q| := by congr 1; ring
    _ ≤ |D.fullMoebius q - ∑ s ∈ S, D.twistedRough s q| +
          |∑ s ∈ S, D.twistedRough s q| := abs_add_le ..
    _ ≤ η * |scaleSemiprime q| := by
      have hb := mul_le_mul_of_nonneg_right
        (show C * (1 + Real.log (Y : ℝ)) * (Y : ℝ) ^ (-1 / 8 : ℝ) + η / 3 ≤
          2 * η / 3 by linarith [htailStrict]) hscale
      change _ ≤ η * scale
      change _ ≤ (_ + η / 3) * scale at hq
      have h := add_le_add (hq.trans hb) hsum
      convert h using 1
      ring

end FareyGoldbach.HorocycleSemiprimeSpectrum



namespace FareyGoldbach.HorocycleSemiprimeSpectrum.Exponents

theorem rough_sieve_scaled_truncation (q β : ℝ) (hq : 0 < q) :
    Real.sqrt q * q ^ (1 - β / 8 : ℝ) = q ^ (3 / 2 - β / 8 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq]
  congr 1
  ring

theorem rough_sieve_qM_scale (q : ℝ) (hq : 0 < q) :
    Real.sqrt q * (q / Real.log q) = q ^ (3 / 2 : ℝ) / Real.log q := by
  have hpow : Real.sqrt q * q = q ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc
      q ^ (1 / 2 : ℝ) * q = q ^ (1 / 2 : ℝ) * q ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = q ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hq]; norm_num
  rw [← mul_div_assoc, hpow]

theorem rough_sieve_tail_scaled :
    ∃ C : ℝ, 0 < C ∧ ∀ (q Y : ℝ) (n : ℕ), 1 < q → 1 ≤ Y →
      Real.sqrt q * (q / Real.log q) *
        (∑ j ∈ Finset.range n, Real.log (2 * (Y * (2 : ℝ) ^ j)) *
          (Y * (2 : ℝ) ^ j) ^ (-1 / 8 : ℝ)) ≤
      C * (1 + Real.log Y) * Y ^ (-1 / 8 : ℝ) * (q ^ (3 / 2 : ℝ) / Real.log q) := by
  let a : ℝ := (2 : ℝ) ^ (-1 / 8 : ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have ha' : a < 1 := by
    change (2 : ℝ) ^ (-1 / 8 : ℝ) < 1
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  let c0 := (1 - a)⁻¹
  let c1 := Real.log 2 * (a / (1 - a)^2)
  have hc0 : 0 ≤ c0 := inv_nonneg.mpr (sub_nonneg.mpr ha'.le)
  have hc1 : 0 ≤ c1 := mul_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  let C := (1 + Real.log 2) * c0 + c1 + 1
  have hC : 0 < C := by
    have hl := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    unfold C
    positivity
  refine ⟨C, hC, ?_⟩
  intro q Y n hq hY
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hYpow : 0 ≤ Y ^ (-1 / 8 : ℝ) := Real.rpow_nonneg hY0.le _
  have hlogY := Real.log_nonneg hY
  have hYcoeff : (Real.log 2 + Real.log Y) * c0 + c1 ≤ C * (1 + Real.log Y) := by
    have hh : c0 ≤ C := by
      have hm := mul_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)) hc0
      dsimp only [C]
      nlinarith
    have hmul := mul_nonneg (sub_nonneg.mpr hh) hlogY
    dsimp only [C] at *
    nlinarith
  have hseries :
      (∑ j ∈ Finset.range n, Real.log (2 * (Y * (2 : ℝ) ^ j)) *
          (Y * (2 : ℝ) ^ j) ^ (-1 / 8 : ℝ)) ≤
        C * (1 + Real.log Y) * Y ^ (-1 / 8 : ℝ) := by
    calc
      _ = Y ^ (-1 / 8 : ℝ) *
          ∑ j ∈ Finset.range n, Real.log (2 * (Y * (2 : ℝ) ^ j)) * a ^ j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        change Real.log (2 * (Y * (2 : ℝ) ^ j)) * Real.rpow (Y * (2 : ℝ) ^ j) (-1 / 8 : ℝ) =
          Real.rpow Y (-1 / 8 : ℝ) * (Real.log (2 * (Y * (2 : ℝ) ^ j)) * a ^ j)
        rw [(rough_sieve_tail_budget 0).2.1 Y hY0 j]
        change _ * (_ * a ^ j) = _ * (_ * a ^ j)
        ring
      _ ≤ Y ^ (-1 / 8 : ℝ) * ((Real.log 2 + Real.log Y) * c0 + c1) := by
        apply mul_le_mul_of_nonneg_left _ hYpow
        exact (rough_sieve_tail_budget 0).2.2.2 Y n hY
      _ ≤ _ := by
        rw [mul_comm _ (Y ^ (-1 / 8 : ℝ))]
        exact mul_le_mul_of_nonneg_left hYcoeff hYpow
  rw [rough_sieve_qM_scale q hq0, mul_comm (q ^ (3 / 2 : ℝ) / Real.log q)]
  exact mul_le_mul_of_nonneg_right hseries
    (div_nonneg (Real.rpow_nonneg hq0.le _) (Real.log_pos hq).le)

/-- Convert the lattice-unit dyadic budget into the signed kernel inequality of (6.2). -/
theorem rough_sector_tail_from_dyadic (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (I : Finset ℕ) (q Y P n : ℕ) (K : ℕ → ℝ) (E η : ℝ),
        1 < q → 1 ≤ Y → Y ≤ P →
        |Finite.roughHighSectorSum I Y P K| ≤
          Real.sqrt (q : ℝ) * (C₀ * ((q : ℝ) / Real.log (q : ℝ)) *
            (∑ j ∈ Finset.range n, Real.log (2 * ((Y : ℝ) * (2 : ℝ) ^ j)) *
              ((Y : ℝ) * (2 : ℝ) ^ j) ^ (-1 / 8 : ℝ)) + E) →
        Real.sqrt (q : ℝ) * E ≤ η * scaleSemiprime q →
        |(∑ n ∈ I, (ArithmeticFunction.moebius n : ℝ) * K n) -
          ∑ s ∈ Finite.smoothSquarefreeDivisors Y, Finite.twistedRoughSum I s P K| ≤
          (C * (1 + Real.log (Y : ℝ)) * (Y : ℝ) ^ (-1 / 8 : ℝ) + η) *
            scaleSemiprime q := by
  obtain ⟨C, hC, hscale⟩ := rough_sieve_tail_scaled
  refine ⟨(1 + C₀) * C, mul_pos (by linarith) hC, ?_⟩
  intro I q Y P n K E η hq hY hP htail herr
  rw [Finite.rough_sector_discrepancy_eq_high I Y P hP K]
  have hqR : 1 < (q : ℝ) := by exact_mod_cast hq
  have hYR : 1 ≤ (Y : ℝ) := by exact_mod_cast hY
  have hscale_nonneg : 0 ≤ scaleSemiprime q :=
    div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.log_pos hqR).le
  have hYlog : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hYR
  have hYpow : 0 ≤ (Y : ℝ) ^ (-1 / 8 : ℝ) := Real.rpow_nonneg (by positivity) _
  let S := ∑ j ∈ Finset.range n, Real.log (2 * ((Y : ℝ) * (2 : ℝ) ^ j)) *
    ((Y : ℝ) * (2 : ℝ) ^ j) ^ (-1 / 8 : ℝ)
  calc
    _ ≤ Real.sqrt (q : ℝ) * (C₀ * ((q : ℝ) / Real.log (q : ℝ)) * S + E) := htail
    _ = C₀ * (Real.sqrt (q : ℝ) * ((q : ℝ) / Real.log (q : ℝ)) * S) +
        Real.sqrt (q : ℝ) * E := by ring
    _ ≤ C₀ * (C * (1 + Real.log (Y : ℝ)) * (Y : ℝ) ^ (-1 / 8 : ℝ) * scaleSemiprime q) +
        η * scaleSemiprime q :=
      add_le_add (mul_le_mul_of_nonneg_left (hscale q Y n hqR hYR) hC₀) herr
    _ ≤ _ := by
      have hmain : 0 ≤ C * (1 + Real.log (Y : ℝ)) * (Y : ℝ) ^ (-1 / 8 : ℝ) *
          scaleSemiprime q := by positivity
      linarith [show
        ((1 + C₀) * C * (1 + Real.log (Y : ℝ)) * (Y : ℝ) ^ (-1 / 8 : ℝ) + η) *
            scaleSemiprime q =
          C₀ * (C * (1 + Real.log (Y : ℝ)) * (Y : ℝ) ^ (-1 / 8 : ℝ) * scaleSemiprime q) +
            η * scaleSemiprime q +
            C * (1 + Real.log (Y : ℝ)) * (Y : ℝ) ^ (-1 / 8 : ℝ) * scaleSemiprime q
        by ring]

end FareyGoldbach.HorocycleSemiprimeSpectrum.Exponents

namespace FareyGoldbach.HorocycleSemiprimeSpectrum.Analysis

/-- Inputs for the finite sampling and interval estimates. The supplied integrals are
probability Haar integrals on the quotients indexed by the input tests. -/
structure SamplingData where
  Test : Type
  PairTest : Type
  pairTestOf : ℝ → ℝ → ℕ → ℕ → PairTest
  haar : Test → ℂ
  value : Test → ℕ → ℤ → ℂ
  testNorm : Test → ℕ → ℝ
  F : ℕ → ℤ → ℂ
  K : ℕ → ℝ → ℂ
  majorW₁ : ℝ → ℂ
  majorW₂ : ℝ → ℂ
  height : ℕ → ℤ → ℝ
  cutoff : ℝ → Test
  envelope : ℝ → ℝ → Test
  pairedMean : PairTest → ℕ → ℕ → ℂ
  pairedNorm : PairTest → ℕ → ℝ
  smoothProfile : PairTest → ℝ → ℝ
  boundaryCount : ℕ → ℝ → ℝ → ℕ
  bandCount : ℕ → ℕ
  lowerEndpoint : ℝ
  upperEndpoint : ℝ

def SamplingData.pairedValue (S : SamplingData) (U : ℝ) (q p r : ℕ) (n : ℤ) : ℂ :=
  S.value (S.cutoff U) q ((p : ℤ) * n) * star (S.value (S.cutoff U) q ((r : ℤ) * n))

/-- A fixed upper endpoint containing the smooth sampling windows at scale `q/R`. -/
noncomputable def SamplingData.shortArcUpper (S : SamplingData) : ℝ :=
  1 + 2 * |S.upperEndpoint|

noncomputable def SamplingData.shortArcSupport (S : SamplingData) (q : ℕ) (R : ℝ) : Finset ℤ :=
  Finset.Icc 1 ⌊S.shortArcUpper * ((q : ℝ) / R)⌋

/-- The smooth, normalized finite correlation in (3.2). -/
noncomputable def SamplingData.shortPair (S : SamplingData) (U η : ℝ) (q p r : ℕ) (R : ℝ) : ℂ :=
  (((R / (q : ℝ)) : ℝ) : ℂ) * ∑ n ∈ S.shortArcSupport q R,
    (S.smoothProfile (S.pairTestOf U η p r) (R * (n : ℝ) / q) : ℂ) * S.pairedValue U q p r n

theorem short_arc_support_complete (S : SamplingData) {q : ℕ} {R : ℝ} {n : ℤ}
    (hq : 0 < q) (hR : 0 < R) (hn : 0 < R * (n : ℝ) / q)
    (hupper : R * (n : ℝ) / q ≤ S.shortArcUpper) :
    n ∈ S.shortArcSupport q R := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hn' : 0 < (n : ℝ) := by
    by_contra! hnonpos
    exact (not_lt_of_ge
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hR.le hnonpos) hq'.le)) hn
  have hupper' : (n : ℝ) ≤ S.shortArcUpper * ((q : ℝ) / R) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hR).2 (by
      rw [mul_comm (n : ℝ) R]
      exact (div_le_iff₀ hq').1 hupper)
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast Int.add_one_le_of_lt (Int.cast_pos.mp hn'),
    Int.le_floor.mpr hupper'⟩

theorem pair_test_nonempty (S : SamplingData) : Nonempty S.PairTest :=
  ⟨S.pairTestOf 1 1 3 5⟩

/-- The actual pair profiles have a common compact interval of support and
derivative bounds uniform in the primes at each fixed truncation and window width. -/
def pair_test_profile (S : SamplingData) (U η : ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ L ≤ S.shortArcUpper ∧
    (∀ (p r : ℕ) (R : ℝ), p.Prime → r.Prime → p ≠ r →
      R ≤ p → (p : ℝ) ≤ 2 * R → R ≤ r → (r : ℝ) ≤ 2 * R →
      let W := S.smoothProfile (S.pairTestOf U η p r)
      (Function.support W).Nonempty ∧ HasCompactSupport W ∧
        Function.support W ⊆ Set.Icc L S.shortArcUpper ∧ ContDiff ℝ ∞ W) ∧
    ∀ s : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (p r : ℕ) (R : ℝ), p.Prime → r.Prime → p ≠ r →
      R ≤ p → (p : ℝ) ≤ 2 * R → R ≤ r → (r : ℝ) ≤ 2 * R →
      ∀ x : ℝ, ‖iteratedDeriv s (S.smoothProfile (S.pairTestOf U η p r)) x‖ ≤ C

theorem constructed_pair_profile_nonempty (S : SamplingData) {U η : ℝ}
    (h : pair_test_profile S U η) : ∃ x : ℝ, S.smoothProfile (S.pairTestOf U η 3 5) x ≠ 0 := by
  obtain ⟨_, _, _, hpair, _⟩ := h
  exact (hpair 3 5 3 (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

theorem constructed_pair_profile_zero_outside_support (S : SamplingData) {U η : ℝ}
    (h : pair_test_profile S U η) {q p r : ℕ} {R : ℝ} {n : ℤ}
    (hq : 0 < q) (hR : 0 < R) (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hp₁ : R ≤ p) (hp₂ : (p : ℝ) ≤ 2 * R) (hr₁ : R ≤ r) (hr₂ : (r : ℝ) ≤ 2 * R)
    (hn : n ∉ S.shortArcSupport q R) :
    S.smoothProfile (S.pairTestOf U η p r) (R * (n : ℝ) / q) = 0 := by
  obtain ⟨L, hL, _, hpair, _⟩ := h
  by_contra hnonzero
  have hwindow : R * (n : ℝ) / q ∈ Set.Icc L S.shortArcUpper :=
    (hpair p r R hp hr hpr hp₁ hp₂ hr₁ hr₂).2.2.1 hnonzero
  exact hn (short_arc_support_complete S hq hR (hL.trans_le hwindow.1) hwindow.2)

/-- The prime harmonic measure on a fixed exponent interval. -/
noncomputable def primeHarmonic (q : ℕ) (a b : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 q).filter (fun p : ℕ =>
    p.Prime ∧ (q : ℝ) ^ a ≤ (p : ℝ) ∧ (p : ℝ) ≤ (q : ℝ) ^ b), (p : ℝ)⁻¹

/-- Signed integers on the lattice sampling interval in a specified residue class. -/
def progression (a b z : ℤ) (m : ℕ) : Finset ℤ :=
  (Finset.Icc a b).filter (fun n => (m : ℤ) ∣ n - z)

def siegel_sampling (S : SamplingData) : Prop :=
  (∀ᶠ q : ℕ in oddPrimeFilter, ∀ t : ℤ, S.K q t = Real.sqrt (q : ℝ) * S.F q t) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter, ∀ U : ℝ, 1 ≤ U →
    ((Finset.range q).filter (fun t : ℕ => U < S.height q (t : ℤ))).card ≤
      C * (q : ℝ) / U ^ 2 ∧
    ∑ t ∈ Finset.range q, ‖S.F q (t : ℤ) - S.value (S.cutoff U) q (t : ℤ)‖ ≤ C * q / U)

def sharp_progression (S : SamplingData) : Prop :=
  ∃ κ A C : ℝ, 0 < κ ∧ 0 < C ∧ ∃ order : ℕ,
    ∀ c : ℝ, 0 < c → ∃ Cc : ℝ, 0 < Cc ∧
      ∀ᶠ q : ℕ in oddPrimeFilter, ∀ (test : S.Test) (a b z : ℤ) (m : ℕ),
        0 < m → a ≤ b → ((b - a : ℤ) : ℝ) ≤ c * (q : ℝ) →
        ‖(∑ n ∈ progression a b z m, S.value test q n) -
          ((((b - a : ℤ) : ℝ) / m : ℝ) : ℂ) * S.haar test‖ ≤
          C * Cc * (q : ℝ) ^ (1 - κ) * (m : ℝ) ^ A * S.testNorm test order

def cusp_envelope (S : SamplingData) : Prop :=
  ∃ C A : ℝ, 0 < C ∧ ∃ order : ℕ,
    ∀ U T : ℝ, 1 ≤ U → U ≤ T →
      (S.haar (S.envelope U T)).im = 0 ∧
      0 ≤ (S.haar (S.envelope U T)).re ∧ (S.haar (S.envelope U T)).re ≤ C / U ∧
      S.testNorm (S.envelope U T) order ≤ C * T ^ A ∧
      ∀ q : ℕ, ∀ n : ℤ,
        (S.value (S.envelope U T) q n).im = 0 ∧
        ‖S.value (S.cutoff T) q n - S.value (S.cutoff U) q n‖ ≤
          (S.value (S.envelope U T) q n).re

/-- Ordinary additive frequencies before reducing any index modulo the prime. -/
noncomputable def additiveSeries (q : ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc q (4 * q),
    c n * Complex.exp (2 * Real.pi * ((n : ℝ) * t / q) * Complex.I)

/-- A fixed smooth cutoff with the plateau and support endpoint of (1.2). -/
def majorArcCutoff (x : ℝ) : ℝ := 1 - Real.smoothTransition (4 * (x - 1))

theorem major_arc_cutoff_range (x : ℝ) :
    (0 ≤ majorArcCutoff x ∧ majorArcCutoff x ≤ 1) ∧
      (x ≤ 1 → majorArcCutoff x = 1) ∧ (5 / 4 ≤ x → majorArcCutoff x = 0) := by
  unfold majorArcCutoff
  refine ⟨⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩, ?_, ?_⟩
  · intro hx
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · intro hx
    rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- The multiplicative density of the two weights used in (4.13). -/
def SamplingData.majorDensity (S : SamplingData) (v : ℝ) : ℂ :=
  ∫ u : ℝ, S.majorW₁ u * S.majorW₂ (v / u) / (u : ℂ)

/-- The Ramanujan sum in the finite divisor formula. -/
def majorRamanujan (d n : ℕ) : ℂ :=
  ∑ a ∈ (d.gcd n).divisors, (a : ℂ) * (ArithmeticFunction.moebius (d / a) : ℂ)

/-- Unreduced coefficient of the correction, including the fixed cutoff in its modulus sum. -/
def SamplingData.fMaj (S : SamplingData) (q : ℕ) (U : ℝ) (n : ℕ) : ℂ :=
  S.majorDensity ((n : ℝ) / q) *
    ∑ d ∈ Finset.Icc 1 ⌊5 * U / 4⌋₊, ((majorArcCutoff ((d : ℝ) / U) / d : ℝ) : ℂ) *
      majorRamanujan d n

def SamplingData.Kmaj (S : SamplingData) (q : ℕ) (U t : ℝ) : ℂ :=
  additiveSeries q (S.fMaj q U) t

def SamplingData.JD (S : SamplingData) (q : ℕ) (U t : ℝ) : ℂ :=
  S.K q t - S.Kmaj q U t

def SamplingData.fJD (S : SamplingData) (fK : ℕ → ℕ → ℂ) (q : ℕ) (U : ℝ) (n : ℕ) : ℂ :=
  fK q n - S.fMaj q U n

theorem kernel_sub_jd_eq_kmaj (S : SamplingData) (q : ℕ) (U t : ℝ) :
    S.K q t - S.JD q U t = S.Kmaj q U t := by
  simp [SamplingData.JD]

theorem major_arc_fourier_identity (S : SamplingData) (fK : ℕ → ℕ → ℂ) (q : ℕ) (U t : ℝ)
    (hK : S.K q t = additiveSeries q (fK q) t) :
    S.JD q U t = additiveSeries q (S.fJD fK q U) t := by
  rw [SamplingData.JD, hK, SamplingData.Kmaj]
  simp only [additiveSeries, SamplingData.fJD, sub_mul, Finset.sum_sub_distrib]

def major_arc_transfer (D : KernelData) (S : SamplingData) (fK : ℕ → ℕ → ℂ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    ∀ U : ℝ, 1 ≤ U → U < 4 * (q : ℝ) / 5 →
      (∀ n ∈ Finset.Icc q (4 * q), ‖fK q n‖ + ‖S.fJD fK q U n‖ ≤ C * (q : ℝ) ^ ε) ∧
      (∀ t : ℝ, S.K q t = additiveSeries q (fK q) t) ∧
      (∑ t ∈ Finset.range q, ‖S.Kmaj q U t‖) ≤ C * q * U) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    (∑ a ∈ D.band q, ‖S.Kmaj q (D.bandStripCutoff q) (a.1 * a.2 : ℕ)‖) ≤
      C * (q : ℝ) * D.bandStripCutoff q) ∧
  S.majorW₁ = D.W₁ ∧ S.majorW₂ = D.W₂

theorem stripped_fourier_on_range (D : KernelData) (S : SamplingData) (fK : ℕ → ℕ → ℂ)
    (h : major_arc_transfer D S fK) :
    ∀ᶠ q : ℕ in oddPrimeFilter, ∀ U t : ℝ, 1 ≤ U → U < 4 * (q : ℝ) / 5 →
      S.JD q U t = additiveSeries q (S.fJD fK q U) t := by
  obtain ⟨_, _, hq⟩ := h.1 1 zero_lt_one
  exact hq.mono fun q hh U t hU hu => major_arc_fourier_identity S fK q U t ((hh U hU hu).2.1 t)

/-- Transfer the band estimate at the fixed-power cutoff to the actual stripped sum. -/
theorem band_stripping_at_fixed_cutoff (D : KernelData) (S : SamplingData)
    (fK : ℕ → ℕ → ℂ) (h : major_arc_transfer D S fK)
    (hK : S.K = D.kernel) (hJD : S.JD = D.stripped) :
    littleOOnOddPrimes (fun q => D.bandSumJD q - D.bandSumK q) scaleSemiprime := by
  obtain ⟨C, hC, hband⟩ := h.2.1
  intro tol htol
  filter_upwards [hband, eventually_base_one, eventually_log_one,
    logPowerBound 1 D.stripTheta_pos (div_pos htol hC)] with q hb hq hl hlog
  let x : ℝ := q
  have hx : 0 < x := zero_lt_one.trans_le hq
  have hL : 0 < Real.log x := zero_lt_one.trans_le hl
  have hscale : 0 ≤ scaleSemiprime q := by
    unfold scaleSemiprime
    exact div_nonneg (Real.rpow_nonneg hx.le _) hL.le
  have hdiff : |D.bandSumJD q - D.bandSumK q| ≤ C * x * D.bandStripCutoff q := by
    let g := fun a : ℕ × ℕ => S.JD q (D.bandStripCutoff q) (a.1 * a.2 : ℕ) -
      S.K q (a.1 * a.2 : ℕ)
    have hcomponent (z : ℂ) : |D.component z| ≤ ‖z‖ := by
      unfold KernelData.component
      cases D.imaginary
      · exact Complex.abs_re_le_norm z
      · exact Complex.abs_im_le_norm z
    calc
      _ = |D.component (∑ a ∈ D.band q, g a)| := by
        dsimp [g, KernelData.bandSumJD, KernelData.bandSumK]
        rw [hK, hJD, Finset.sum_sub_distrib]
        cases hi : D.imaginary <;> simp [KernelData.component, hi]
      _ ≤ ‖∑ a ∈ D.band q, g a‖ := hcomponent _
      _ ≤ ∑ a ∈ D.band q, ‖g a‖ := norm_sum_le _ _
      _ = ∑ a ∈ D.band q, ‖S.Kmaj q (D.bandStripCutoff q) (a.1 * a.2 : ℕ)‖ := by
        apply Finset.sum_congr rfl
        intro a _
        dsimp [g]
        rw [← neg_sub, kernel_sub_jd_eq_kmaj, norm_neg]
      _ ≤ _ := hb
  refine hdiff.trans ?_
  rw [abs_of_nonneg hscale]
  change C * x * x ^ (1 / 2 - D.stripTheta) ≤ tol * (x ^ (3 / 2 : ℝ) / Real.log x)
  change Real.log x ^ (1 : ℝ) ≤ (tol / C) * x ^ D.stripTheta at hlog
  rw [Real.rpow_one] at hlog
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hL).2
  have hprod : x * x ^ (1 / 2 - D.stripTheta) * x ^ D.stripTheta =
      x ^ (3 / 2 : ℝ) := by
    calc
      _ = x ^ (1 : ℝ) * (x ^ (1 / 2 - D.stripTheta) * x ^ D.stripTheta) := by
        rw [Real.rpow_one]
        ring
      _ = _ := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx]
        congr 1
        ring
  calc
    _ ≤ C * x * x ^ (1 / 2 - D.stripTheta) * ((tol / C) * x ^ D.stripTheta) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by
      rw [show C * x * x ^ (1 / 2 - D.stripTheta) * (tol / C * x ^ D.stripTheta) =
        (C * (tol / C)) * (x * x ^ (1 / 2 - D.stripTheta) * x ^ D.stripTheta) by ring]
      rw [hprod, show C * (tol / C) = tol by field_simp]

def paired_progression (S : SamplingData) : Prop :=
  ∃ κ A C : ℝ, 0 < κ ∧ 0 < C ∧ ∃ order : ℕ,
    ∀ᶠ q : ℕ in oddPrimeFilter,
      ∀ (p r m : ℕ) (a b z : ℤ) (R U η : ℝ),
        p.Prime → r.Prime → Odd p → Odd r → p ≠ r → 0 < m →
        1 ≤ R → 1 ≤ U → 0 < η → R ≤ p → (p : ℝ) ≤ 2 * R →
        R ≤ r → (r : ℝ) ≤ 2 * R → a ≤ b → ((b - a : ℤ) : ℝ) ≤ q →
          let test := S.pairTestOf U η p r
          ‖S.pairedMean test p r‖ ≤ C * U ^ 2 / Real.sqrt R ∧
          ‖(∑ n ∈ progression a b z m, S.pairedValue U q p r n) -
            ((((b - a : ℤ) : ℝ) / m : ℝ) : ℂ) * S.pairedMean test p r‖ ≤
            C * ((q : ℝ) ^ (1 - κ) * (m : ℝ) ^ A * (R * U) ^ A *
              S.pairedNorm test order + U ^ 2)

def su_smooth_pairing_at (S : SamplingData) (U η : ℝ) : Prop :=
  ∀ l u : ℝ, 1 / 8 < l → l ≤ u → u < 3 / 19 →
    ∀ ε : ℝ, 0 < ε → ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      ∀ (p r : ℕ) (R : ℝ), p.Prime → r.Prime → p ≠ r →
        (q : ℝ) ^ l ≤ R → R ≤ (q : ℝ) ^ u →
        R ≤ p → (p : ℝ) ≤ 2 * R → R ≤ r → (r : ℝ) ≤ 2 * R →
        ‖S.shortPair U η q p r R‖ ≤
          C * (R ^ (-a) + (q : ℝ) ^ (-3 / 8 + ε) * R ^ (19 / 8 : ℝ))

def su_smooth_pairing (S : SamplingData) : Prop :=
  ∀ U : ℝ, 1 ≤ U → ∀ η : ℝ, 0 < η →
    pair_test_profile S U η → su_smooth_pairing_at S U η

def prime_counts_and_boundaries (S : SamplingData) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ η δ : ℝ, 0 < η → 0 < δ →
    ∀ᶠ q : ℕ in oddPrimeFilter, (S.boundaryCount q η δ : ℝ) ≤
      C * (η + δ) * q / Real.log q) ∧
  littleOOnOddPrimes (fun q => (S.bandCount q : ℝ) -
    (S.upperEndpoint - S.lowerEndpoint) * (q : ℝ) / Real.log q *
      Real.log (213 / 200 : ℝ)) (fun q => q / Real.log q) ∧
  (∀ a b : ℝ, 0 < a → a < b → b < 1 →
    littleOOnOddPrimes (fun q => primeHarmonic q a b - Real.log (b / a)) (fun _ => 1))

/-- One line in the finite square expansion. The mode distinguishes `ν = 0`
from the sum of the nonzero line frequencies. -/
structure PoissonPair where
  firstProduct : ℕ
  secondProduct : ℕ
  j : ℤ
  zeroMode : Bool
  deriving DecidableEq

def PoissonPair.g (x : PoissonPair) : ℕ := x.firstProduct.gcd x.secondProduct

def PoissonPair.u (x : PoissonPair) : ℕ := x.firstProduct / x.g

def PoissonPair.v (x : PoissonPair) : ℕ := x.secondProduct / x.g

def PoissonPair.s (x : PoissonPair) : ℤ := (x.g : ℤ) * x.j

def PoissonPair.residue (x : PoissonPair) : ℤ := x.j * Nat.gcdA x.u x.v

/-- The actual signed frequencies of a retained completed block. -/
structure PoissonFrequency where
  pair : PoissonPair
  k : ℤ
  ν : ℤ

def PoissonFrequency.s (w : PoissonFrequency) : ℤ := w.pair.s

def PoissonFrequency.g (w : PoissonFrequency) : ℕ := w.pair.g

/-- The signed data held fixed during completion and the level/dyadic decomposition.
The two positive products are summed inside a fixed `(g,j,k,ν)` contribution. -/
structure PoissonSignedIndex where
  g : ℕ
  j : ℤ
  k : ℤ
  ν : ℤ
  deriving DecidableEq

def PoissonSignedIndex.s (w : PoissonSignedIndex) : ℤ := (w.g : ℤ) * w.j

def PoissonSignedIndex.reflect (w : PoissonSignedIndex) : PoissonSignedIndex :=
  {w with ν := -w.ν}

def PoissonFrequency.signedIndex (w : PoissonFrequency) : PoissonSignedIndex :=
  ⟨w.g, w.pair.j, w.k, w.ν⟩

structure PoissonData (D : KernelData) where
  aInput : ℕ → Finset ℤ
  bInput : ℕ → Finset ℕ
  aCoeff : ℕ → ℤ → ℂ
  bCoeff : ℕ → ℕ → ℂ
  aSupport : ℕ → Finset ℤ
  aScale : ℕ → ℝ
  rowCutoff : ℝ → ℂ
  residueSupport : ℕ → Finset ℤ
  retained : (q : ℕ) → ℝ → Finset (D.Block q)
  frequency : (q : ℕ) → D.Block q → PoissonFrequency
  separated : (q : ℕ) → D.Block q → ℝ
  completed : (q : ℕ) → D.Block q → ℝ
  outside : (q : ℕ) → D.Block q → ℝ
  transform : (q : ℕ) → D.Block q → ℝ → ℝ
  besselScale : (q : ℕ) → D.Block q → ℝ
  leadingAM : (q : ℕ) → D.Block q → ℝ
  levelR : (q : ℕ) → D.Block q → ℕ
  levelV : (q : ℕ) → D.Block q → ℕ
  dyadicD : (q : ℕ) → D.Block q → ℕ
  dyadicN : (q : ℕ) → D.Block q → ℕ
  Cmod : (q : ℕ) → D.Block q → ℝ
  exceptionalTransform : (q : ℕ) → D.Block q → ℝ → ℝ

def PoissonData.shiftJ {D : KernelData} (P : PoissonData D) (q : ℕ) (b : D.Block q) : ℤ :=
  (P.frequency q b).pair.j

/-- The inner sum in (4.1), with the same sampled kernel as the other interfaces. -/
noncomputable def PoissonData.typeIIRow {D : KernelData} (P : PoissonData D)
    (S : SamplingData) (q : ℕ) (a : ℤ) : ℂ :=
  ∑ b ∈ P.bInput q, P.bCoeff q b * S.K q ((a : ℝ) * b)

noncomputable def PoissonData.sumII {D : KernelData} (P : PoissonData D)
    (S : SamplingData) (q : ℕ) : ℂ :=
  ∑ a ∈ P.aInput q, P.aCoeff q a * P.typeIIRow S q a

noncomputable def PoissonData.rowSquare {D : KernelData} (P : PoissonData D)
    (S : SamplingData) (q : ℕ) : ℝ :=
  ∑ a ∈ P.aSupport q, (P.rowCutoff ((a : ℝ) / P.aScale q)).re * ‖P.typeIIRow S q a‖ ^ 2

noncomputable def PoissonData.truncated {D : KernelData} (P : PoissonData D)
    (q : ℕ) (ζ : ℝ) : ℝ :=
  ∑ b ∈ P.retained q ζ, P.completed q b

/-- A normalized coefficient family on positive intervals, with the same row majorant as
the first Poisson summation. -/
def bilinear_coefficient_input (D : KernelData) (P : PoissonData D) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    (P.aInput q).Nonempty ∧ (P.bInput q).Nonempty ∧ (P.aInput q) ⊆ P.aSupport q ∧
    ((P.aInput q).card : ℝ) ≤ C * (q : ℝ) ^ (1 - D.γ) ∧
    (∀ a ∈ P.aSupport q, 0 ≤ (P.rowCutoff ((a : ℝ) / P.aScale q)).re) ∧
    (∀ a ∈ P.aInput q, 0 < a ∧ P.aScale q / C ≤ (a : ℝ) ∧ (a : ℝ) ≤ C * P.aScale q ∧
      P.aCoeff q a ≠ 0 ∧ ‖P.aCoeff q a‖ ≤ 1 ∧
      1 ≤ (P.rowCutoff ((a : ℝ) / P.aScale q)).re) ∧
    (∀ b ∈ P.bInput q, 0 < b ∧ (q : ℝ) ^ D.γ / C ≤ (b : ℝ) ∧
      (b : ℝ) ≤ C * (q : ℝ) ^ D.γ ∧ P.bCoeff q b ≠ 0 ∧ ‖P.bCoeff q b‖ ≤ 1)

theorem bilinear_sumII_sq_le (D : KernelData) (S : SamplingData) (P : PoissonData D)
    (h : bilinear_coefficient_input D P) :
    bigOOnOddPrimes (fun q => ‖P.sumII S q‖ ^ 2)
      (fun q => (q : ℝ) ^ (1 - D.γ) * P.rowSquare S q) := by
  obtain ⟨C, hC, hinput⟩ := h
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC, ?_⟩
  filter_upwards [hinput] with q hq
  obtain ⟨_, _, hsub, hcard, hcut, ha, _⟩ := hq
  let R := P.typeIIRow S q
  let χ := fun a : ℤ => (P.rowCutoff ((a : ℝ) / P.aScale q)).re
  have hsum : ‖P.sumII S q‖ ≤ ∑ a ∈ P.aInput q, ‖R a‖ := by
    calc
      _ ≤ ∑ a ∈ P.aInput q, ‖P.aCoeff q a * R a‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun a ha' => by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (ha a ha').2.2.2.2.1 (norm_nonneg _)).trans_eq
          (one_mul _)
  have hcs : (∑ a ∈ P.aInput q, ‖R a‖) ^ 2 ≤
      ((P.aInput q).card : ℝ) * ∑ a ∈ P.aInput q, ‖R a‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (P.aInput q) (fun _ => (1 : ℝ))
      (fun a => ‖R a‖)
  have hrow : ∑ a ∈ P.aInput q, ‖R a‖ ^ 2 ≤ P.rowSquare S q := by
    calc
      _ ≤ ∑ a ∈ P.aInput q, χ a * ‖R a‖ ^ 2 := Finset.sum_le_sum fun a ha' =>
        (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (ha a ha').2.2.2.2.2 (sq_nonneg _))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha' _ =>
        mul_nonneg (hcut a ha') (sq_nonneg _)
  have hsq : 0 ≤ P.rowSquare S q :=
    Finset.sum_nonneg fun a ha' => mul_nonneg (hcut a ha') (sq_nonneg _)
  rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (mul_nonneg (by positivity) hsq)]
  calc
    _ ≤ (∑ a ∈ P.aInput q, ‖R a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum 2
    _ ≤ _ := hcs
    _ ≤ (C * (q : ℝ) ^ (1 - D.γ)) * P.rowSquare S q :=
      mul_le_mul hcard hrow (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := mul_assoc _ _ _

theorem poisson_square_pos_of_nonzero_row (D : KernelData) (S : SamplingData)
    (P : PoissonData D) (h : bilinear_coefficient_input D P) :
    ∀ᶠ q : ℕ in oddPrimeFilter, ∀ a ∈ P.aInput q, P.typeIIRow S q a ≠ 0 → 0 < P.rowSquare S q := by
  obtain ⟨_, _, hinput⟩ := h
  filter_upwards [hinput] with q hq a ha hn
  obtain ⟨_, _, hsub, _, hcut, hcoeff, _⟩ := hq
  unfold PoissonData.rowSquare
  refine (mul_pos (lt_of_lt_of_le zero_lt_one (hcoeff a ha).2.2.2.2.2)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))).trans_le ?_
  exact Finset.single_le_sum
    (fun z hz => mul_nonneg (hcut z hz) (sq_nonneg ‖P.typeIIRow S q z‖)) (hsub ha)

def scalarPowerBound (f : ℕ → ℝ) (e : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → bigOOnOddPrimes f (fun q => (q : ℝ) ^ (e + ε))

/-- The additive phase in the Poisson normalization of §4.1. -/
noncomputable def additivePhase (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * x * Complex.I)

noncomputable def fourierWeight (W : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, W x * additivePhase (-ξ * x)

noncomputable def lineWeight (D : KernelData) (q u v : ℕ) (j : ℤ) (x : ℝ) : ℂ :=
  D.W₂ x * star (D.W₂ (((u : ℝ) / v) * x - (j : ℝ) / (v * Real.sqrt q)))

/-- A line Fourier coefficient in (4.2), including its residue phase. -/
noncomputable def poissonLineCoefficient (D : KernelData) (q u v : ℕ) (j z ν : ℤ) : ℂ :=
  ((Real.sqrt (q : ℝ) / v : ℝ) : ℂ) *
    additivePhase ((ν : ℝ) * (z : ℝ) / v) *
    fourierWeight (lineWeight D q u v j) ((ν : ℝ) * Real.sqrt q / v)

theorem poisson_line_coefficient_zero (D : KernelData) (q u v : ℕ) (j z : ℤ) :
    poissonLineCoefficient D q u v j z 0 =
      ((Real.sqrt (q : ℝ) / v : ℝ) : ℂ) * fourierWeight (lineWeight D q u v j) 0 := by
  simp [poissonLineCoefficient, additivePhase]

/-- The positive products of the two finite summation variables in the square. -/
noncomputable def PoissonData.productSupport {D : KernelData} (P : PoissonData D)
    (q : ℕ) : Finset ℕ :=
  (((P.bInput q) ×ˢ Finset.Icc 1 ⌈2 * Real.sqrt (q : ℝ)⌉₊).image
    (fun bm => bm.1 * bm.2)).filter (fun n => 0 < n)

noncomputable def PoissonData.productCoeff {D : KernelData} (P : PoissonData D)
    (q n : ℕ) : ℂ :=
  ∑ bm ∈ ((P.bInput q) ×ˢ Finset.Icc 1 ⌈2 * Real.sqrt (q : ℝ)⌉₊).filter
      (fun bm => bm.1 * bm.2 = n),
    P.bCoeff q bm.1 * D.W₁ ((bm.2 : ℝ) / Real.sqrt q)

/-- Both the product indices and the line shifts have finite physical support.
The two modes partition the line Poisson sum independently of the shift. -/
noncomputable def PoissonData.pairIndex {D : KernelData} (P : PoissonData D)
    (q : ℕ) : Finset PoissonPair :=
  let ns := P.productSupport q
  let J : ℤ := ((P.bInput q).sup id * ⌈2 * Real.sqrt (q : ℝ)⌉₊ ^ 2 : ℕ)
  (((ns ×ˢ ns) ×ˢ Finset.Icc (-J) J) ×ˢ (Finset.univ : Finset Bool)).image
    (fun x => ⟨x.1.1.1, x.1.1.2, x.1.2, x.2⟩)

theorem poisson_pair_v_pos (D : KernelData) (P : PoissonData D) (q : ℕ)
    (x : PoissonPair) (hx : x ∈ P.pairIndex q) : 0 < x.v := by
  unfold PoissonData.pairIndex at hx
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
  have hmem := (Finset.mem_product.mp (Finset.mem_product.mp
    (Finset.mem_product.mp hx').1).1).2
  have hpos := (Finset.mem_filter.mp hmem).2
  exact Nat.div_pos (Nat.le_of_dvd hpos (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_right _ hpos)

noncomputable def poissonPairLine (D : KernelData) (q : ℕ) (x : PoissonPair) : ℂ :=
  let f := poissonLineCoefficient D q x.u x.v x.j x.residue
  if x.zeroMode then f 0 else ∑' ν : {ν : ℤ // ν ≠ 0}, f ν

noncomputable def PoissonData.pairRow {D : KernelData} (P : PoissonData D)
    (q : ℕ) (a : ℤ) (x : PoissonPair) : ℂ :=
  P.productCoeff q x.firstProduct * star (P.productCoeff q x.secondProduct) *
    additivePhase ((a : ℝ) * (x.s : ℝ) / q) * poissonPairLine D q x

noncomputable def PoissonData.pairWeight {D : KernelData} (P : PoissonData D)
    (q : ℕ) (x : PoissonPair) : ℝ :=
  ∑ a ∈ P.aSupport q, (P.rowCutoff ((a : ℝ) / P.aScale q)).re * (P.pairRow q a x).re

noncomputable def PoissonData.square {D : KernelData} (P : PoissonData D) (q : ℕ) : ℝ :=
  ∑ x ∈ P.pairIndex q, P.pairWeight q x

noncomputable def PoissonData.equalityTerm {D : KernelData} (P : PoissonData D) (q : ℕ) : ℝ :=
  ∑ x ∈ (P.pairIndex q).filter (fun x => x.s = 0), P.pairWeight q x

noncomputable def PoissonData.zeroTerm {D : KernelData} (P : PoissonData D) (q : ℕ) : ℝ :=
  ∑ x ∈ (P.pairIndex q).filter (fun x => x.zeroMode), P.pairWeight q x

noncomputable def PoissonData.intersectTerm {D : KernelData} (P : PoissonData D) (q : ℕ) : ℝ :=
  ∑ x ∈ (P.pairIndex q).filter (fun x => x.s = 0 ∧ x.zeroMode), P.pairWeight q x

noncomputable def PoissonData.nonzeroTerm {D : KernelData} (P : PoissonData D) (q : ℕ) : ℝ :=
  ∑ x ∈ (P.pairIndex q).filter (fun x => x.s ≠ 0 ∧ ¬ x.zeroMode), P.pairWeight q x

noncomputable def PoissonData.zeroInner {D : KernelData} (P : PoissonData D)
    (q : ℕ) (a : ℤ) (g : ℕ) : ℝ :=
  ∑ x ∈ (P.pairIndex q).filter (fun x => x.g = g ∧ x.zeroMode), (P.pairRow q a x).re

/-- The decaying alias factor in (4.4), with the B/g scale kept explicit. -/
noncomputable def poissonZeroAlias (D : KernelData) (n q : ℕ) (a : ℤ) (g : ℕ) (k : ℤ) : ℝ :=
  (1 + ((q : ℝ) ^ D.γ / g) * |((a * (g : ℤ) - k * (q : ℤ) : ℤ) : ℝ)|) ^
    (-((n : ℝ) + 2))

/-- Each pair of positive products contributes its coefficient only once to the
zero-mode envelope. The representative with j = 0 indexes that pair. -/
noncomputable def PoissonData.zeroEnvelope {D : KernelData} (P : PoissonData D)
    (n q : ℕ) (a : ℤ) (g : ℕ) : ℝ :=
  (q : ℝ) *
    (∑ x ∈ (P.pairIndex q).filter (fun x => x.g = g ∧ x.zeroMode ∧ x.j = 0),
      ‖P.productCoeff q x.firstProduct‖ * ‖P.productCoeff q x.secondProduct‖) *
    ∑' k : ℤ, poissonZeroAlias D n q a g k

theorem poisson_inclusion_exclusion (D : KernelData) (P : PoissonData D) (q : ℕ) :
    P.square q = P.equalityTerm q + P.zeroTerm q - P.intersectTerm q + P.nonzeroTerm q := by
  classical
  unfold PoissonData.square PoissonData.equalityTerm PoissonData.zeroTerm
    PoissonData.intersectTerm PoissonData.nonzeroTerm
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hs : x.s = 0 <;> by_cases hz : x.zeroMode <;> simp [hs, hz]

def poisson_square_expansion (D : KernelData) (S : SamplingData) (P : PoissonData D) : Prop :=
  ∀ᶠ q : ℕ in oddPrimeFilter, P.rowSquare S q = P.square q

def signedIntegerWindow (H : ℝ) : Finset ℤ :=
  Finset.Icc (-⌊H⌋) ⌊H⌋

/-- The signed enlargement of (4.3), indexed by the actual product pairs.
The window includes its zero-weight boundary and does not depend on the amplitude. -/
noncomputable def PoissonData.signedCutoff {D : KernelData} (P : PoissonData D)
    (q : ℕ) (ζ C : ℝ) : Finset PoissonSignedIndex :=
  let pairs := (P.pairIndex q).filter fun x => ¬ x.zeroMode ∧ 0 < x.g ∧ x.s ≠ 0
  let K := C * (q : ℝ) ^ D.γ
  let N := C * (q : ℝ) ^ (D.γ + ζ)
  let candidates := ((pairs ×ˢ signedIntegerWindow K) ×ˢ signedIntegerWindow N).image
    (fun t => (⟨t.1.1.g, t.1.1.j, t.1.2, t.2⟩ : PoissonSignedIndex))
  candidates.filter fun w => ((w.s - w.k * (q : ℤ)).natAbs : ℝ) ≤ N ∧
    w.ν ≠ 0 ∧ (w.ν.natAbs : ℝ) ≤ N / w.g

theorem poisson_signed_cutoff_reflect {D : KernelData} (P : PoissonData D)
    {q : ℕ} {ζ C : ℝ} {w : PoissonSignedIndex} (hw : w ∈ P.signedCutoff q ζ C) :
    w.reflect ∈ P.signedCutoff q ζ C := by
  unfold PoissonData.signedCutoff at hw ⊢
  dsimp at hw ⊢
  obtain ⟨hindex, halias, hν, hbound⟩ := Finset.mem_filter.mp hw
  obtain ⟨⟨⟨x, k⟩, ν⟩, hmem, rfl⟩ := Finset.mem_image.mp hindex
  obtain ⟨hxk, hνmem⟩ := Finset.mem_product.mp hmem
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hνmem
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨((x, k), -ν), Finset.mem_product.mpr ⟨hxk, Finset.mem_Icc.mpr ?_⟩, rfl⟩, ?_⟩
  · exact ⟨neg_le_neg hhi, by simpa only [neg_neg] using neg_le_neg hlo⟩
  · exact ⟨halias, neg_ne_zero.mpr hν,
      by simpa only [PoissonSignedIndex.reflect, Int.natAbs_neg] using hbound⟩

theorem poisson_signed_cutoff_frequency_ne_zero {D : KernelData} (P : PoissonData D)
    {q : ℕ} {ζ C : ℝ} {w : PoissonSignedIndex} (hw : w ∈ P.signedCutoff q ζ C) :
    w.ν ≠ 0 := by
  unfold PoissonData.signedCutoff at hw
  exact (Finset.mem_filter.mp hw).2.2.1

/-- Smooth windows equal one on the inner core of the signed enlargement. -/
noncomputable def poissonSignedMask (D : KernelData) (q : ℕ) (ζ C : ℝ)
    (w : PoissonSignedIndex) : ℝ :=
  let K := C * (q : ℝ) ^ D.γ
  let N := C * (q : ℝ) ^ (D.γ + ζ)
  majorArcCutoff ((5 / 4) * (w.k.natAbs : ℝ) / K) *
    majorArcCutoff ((5 / 4) * ((w.s - w.k * (q : ℤ)).natAbs : ℝ) / N) *
    majorArcCutoff ((5 / 4) * (w.ν.natAbs : ℝ) / (N / w.g))

/-- The exact Fourier coefficient at a single signed index before grouping by level.
It includes the row Poisson factor and the line coefficient at the actual signed `ν`. -/
noncomputable def PoissonData.signedWeight {D : KernelData} (P : PoissonData D)
    (q : ℕ) (ζ C : ℝ) (w : PoissonSignedIndex) : ℝ :=
  let A := P.aScale q
  let row := (A : ℂ) * fourierWeight P.rowCutoff (A * ((w.k : ℝ) - (w.s : ℝ) / q))
  poissonSignedMask D q ζ C w * (row *
    ∑ x ∈ (P.pairIndex q).filter (fun x => ¬ x.zeroMode ∧ x.g = w.g ∧ x.j = w.j),
      P.productCoeff q x.firstProduct * star (P.productCoeff q x.secondProduct) *
        poissonLineCoefficient D q x.u x.v x.j x.residue w.ν).re

/-- Completion may split a signed term across level and dyadic blocks.
This is the completed weight of just that signed term. -/
noncomputable def PoissonData.completedAt {D : KernelData} (P : PoissonData D)
    (q : ℕ) (ζ : ℝ) (w : PoissonSignedIndex) : ℝ :=
  ∑ b ∈ (P.retained q ζ).filter (fun b => (P.frequency q b).signedIndex = w), P.completed q b

/-- Exact, signed coverage and the pointwise completion identity.
The identity is checked per frequency fiber, before adding distinct signed terms. -/
def poisson_signed_completion (D : KernelData) (P : PoissonData D)
    (q : ℕ) (ζ C : ℝ) : Prop :=
  (∀ b ∈ P.retained q ζ, (P.frequency q b).signedIndex ∈ P.signedCutoff q ζ C) ∧
  (∀ w ∈ P.signedCutoff q ζ C,
    (∃ b ∈ P.retained q ζ, (P.frequency q b).signedIndex = w) ∧
    P.completedAt q ζ w = P.signedWeight q ζ C w)

/-- The retained blocks cover the admissible spectrum and the full signed support
of (4.3), with exact equality of completed and uncompleted weights at each index. -/
def poisson_retained_blocks (D : KernelData) (P : PoissonData D) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    (P.retained q ζ).Nonempty ∧
    (∀ b : D.Block q, D.admissible q b → b ∈ P.retained q ζ) ∧
    (∀ b ∈ P.retained q ζ,
      let w := P.frequency q b
      w.pair ∈ P.pairIndex q ∧ ¬ w.pair.zeroMode ∧
      P.levelR q b ∣ w.pair.u ∧ P.levelV q b ∣ w.pair.v ∧
      w.s ≠ 0) ∧
    poisson_signed_completion D P q ζ C

theorem poisson_truncated_eq_signed_sum (D : KernelData) (P : PoissonData D)
    (h : poisson_retained_blocks D P) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      P.truncated q ζ = ∑ w ∈ P.signedCutoff q ζ C, P.signedWeight q ζ C w := by
  obtain ⟨C, hC, hq⟩ := h ζ hζ
  refine ⟨C, hC, hq.mono fun q hret => ?_⟩
  have hcover := hret.2.2.2
  calc
    P.truncated q ζ = ∑ w ∈ P.signedCutoff q ζ C, P.completedAt q ζ w := by
      exact (Finset.sum_fiberwise_of_maps_to hcover.1 (P.completed q)).symm
    _ = _ := Finset.sum_congr rfl fun w hw => (hcover.2 w hw).2

/-- In particular a positive-only relabeling, including `ν := 1` on every
retained block, violates coverage, even on a fiber of weight zero. -/
theorem poisson_retained_both_signs (D : KernelData) (P : PoissonData D)
    (h : poisson_retained_blocks D P) (ζ : ℝ) (hζ : 0 < ζ) :
    ∀ᶠ q : ℕ in oddPrimeFilter,
      (∃ b ∈ P.retained q ζ, (P.frequency q b).ν < 0) ∧
      (∃ b ∈ P.retained q ζ, 0 < (P.frequency q b).ν) := by
  obtain ⟨C, _, hq⟩ := h ζ hζ
  filter_upwards [hq] with q hret
  obtain ⟨b, hb⟩ := hret.1
  have hcover := hret.2.2.2
  have hw := hcover.1 b hb
  obtain ⟨b', hb', he⟩ := (hcover.2 _ (poisson_signed_cutoff_reflect P hw)).1
  have hν : (P.frequency q b).ν ≠ 0 := poisson_signed_cutoff_frequency_ne_zero P hw
  have href : (P.frequency q b').ν = -(P.frequency q b).ν :=
    congrArg PoissonSignedIndex.ν he
  rcases lt_or_gt_of_ne hν with hn | hp
  · exact ⟨⟨b, hb, hn⟩, ⟨b', hb', href.symm ▸ neg_pos.mpr hn⟩⟩
  · exact ⟨⟨b', hb', href.symm ▸ neg_neg_of_pos hp⟩, ⟨b, hb, hp⟩⟩

def bilinear_poisson_and_truncation (D : KernelData) (S : SamplingData) (P : PoissonData D) : Prop :=
  bilinear_coefficient_input D P ∧ poisson_retained_blocks D P ∧
  (∀ᶠ q : ℕ in oddPrimeFilter,
    0 < P.aScale q ∧ (P.aSupport q).Nonempty ∧ (P.residueSupport q).Nonempty ∧
    (q : ℝ) ^ (1 - D.γ) / 2 ≤ P.aScale q ∧ P.aScale q ≤ 2 * (q : ℝ) ^ (1 - D.γ) ∧
    P.residueSupport q = Finset.Icc 1 ⌈2 * Real.sqrt (q : ℝ)⌉ ∧
    (∀ a : ℤ, a ∈ P.aSupport q ↔ P.rowCutoff ((a : ℝ) / P.aScale q) ≠ 0) ∧
    (∀ s : ℤ, HasSum
      (fun k : ℤ => (P.aScale q : ℂ) *
        fourierWeight P.rowCutoff (P.aScale q * ((k : ℝ) - (s : ℝ) / q)))
      (∑ a ∈ P.aSupport q, P.rowCutoff ((a : ℝ) / P.aScale q) *
        additivePhase ((a : ℝ) * (s : ℝ) / q))) ∧
    (∀ (u v : ℕ) (j z : ℤ), 0 < v →
      HasSum
        (poissonLineCoefficient D q u v j z)
        (∑ y ∈ (P.residueSupport q).filter (fun y => (v : ℤ) ∣ y - z),
          lineWeight D q u v j ((y : ℝ) / Real.sqrt q)))) ∧
  poisson_square_expansion D S P ∧
  scalarPowerBound P.equalityTerm 2 ∧ scalarPowerBound P.zeroTerm 2 ∧
  scalarPowerBound P.intersectTerm 2 ∧
  (∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    ∀ a : ℤ, ∀ g : ℕ, 0 < g →
      Summable (poissonZeroAlias D n q a g) ∧ |P.zeroInner q a g| ≤ C * P.zeroEnvelope n q a g) ∧
  ContDiff ℝ ∞ P.rowCutoff ∧ HasCompactSupport P.rowCutoff ∧
  Function.support P.rowCutoff ⊆ Set.Ioi (0 : ℝ) ∧
  (∀ x, 0 ≤ (P.rowCutoff x).re ∧ (P.rowCutoff x).im = 0) ∧
  (∀ ζ A : ℝ, 0 < ζ → 0 < A →
    bigOOnOddPrimes (fun q => P.nonzeroTerm q - P.truncated q ζ) (fun q => (q : ℝ) ^ (-A)))

theorem poisson_nonzero_line_summable (D : KernelData) (S : SamplingData) (P : PoissonData D)
    (h : bilinear_poisson_and_truncation D S P) :
    ∀ᶠ q : ℕ in oddPrimeFilter, ∀ x ∈ P.pairIndex q,
      Summable (fun ν : {ν : ℤ // ν ≠ 0} => poissonLineCoefficient D q x.u x.v x.j x.residue ν) := by
  filter_upwards [h.2.2.1] with q hq x hx
  obtain ⟨_, _, _, _, _, _, _, _, hline⟩ := hq
  exact (hline x.u x.v x.j x.residue (poisson_pair_v_pos D P q x hx)).summable.subtype _

theorem poisson_square_from_expansion (D : KernelData) (S : SamplingData) (P : PoissonData D)
    (h : bilinear_poisson_and_truncation D S P) :
    ∀ᶠ q : ℕ in oddPrimeFilter,
      P.rowSquare S q = P.equalityTerm q + P.zeroTerm q - P.intersectTerm q + P.nonzeroTerm q :=
  h.2.2.2.1.mono fun q hq => hq.trans (poisson_inclusion_exclusion D P q)

theorem poisson_sumII_sq_le (D : KernelData) (S : SamplingData) (P : PoissonData D)
    (h : bilinear_poisson_and_truncation D S P) :
    bigOOnOddPrimes (fun q => ‖P.sumII S q‖ ^ 2)
      (fun q => (q : ℝ) ^ (1 - D.γ) * P.square q) := by
  obtain ⟨C, hC, hbound⟩ := bilinear_sumII_sq_le D S P h.1
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, h.2.2.2.1] with q hb heq
  simpa only [← heq] using hb

theorem poisson_retained_eventually (D : KernelData) (S : SamplingData) (P : PoissonData D)
    (h : bilinear_poisson_and_truncation D S P) (ζ : ℝ) (hζ : 0 < ζ) :
    ∀ᶠ q : ℕ in oddPrimeFilter, (P.retained q ζ).Nonempty ∧
      ∀ b : D.Block q, D.admissible q b → b ∈ P.retained q ζ := by
  obtain ⟨_, _, hret⟩ := h.2.1 ζ hζ
  exact hret.mono fun _ hr => ⟨hr.1, hr.2.1⟩

theorem poisson_retained_indexes_nonzero (D : KernelData) (S : SamplingData) (P : PoissonData D)
    (h : bilinear_poisson_and_truncation D S P) (ζ : ℝ) (hζ : 0 < ζ) :
    ∀ᶠ q : ℕ in oddPrimeFilter, ∀ b ∈ P.retained q ζ,
      (P.frequency q b).pair ∈ (P.pairIndex q).filter (fun x => x.s ≠ 0 ∧ ¬ x.zeroMode) := by
  obtain ⟨_, _, hret⟩ := h.2.1 ζ hζ
  filter_upwards [hret] with q hq b hb
  obtain ⟨hm, hz, _, _, hn⟩ := hq.2.2.1 b hb
  exact Finset.mem_filter.mpr ⟨hm, hn, hz⟩

def kuznetsov_separated (D : KernelData) (P : PoissonData D) : Prop :=
  ∀ ζ : ℝ, 0 < ζ →
  (∀ᶠ q : ℕ in oddPrimeFilter, ∀ b ∈ P.retained q ζ,
    P.completed q b = P.outside q b * P.separated q b ∧
    (P.levelR q b, P.levelV q b) = D.blockModuli q b ∧
    0 < P.levelR q b ∧ 0 < P.levelV q b ∧ (P.levelR q b).Coprime (P.levelV q b) ∧
    P.outside q b = P.leadingAM q b / Real.sqrt (P.levelR q b) ∧
    0 < P.Cmod q b ∧
    P.besselScale q b =
      Real.sqrt ((P.dyadicD q b : ℝ) * P.dyadicN q b * (P.shiftJ q b).natAbs) / P.Cmod q b ∧
    0 < P.besselScale q b) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    ∀ b ∈ P.retained q ζ, ∀ t : ℝ,
    |P.transform q b t| ≤ C * (q : ℝ) ^ ε *
      (1 + P.besselScale q b + |Real.log (P.besselScale q b)|) /
        (2 + |t|) ^ (5 / 2 : ℝ)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    ∀ b ∈ P.retained q ζ, ∀ u : ℝ, 0 < u → u ≤ 7 / 64 →
      |P.exceptionalTransform q b u| ≤ C * (q : ℝ) ^ ε *
        (1 + |Real.log (P.besselScale q b)|) * max 1 (P.besselScale q b ^ (-2 * u))) ∧
  (∃ C_out : ℝ, 0 < C_out ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    ∀ b ∈ P.retained q ζ,
      |P.leadingAM q b| ≤ C_out * (P.aScale q * Real.sqrt (q : ℝ)))

theorem kuznetsov_outside_bound (D : KernelData) (P : PoissonData D)
    (h : kuznetsov_separated D P) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter, ∀ b ∈ P.retained q ζ,
      |P.outside q b| ≤ C * (P.aScale q * Real.sqrt (q : ℝ)) / Real.sqrt (P.levelR q b) := by
  obtain ⟨hshape, _, _, C, hC, hscale⟩ := h ζ hζ
  refine ⟨C, hC, ?_⟩
  filter_upwards [hshape, hscale] with q hq hqscale b hb
  obtain ⟨_, _, hr, _, _, heq, _⟩ := hq b hb
  have hsqrt : 0 < Real.sqrt (P.levelR q b : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr hr)
  rw [heq, abs_div, abs_of_pos hsqrt]
  exact div_le_div_of_nonneg_right (hqscale b hb) hsqrt.le

/-- A multiplier growing like q cannot satisfy the uniform outside scale. -/
theorem kuznetsov_outside_not_superlinear (D : KernelData) (P : PoissonData D)
    (h : kuznetsov_separated D P) (ζ : ℝ) (hζ : 0 < ζ) :
    ∀ᶠ q : ℕ in oddPrimeFilter, ∀ b ∈ P.retained q ζ,
      P.outside q b ≠ ((q : ℝ) + 1) *
        (1 + |P.aScale q * Real.sqrt (q : ℝ) / Real.sqrt (P.levelR q b)|) := by
  obtain ⟨C, hC, hbound⟩ := kuznetsov_outside_bound D P h ζ hζ
  filter_upwards [hbound, natReal_tendsto.eventually (eventually_ge_atTop C)]
    with q hq hlarge b hb
  intro heq
  let S := P.aScale q * Real.sqrt (q : ℝ) / Real.sqrt (P.levelR q b)
  have hscale : |P.outside q b| ≤ C * S := by
    simpa only [mul_div_assoc, S] using hq b hb
  have hstrict : C * S < ((q : ℝ) + 1) * (1 + |S|) := by
    calc
      C * S ≤ C * |S| := mul_le_mul_of_nonneg_left (le_abs_self S) hC.le
      _ < C * (1 + |S|) := mul_lt_mul_of_pos_left (by linarith) hC
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hle : ((q : ℝ) + 1) * (1 + |S|) ≤ |P.outside q b| := by
    change ((q : ℝ) + 1) *
      (1 + |P.aScale q * Real.sqrt (q : ℝ) / Real.sqrt (P.levelR q b)|) ≤ |P.outside q b|
    rw [← heq]
    exact le_abs_self _
  exact (not_lt_of_ge hscale) (hstrict.trans_le hle)

/-- The basis index is the character and old stretch at the given conductor. -/
structure HarmonicData where
  Basis : ℕ → ℕ → Type
  basis : (L w : ℕ) → Finset (Basis L w)
  harmonic : (L w : ℕ) → Basis L w → Bool → ℤ → ℝ → ℂ
  continuousBlock : ℕ → ℕ → ℕ → ℤ → ℝ

def young_continuous_harmonic (H : HarmonicData) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ r v w : ℕ, 0 < r → 0 < v → 0 < w → r.Coprime v → w ^ 2 ∣ r * v →
      ∀ n : ℤ, n ≠ 0 → ∀ t : ℝ, t ≠ 0 → ∀ cusp : Bool,
      (∑ b ∈ H.basis (r * v) w, ‖H.harmonic (r * v) w b cusp n t‖ ^ 2) ≤
        C * ((r * v : ℕ) * (n.natAbs : ℝ) * (2 + |t|)) ^ ε *
          ((w : ℝ) * (Nat.gcd n.natAbs (r * v / w ^ 2) : ℝ) / (r * v : ℕ))) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ L D N : ℕ, 0 < L → 0 < D → 0 < N → ∀ j : ℤ, j ≠ 0 →
      |H.continuousBlock L D N j| ≤
        C * ((L : ℝ) * D * N * j.natAbs) ^ ε * ((D : ℝ) * N / L) *
          ∑ w ∈ L.divisors.filter (fun w => w ^ 2 ∣ L),
            (w : ℝ) * Real.sqrt (Nat.gcd j.natAbs (L / w ^ 2)))

structure EisensteinData (D : KernelData) where
  samples : ℕ → ℝ → ℝ → ℂ
  haarMean : ℕ → ℝ → ℂ
  cuspPeriod : ℕ → ℝ → ℕ → ℂ
  FnormSq : ℕ → ℝ → ℝ
  trace : ℕ → Fin 4 → ℝ
  heckeTrace : ℕ → Fin 4 → ℝ
  coefficient : ℕ → ℕ → ℤ → ℂ
  levelOne : ℕ → ℕ → ℤ → ℝ → ℂ
  sobolev : ℕ → ℕ → ℝ
  continuousGram : ℕ → ℕ → ℕ → Matrix (Fin 4) (Fin 4) ℂ
  gramInv : ℕ → ℕ → ℕ → Matrix (Fin 4) (Fin 4) ℂ
  stretchCoordinates : ℕ → ℕ → ℕ → Fin 4 → ℂ
  projectedCoordinates : ℕ → ℕ → ℕ → Fin 4 → ℂ
  cuspBumpNorm : ℕ → ℝ
  cuspBumpPair : ℕ → ℝ
  fourthTrace : ℕ → ℝ
  seed : ℕ → ℝ → ℝ → ℝ → ℂ
  seedDerivative : ℕ → ℝ → ℕ → ℝ → ℝ → ℂ
  latticeValueNorm : ℕ → ℝ → ℝ → ℝ
  cuspBumpIsCentered : ℕ → ℝ
  cuspBumpCuspPeriod : ℕ → ℕ → ℂ
  Form : ℕ → Type
  formFintype : ∀ ℓ : ℕ, Fintype (Form ℓ)
  formNonempty : ∀ ℓ : ℕ, 0 < ℓ → Nonempty (Form ℓ)
  formHeight : (ℓ : ℕ) → Form ℓ → ℝ
  whittaker : (q : ℕ) → D.Dyad q → (ℓ : ℕ) → Form ℓ → ℕ → ℤ → ℂ
  heckeEig : (q : ℕ) → D.Dyad q → (ℓ : ℕ) → Form ℓ → ℕ → ℂ
  oldGramChange : (q : ℕ) → D.Dyad q → (ℓ : ℕ) → Form ℓ → ℕ → ℝ

/-- Count supplied primitive forms up to the spectral height. -/
noncomputable def EisensteinData.weylCount {D : KernelData} (E : EisensteinData D)
    (ℓ : ℕ) (T : ℝ) : ℕ := by
  classical
  letI := E.formFintype ℓ
  exact (Finset.univ.filter (fun f : E.Form ℓ => E.formHeight ℓ f ≤ T)).card

theorem primitive_form_basis_nonempty {D : KernelData} (E : EisensteinData D) {ℓ : ℕ}
    (hℓ : 0 < ℓ) : Nonempty (E.Form ℓ) := E.formNonempty ℓ hℓ

def eisenstein_ray_and_trace (D : KernelData) (S : SamplingData) (E : EisensteinData D) : Prop :=
  (∀ᶠ q : ℕ in oddPrimeFilter, ∀ U t : ℝ, 1 ≤ U → U < 4 * (q : ℝ) / 5 →
    E.samples q U t * Real.sqrt (q : ℝ) = S.JD q U t ∧
    E.haarMean q U = 0 ∧ ∀ n : ℕ, E.cuspPeriod q U n = 0) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter, ∀ U : ℝ, 0 < U → U ≤ Real.sqrt (q : ℝ) →
    E.FnormSq q U ≤ C * Real.log (2 * Real.sqrt (q : ℝ) / U) ∧
      (∀ shortest : ℝ, 0 < shortest → E.latticeValueNorm q U shortest ≤ C *
        (1 + min (Real.sqrt (q : ℝ) / U) shortest⁻¹)) ∧
      (∀ x y : ℝ, 2 < x → E.seed q U x y = 0) ∧
      ∀ d : Fin 4, E.trace q d = E.heckeTrace q d) ∧
  (∀ order : ℕ, ∃ C e : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    ∀ U : ℝ, 0 < U → U ≤ Real.sqrt (q : ℝ) → ∀ x y : ℝ,
      ‖E.seedDerivative q U order x y‖ ≤ C * (Real.sqrt (q : ℝ) / U) ^ e)

/-- The Eisenstein observable at the prescribed logarithmic cutoff. -/
def LogCutoffSample (D : KernelData) (E : EisensteinData D) : Prop :=
  ∀ᶠ q : ℕ in oddPrimeFilter, ∀ t : ℝ,
    E.samples q (D.stripCutoff q) t * Real.sqrt (q : ℝ) = D.stripped q (D.stripCutoff q) t ∧
    E.haarMean q (D.stripCutoff q) = 0 ∧ ∀ n : ℕ, E.cuspPeriod q (D.stripCutoff q) n = 0

theorem logarithmic_stripping_range (D : KernelData) :
    ∀ᶠ q : ℕ in oddPrimeFilter,
      1 ≤ D.stripCutoff q ∧ D.stripCutoff q ≤ Real.sqrt (q : ℝ) ∧
        D.stripCutoff q < 4 * (q : ℝ) / 5 := by
  filter_upwards [eventually_log_one,
    natReal_tendsto.eventually (eventually_ge_atTop (4 : ℝ)),
    logPowerBound D.stripLogPower (show (0 : ℝ) < 1 / 2 by norm_num) zero_lt_one]
    with q hl hq hp
  let x : ℝ := q
  have hx : 0 ≤ x := by linarith
  have hlpow : 1 ≤ (Real.log x) ^ D.stripLogPower :=
    Real.one_le_rpow hl (by linarith [D.stripLogPower_gt_one])
  have hlpos : 0 < (Real.log x) ^ D.stripLogPower := zero_lt_one.trans_le hlpow
  have hpow : (Real.log x) ^ D.stripLogPower ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    change Real.log x ^ D.stripLogPower ≤ 1 * x ^ (1 / 2 : ℝ) at hp
    simpa only [one_mul] using hp
  have hsqrt : Real.sqrt x ≤ x / 2 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by linarith, by nlinarith [mul_nonneg hx (sub_nonneg.mpr hq)]⟩
  change 1 ≤ Real.sqrt x / (Real.log x) ^ D.stripLogPower ∧
    Real.sqrt x / (Real.log x) ^ D.stripLogPower ≤ Real.sqrt x ∧
    Real.sqrt x / (Real.log x) ^ D.stripLogPower < 4 * x / 5
  have hupper := div_le_self (Real.sqrt_nonneg x) hlpow
  exact ⟨(one_le_div hlpos).2 hpow, hupper, hupper.trans_lt (hsqrt.trans_lt (by linarith))⟩

theorem eisenstein_sample_at_log_cutoff (D : KernelData) (S : SamplingData)
    (E : EisensteinData D) (h : eisenstein_ray_and_trace D S E) (hJD : S.JD = D.stripped) :
    LogCutoffSample D E := by
  filter_upwards [h.1, logarithmic_stripping_range D] with q hq hr t
  rw [← hJD]
  exact hq _ t hr.1 hr.2.2

/-- The physical norm of the coordinate vector, computed as the square root of its
Gram quadratic form. The projected coordinates carry the Gram action on the stretch coefficients. -/
noncomputable def EisensteinData.projectionCoordinateNorm {D : KernelData}
    (E : EisensteinData D) (q p r : ℕ) : ℝ :=
  Real.sqrt ((∑ i : Fin 4, star (E.stretchCoordinates q p r i) * E.projectedCoordinates q p r i).re)

def continuous_projection_and_fourier (D : KernelData) (E : EisensteinData D) : Prop :=
  (∀ᶠ q : ℕ in oddPrimeFilter,
    (∀ p r : ℕ, D.admissiblePrimePair q p r →
      (E.gramInv q p r * E.continuousGram q p r = 1 ∧
        (E.continuousGram q p r).IsHermitian ∧
        ∀ i : Fin 4, E.continuousGram q p r i i = 1) ∧
      (E.continuousGram q p r).mulVec (E.stretchCoordinates q p r) =
        E.projectedCoordinates q p r ∧
      E.projectionCoordinateNorm q p r = D.projNormAt q 0 p r) ∧
    ∀ (d : ℕ) (k : ℤ), 0 < d → k ≠ 0 →
      E.coefficient q d k =
        if (d : ℤ) ∣ k then
          E.levelOne q d (k / d) (d / ((q : ℝ) * (q : ℝ) ^ D.γ)) else 0) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    ∀ (d : ℕ) (k : ℤ), 0 < d → k ≠ 0 →
      ‖E.levelOne q d k (d / ((q : ℝ) * (q : ℝ) ^ D.γ))‖ ≤
        C * (q : ℝ) ^ ε * Real.sqrt (d / ((q : ℝ) * (q : ℝ) ^ D.γ)) * E.sobolev q d) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    ∀ p r : ℕ, D.admissiblePrimePair q p r →
      (∀ i j : Fin 4, ‖E.gramInv q p r i j‖ ≤ C) ∧
      ∀ i j : Fin 4, i ≠ j →
        ‖E.continuousGram q p r i j‖ ≤ C * ((q : ℝ) ^ D.γ) ^ (-(1 / 2 : ℝ) + 7 / 64)) ∧
  (∀ A ε : ℝ, 0 < A → 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    ∀ d : ℕ, 0 < d → ∀ k : ℤ, k ≠ 0 →
      ‖E.coefficient q d k‖ ≤ C * (q : ℝ) ^ ε *
        Real.sqrt (d / ((q : ℝ) * (q : ℝ) ^ D.γ)) * E.sobolev q d /
          (1 + (k.natAbs : ℝ) / ((q : ℝ) * (q : ℝ) ^ D.γ)) ^ A) ∧
  ProjectionUpper D (1 / 2)

theorem continuous_projection_coordinate_norm (D : KernelData) (E : EisensteinData D)
    (h : continuous_projection_and_fourier D E) :
    ∀ᶠ q : ℕ in oddPrimeFilter, ∀ p r : ℕ, D.admissiblePrimePair q p r →
      E.projectionCoordinateNorm q p r = D.projNormAt q 0 p r :=
  h.1.mono fun _ hq p r hpr => (hq.1 p r hpr).2.2

/-- The unit diagonal excludes the signed diagonal counterexample. -/
theorem continuous_projection_not_signed_diagonal (D : KernelData) (E : EisensteinData D)
    (h : continuous_projection_and_fourier D E) :
    ∀ᶠ q : ℕ in oddPrimeFilter, ∀ p r : ℕ, D.admissiblePrimePair q p r →
      E.continuousGram q p r ≠
        Matrix.diagonal (fun i : Fin 4 => if i = 0 then (1 : ℂ) else -1) := by
  filter_upwards [h.1] with q hq
  intro p r hpr hneg
  have hii := (hq.1 p r hpr).1.2.2 (1 : Fin 4)
  have hne : (1 : Fin 4) ≠ 0 := by decide
  rw [hneg] at hii
  norm_num [Matrix.diagonal_apply, hne] at hii

theorem projection_coordinates_nonzero (D : KernelData) (E : EisensteinData D)
    (hp : continuous_projection_and_fourier D E) (hl : FamilyProjectionLower D)
    (hw : D.weightsNonzero) :
    ∀ᶠ q : ℕ in oddPrimeFilter,
      E.projectedCoordinates q (D.primeFamily q).1 (D.primeFamily q).2 ≠ 0 := by
  obtain ⟨c, _, hlow⟩ := projNorm_pos_all_orders D D.projNorm_mono_order hl hw
  filter_upwards [hlow, continuous_projection_coordinate_norm D E hp] with q hq hnorm
  intro hzero
  have heq := hnorm _ _ hq.1
  have hz : E.projectionCoordinateNorm q (D.primeFamily q).1 (D.primeFamily q).2 = 0 := by
    simp [EisensteinData.projectionCoordinateNorm, hzero]
  have hpos : 0 < D.projNormAt q 0 (D.primeFamily q).1 (D.primeFamily q).2 :=
    hq.2.1.trans_le (hq.2.2 0)
  exact hpos.ne' (heq.symm.trans hz)

def cusp_test_lower_bound (D : KernelData) (E : EisensteinData D) : Prop :=
  (∀ᶠ q : ℕ in oddPrimeFilter, D.admissiblePrimePair q (D.primeFamily q).1 (D.primeFamily q).2) ∧
  (littleOOnOddPrimes (fun q => ((D.primeFamily q).1 : ℝ) / (q : ℝ)^D.γ - 1) (fun _ => 1)) ∧
  (littleOOnOddPrimes (fun q => ((D.primeFamily q).2 : ℝ) / (q : ℝ)^D.γ - 1) (fun _ => 1)) ∧
  (D.weightsNonzero →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      c * (q : ℝ) ^ (-D.γ) ≤ E.cuspBumpPair q ∧
      E.cuspBumpPair q ≤ E.cuspBumpNorm q * D.familyNorm q ∧
      0 < E.cuspBumpNorm q ∧ E.cuspBumpNorm q ≤ C * (q : ℝ) ^ (-D.γ / 2) ∧
      E.cuspBumpIsCentered q = 0 ∧ ∀ n : ℕ, E.cuspBumpCuspPeriod q n = 0)

def hecke_fourth_mass (D : KernelData) (E : EisensteinData D) : Prop :=
  (∀ᶠ q : ℕ in oddPrimeFilter, D.fullMassSq q = E.fourthTrace q) ∧
  littleOOnOddPrimes (fun q => E.fourthTrace q - (D.FD_normSq q) ^ 2) (fun _ => 1)

def whittakerSmallFactor (x : ℝ) : ℝ := max 1 (x ^ (-(7 / 64) : ℝ))

theorem whittaker_small_arg_gt_one :
    1 < whittakerSmallFactor (1 / 2) ∧ ((max 1 (1 / 2 : ℝ)) ^ (-(7 / 64) : ℝ)) = 1 := by
  constructor
  · apply lt_of_lt_of_le _ (le_max_right _ _)
    calc
      1 = (1 / 2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ < (1 / 2 : ℝ) ^ (-(7 / 64) : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num)
  · norm_num

def old_and_sparse_whittaker (D : KernelData) (E : EisensteinData D) : Prop :=
  scalarPowerBound D.oldCusp (-3 / 8 + (15 / 8) * D.γ) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    ∀ d : D.Dyad q, D.admissibleDyad q d → ∀ ℓ₀ X : ℕ, 0 < ℓ₀ → ∀ f : E.Form ℓ₀,
      ∑ n ∈ Finset.Icc 1 X, ‖E.heckeEig q d ℓ₀ f n‖ ^ 8 ≤ C * X * (q : ℝ) ^ ε) ∧
  (∀ A ε : ℝ, 0 < A → 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    ∀ b : D.Dyad q, D.admissibleDyad q b → ∀ ℓ₀ d : ℕ,
      let L := (D.dyadPrimes q b).1 * (D.dyadPrimes q b).2
      0 < ℓ₀ → ℓ₀ ∣ L → 0 < d → d ∣ L / ℓ₀ → ∀ (f : E.Form ℓ₀) (k : ℤ), k ≠ 0 →
      let y := 1 / ((q : ℝ) * D.dyadScale q b)
      ‖E.whittaker q b ℓ₀ f d k‖ ≤
        if (d : ℤ) ∣ k then
          C * (q : ℝ) ^ ε * Real.sqrt y * Real.sqrt ((d : ℝ) / L) *
          ‖E.heckeEig q b ℓ₀ f (k / (d : ℤ)).natAbs‖ *
          whittakerSmallFactor ((k.natAbs : ℝ) * y) /
          (1 + (k.natAbs : ℝ) * y) ^ A
        else 0) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    ∀ b : D.Dyad q, D.admissibleDyad q b → ∀ ℓ₀ d : ℕ, 0 < ℓ₀ → 0 < d →
      (∀ f : E.Form ℓ₀, |E.oldGramChange q b ℓ₀ f d| ≤ C * (q : ℝ) ^ ε) ∧
      ∀ T : ℝ, 0 ≤ T → (E.weylCount ℓ₀ T : ℝ) ≤ C * ℓ₀ * (1 + T)^2)

abbrev joint_cusp_budget := JointCuspBudgetSpec
abbrev sparse_new_eighth_moment := SparseNewEighthSpec
abbrev prime_short_arc_variance := PrimeShortArcVarianceSpec
abbrev twisted_rough_cancellation := TwistedRoughCancellationSpec

end FareyGoldbach.HorocycleSemiprimeSpectrum.Analysis



namespace FareyGoldbach.HorocycleSemiprimeSpectrum.Analysis

def coprimeBox (R V : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 V)).filter (fun rv => rv.1.Coprime rv.2)

noncomputable def divisorWeight (j : ℤ) : ℝ :=
  ∑ e ∈ j.natAbs.divisors, (e.divisors.card : ℝ) / Real.sqrt e

/-- Uniformly summable continuous blocks with both frequency lengths retained. -/
def ContinuousBoxBound (H : HarmonicData) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (R V : ℕ) (j : ℤ), j ≠ 0 → ∀ loss : ℝ, 0 ≤ loss →
    ∀ Dlen Nlen : ℕ × ℕ → ℕ,
    (∀ rv ∈ coprimeBox R V, 0 < Dlen rv ∧ 0 < Nlen rv ∧
      (Dlen rv : ℝ) * Nlen rv ≤ loss * ((rv.1 * rv.2 : ℕ) : ℝ)) →
    (∑ rv ∈ coprimeBox R V,
      |H.continuousBlock (rv.1 * rv.2) (Dlen rv) (Nlen rv) j|) ≤
        (C * ((R : ℝ) * V * R * V * loss * j.natAbs) ^ ε * loss) *
          ((R : ℝ) * V * (1 + Real.log R) * (1 + Real.log V) * divisorWeight j)

theorem conductor_box_bound (H : HarmonicData) (h : young_continuous_harmonic H) :
    ContinuousBoxBound H := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := h.2 ε hε
  refine ⟨C, hC, ?_⟩
  intro R V j hj loss hloss Dl Nl hlen
  let scale : ℝ := C * ((R : ℝ) * V * R * V * loss * j.natAbs) ^ ε * loss
  have hscale : 0 ≤ scale := by dsimp [scale]; positivity
  let W := fun rv : ℕ × ℕ =>
    ∑ w ∈ (rv.1 * rv.2).divisors.filter (fun w => w ^ 2 ∣ rv.1 * rv.2),
      (w : ℝ) * Real.sqrt (j.natAbs.gcd ((rv.1 * rv.2) / w ^ 2) : ℝ)
  calc
    _ ≤ ∑ rv ∈ coprimeBox R V, scale * W rv := by
      apply Finset.sum_le_sum
      intro rv hrv
      obtain ⟨hr, hv⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hrv).1
      obtain ⟨hr0, hrR⟩ := Finset.mem_Icc.mp hr
      obtain ⟨hv0, hvV⟩ := Finset.mem_Icc.mp hv
      obtain ⟨hD, hN, hDN⟩ := hlen rv hrv
      have hrp : 0 < rv.1 := by omega
      have hvp : 0 < rv.2 := by omega
      let L : ℝ := ((rv.1 * rv.2 : ℕ) : ℝ)
      have hL : 0 < L := by
        dsimp [L]
        exact_mod_cast Nat.mul_pos hrp hvp
      have hbox : L ≤ (R : ℝ) * V := by
        dsimp [L]
        exact_mod_cast Nat.mul_le_mul hrR hvV
      have hratio : (Dl rv : ℝ) * (Nl rv : ℝ) / L ≤ loss :=
        (div_le_iff₀ hL).2 hDN
      have hprod : L * Dl rv * Nl rv * j.natAbs ≤
          (R : ℝ) * V * R * V * loss * j.natAbs := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc
          _ = L * ((Dl rv : ℝ) * Nl rv) := by ring
          _ ≤ ((R : ℝ) * V) * (loss * ((R : ℝ) * V)) :=
            mul_le_mul hbox (hDN.trans (mul_le_mul_of_nonneg_left hbox hloss))
              (by positivity) (by positivity)
          _ = _ := by ring
      have hW : 0 ≤ W rv := by dsimp [W]; exact Finset.sum_nonneg fun _ _ => by positivity
      refine (h (rv.1 * rv.2) (Dl rv) (Nl rv) (Nat.mul_pos hrp hvp) hD hN j hj).trans ?_
      unfold scale
      have h₁ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hprod hε.le) hC.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul h₁ hratio (by positivity) (by positivity)) hW
    _ = scale * ∑ rv ∈ coprimeBox R V, W rv := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finite.allocated_divisor_original_sum R V j hj) hscale

structure VarianceData (D : KernelData) where
  shortPrimes : (q : ℕ) → D.Dyad q → Finset ℕ
  longPrimes : (q : ℕ) → D.Dyad q → Finset ℕ
  rows : (q : ℕ) → D.Dyad q → Finset ℕ
  α : (q : ℕ) → D.Dyad q → ℕ → ℂ
  weights : (q : ℕ) → D.Dyad q → ℕ → ℝ
  observable : (q : ℕ) → D.Dyad q → ℕ → ℕ → ℂ
  discrepancy : (q : ℕ) → D.Dyad q → ℕ × ℕ → ℂ
  haar : (q : ℕ) → D.Dyad q → ℕ × ℕ → ℂ
  length : (q : ℕ) → D.Dyad q → ℝ
  diagonalBudget : (q : ℕ) → D.Dyad q → ℝ

def variance_rows (D : KernelData) (V : VarianceData D) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    ∀ d : D.Dyad q, D.admissibleDyad q d →
      let P := V.shortPrimes q d
      let N := V.longPrimes q d
      let I := V.rows q d
      let X := V.length q d
      let W := V.weights q d
      let F := V.observable q d
      let δ := V.discrepancy q d
      let H := V.haar q d
      let diag := V.diagonalBudget q d
      P = (Finset.Icc ⌈D.dyadScale q d⌉₊ ⌊2 * D.dyadScale q d⌋₊).filter Nat.Prime ∧
      (∀ n ∈ N, n.Prime) ∧
      X = (q : ℝ) / D.dyadScale q d ∧ 0 < X ∧ N.Nonempty ∧ N ⊆ I ∧
      (∀ n ∈ N, ‖V.α q d n‖ ≤ 1) ∧ (∀ n ∈ I, 0 ≤ W n) ∧ (∀ n ∈ N, 1 ≤ W n) ∧
      (∑ p ∈ P, ∑ n ∈ I, W n * ‖F p n‖ ^ 2) ≤ diag ∧
      (∀ pr ∈ P.offDiag, Finite.weightedPrimeMoment I W F pr = (X : ℂ) * (δ pr + H pr)) ∧
      Real.sqrt ((P.card * (P.card - 1) : ℕ) : ℝ) ≤ C * (D.dyadScale q d / Real.log q) ∧
      D.shortArcVariance q d = ∑ pr ∈ P.offDiag, ‖δ pr‖ ^ 2 ∧
      |D.shortArcSum q d| = ‖∑ n ∈ N, V.α q d n * ∑ p ∈ P, F p n‖ ^ 2 /
        ((N.card : ℝ) * X) ∧
      diag / X + (∑ pr ∈ P.offDiag, ‖H pr‖) ≤ |D.shortArcBase q d|) ∧
  uniformDyadLittleO D.Dyad D.admissibleDyad D.shortArcBase
    (fun q d => (D.dyadScale q d)^2 / (Real.log q)^3)

theorem variance_rows_bound (D : KernelData) (V : VarianceData D) (h : variance_rows D V) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      ∀ d : D.Dyad q, D.admissibleDyad q d →
        |D.shortArcSum q d| ≤ |D.shortArcBase q d| +
          C * (D.dyadScale q d / Real.log q) * Real.sqrt |D.shortArcVariance q d| := by
  obtain ⟨C, hC, hv⟩ := h.1
  refine ⟨C, hC, hv.mono ?_⟩
  intro q hv d hd
  obtain ⟨_, _, _, hX, hlong, hsub, hα, hw, hm, hdiag, hp, hcp, he, hs, hbase⟩ := hv d hd
  have h := Finite.prime_pair_variance_full_budget _ _ _ (V.α q d) _ _ _ _ _ _
    (le_of_lt hX) hsub hα hw hm hdiag hp
  have hn := Finite.prime_pair_variance_normalize _ _ _ _ _ _ _ _ hX hlong hcp h
  have hnonneg : 0 ≤ D.shortArcVariance q d := he.symm ▸
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [abs_of_nonneg hnonneg, he]
  exact hs.le.trans (hn.trans (add_le_add hbase le_rfl))

/-- Local comparison inputs. The outer sums are supplied at their actual scales. -/
structure AnalyticData (D : KernelData) where
  S : SamplingData
  P : PoissonData D
  H : HarmonicData
  E : EisensteinData D
  V : VarianceData D
  fK : ℕ → ℕ → ℂ
  interior : ℕ → ℝ → ℝ → ℝ → ℝ
  patch : ℕ → ℝ → ℝ → ℝ → ℝ
  smallTail : ℕ → ℝ → ℝ

structure analyticInputs (D : KernelData) (X : AnalyticData D) : Prop where
  lattice : siegel_sampling X.S
  progressions : sharp_progression X.S
  envelope : cusp_envelope X.S
  stripping : major_arc_transfer D X.S X.fK
  pairProfiles : ∀ U : ℝ, 1 ≤ U → ∀ η : ℝ, 0 < η → pair_test_profile X.S U η
  paired : paired_progression X.S
  smoothPairs : su_smooth_pairing X.S
  counts : prime_counts_and_boundaries X.S
  poisson : bilinear_poisson_and_truncation D X.S X.P
  separation : kuznetsov_separated D X.P
  harmonic : young_continuous_harmonic X.H
  rayTrace : eisenstein_ray_and_trace D X.S X.E
  projection : continuous_projection_and_fourier D X.E
  cuspTest : cusp_test_lower_bound D X.E
  fourthMass : hecke_fourth_mass D X.E
  oldWhittaker : old_and_sparse_whittaker D X.E
  kernel_match : X.S.K = D.kernel ∧ X.S.JD = D.stripped
  band_match : X.S.bandCount = D.bandCount ∧ X.S.lowerEndpoint = D.c₁ ∧ X.S.upperEndpoint = D.c₂
  indices : IndexCoverage D
  approximation :
    ∀ U : ℝ, 1 ≤ U → ∀ η δ : ℝ, 0 < η → 0 < δ →
      ∀ᶠ q : ℕ in oddPrimeFilter,
        D.bandSumK q = X.interior q U η δ + X.patch q U η δ + X.smallTail q U
  interior_cancellation :
    ∀ U : ℝ, 1 ≤ U → ∀ η δ : ℝ, 0 < η → 0 < δ →
      pair_test_profile X.S U η → su_smooth_pairing_at X.S U η →
      littleOOnOddPrimes (fun q => X.interior q U η δ) scaleSemiprime
  rough_endpoint_control :
    cusp_envelope X.S → prime_counts_and_boundaries X.S →
      ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U → ∀ η δ : ℝ, 0 < η → 0 < δ →
        ∀ᶠ q : ℕ in oddPrimeFilter,
          |X.patch q U η δ| + |X.smallTail q U| ≤
            C * (U * (η + δ) + U⁻¹) * |scaleSemiprime q|
  rough_sieve : siegel_sampling X.S → sharp_progression X.S → cusp_envelope X.S →
    RoughSieveEstimate D
  rough_rows :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      D.roughRows q ⊆ D.window q ∧
      (∀ n ∈ D.roughRows q, ∀ p : ℕ, p.Prime → p ∣ n → (q : ℝ)^β < (p : ℝ)) ∧
      ((D.roughRows q).card : ℝ) ≤ C * (q : ℝ) / (Real.log q)^2
  continuous_recombine :
    bilinear_poisson_and_truncation D X.S X.P →
    bigOOnOddPrimes (fun q => ‖X.P.sumII X.S q‖ ^ 2)
      (fun q => (q : ℝ) ^ (1 - D.γ) * X.P.square q) →
    kuznetsov_separated D X.P →
    (∀ ζ : ℝ, 0 < ζ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      X.P.truncated q ζ = ∑ w ∈ X.P.signedCutoff q ζ C, X.P.signedWeight q ζ C w) →
    ContinuousBoxBound X.H →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      |D.E_cont q| ≤ C * (q : ℝ) ^ ((1 - D.γ) + 1 / 2 + (7 / 2) * D.γ + ε)
  zero_recombine : bilinear_poisson_and_truncation D X.S X.P →
    (∀ᶠ q : ℕ in oddPrimeFilter, X.P.rowSquare X.S q =
      X.P.equalityTerm q + X.P.zeroTerm q - X.P.intersectTerm q + X.P.nonzeroTerm q) →
    (∀ (c : ℕ → ℂ) (X v n : ℕ), 0 < v → n ≠ 0 →
      (∀ V ∈ Finset.Icc 1 X, c V = ∑ d ∈ (V.gcd n).divisors,
        (d : ℂ) * (ArithmeticFunction.moebius (V / d) : ℂ)) →
      ∑ V ∈ (Finset.Icc 1 X).filter (fun V => v ∣ V), ‖c V‖ ≤
        (X : ℝ) / v * (v.gcd n : ℕ) * n.divisors.card) →
    (∀ (L U C n : ℕ), 0 < L → U ≤ C * L → n ≠ 0 →
      ∑ v ∈ Finset.Icc L U, (v.gcd n : ℝ) / v ≤ (C : ℝ) * n.divisors.card) →
    (∀ (A q N : ℕ), 0 < q → ∀ u : ℤ,
      (∀ z ∈ (Finset.Icc 1 (4*A*q)).filter (fun z : ℕ => (z : ℤ) ≡ u [ZMOD (q : ℤ)]),
        z.divisors.card ≤ N) →
      (((Finset.Icc 1 A) ×ˢ (Finset.Icc q (4*q))).filter
        (fun an => ((an.1 * an.2 : ℕ) : ℤ) ≡ u [ZMOD (q : ℤ)])).card ≤ (4*A+1)*N) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      |D.E_l0 q| ≤ C * (q : ℝ) ^ ((1 - D.γ) + 1 / 2 + 3 * D.γ + ε)
  typeI_interval_bound : major_arc_transfer D X.S X.fK →
    (∀ᶠ q : ℕ in oddPrimeFilter, ∀ U t : ℝ, 1 ≤ U → U < 4 * (q : ℝ) / 5 →
      X.S.JD q U t = additiveSeries q (X.S.fJD X.fK q U) t) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      |D.typeI_err q| ≤ C * (q : ℝ) ^ (1 - D.γI + ε) *
        ((q : ℝ) ^ D.γI + (q : ℝ) * Real.log q)
  cusp_blocks :
    ∀ α : ℝ, uniformPowerBound D.Block D.admissible D.blockCuspNorm α →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
        |D.E_cusp q| ≤ C * (q : ℝ) ^ ((1 - D.γ) + 1 / 2 + (7 / 2) * D.γ + α + ε)
  fd_norm_match :
    ∀ᶠ q : ℕ in oddPrimeFilter, D.FD_normSq q = X.E.FnormSq q (D.stripCutoff q)
  fd_compact_lower :
    LogCutoffSample D X.E → D.weightsNonzero →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : ℕ in oddPrimeFilter, c ≤ X.E.FnormSq q (D.stripCutoff q)
  alias_aggregate : continuous_projection_and_fourier D X.E →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      |D.contNonzero q| ≤ C * (q : ℝ) ^ (-(1 + D.γ) / 2 + 2 * D.γ + ε) * D.familyNorm q
  noncuspidal_mass :
    continuous_projection_and_fourier D X.E →
      littleOOnOddPrimes (fun q => D.fullMassSq q - D.cuspMassSq q) (fun _ => 1)
  dyad_scales :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      ∀ d : D.Dyad q, D.admissibleDyad q d → c ≤ D.dyadScale q d ∧ D.dyadScale q d ≤ C * (q : ℝ)^D.γ
  spectral_split : old_and_sparse_whittaker D X.E →
    (∀ᶠ q : ℕ in oddPrimeFilter, ∀ d : D.Dyad q, D.admissibleDyad q d →
      |D.shortArcDisc q d| ≤ |D.shortArcNewMaass q d| + |D.shortArcRest q d|) ∧
    (∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      ∀ d : D.Dyad q, D.admissibleDyad q d → |D.shortArcRest q d| ≤ C * (q : ℝ)^(-a))
  sparse_holder : old_and_sparse_whittaker D X.E →
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      ∀ d : D.Dyad q, D.admissibleDyad q d →
        |D.shortArcNewMaass q d| ≤ C * (q : ℝ)^(-1/2+ε) *
          (D.dyadScale q d)^(9/4 : ℝ) * |D.newSparseEighth q d|^(1/8 : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      ∀ d : D.Dyad q, D.admissibleDyad q d →
        |D.shortArcSum q d| ≤ |D.shortArcBase q d| +
          C * ((D.dyadScale q d)^2 / (Real.log q)^2) * |D.shortArcDisc q d|)
  variance : variance_rows D X.V
  band_aggregation :
    ∃ (dyads : (q : ℕ) → Finset (D.Dyad q)) (C : ℝ), 0 < C ∧
      (∀ᶠ q : ℕ in oddPrimeFilter, (dyads q).card ≤ C * Real.log q ∧
        (1 / 6 < D.γ → (dyads q).Nonempty) ∧
        ∀ d ∈ dyads q, D.admissibleDyad q d ∧ 0 < D.dyadScale q d) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ q : ℕ in oddPrimeFilter,
        |D.beyondBandSum q| ≤
          C * (∑ d ∈ dyads q, (|scaleSemiprime q| / Real.log q) *
            Real.sqrt (|D.shortArcSum q d| / ((D.dyadScale q d)^2 / (Real.log q)^3))) +
          η * |scaleSemiprime q|
  dyadic_sector_tail : paired_progression X.S →
    (∀ U : ℝ, 1 ≤ U → ∀ η : ℝ, 0 < η → pair_test_profile X.S U η) → cusp_envelope X.S →
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ Y : ℕ, 4 ≤ Y → ∀ η : ℝ, 0 < η →
      ∀ᶠ q : ℕ in oddPrimeFilter, 1 < q ∧ Y ≤ D.roughCutoff q ∧
      ∃ n : ℕ, ∃ E : ℝ,
        |Finite.roughHighSectorSum (D.window q) Y (D.roughCutoff q)
          (fun t => D.component (D.kernel q t))| ≤
          Real.sqrt (q : ℝ) * (C₀ * ((q : ℝ) / Real.log q) *
            (∑ j ∈ Finset.range n, Real.log (2 * ((Y : ℝ) * (2 : ℝ) ^ j)) *
              ((Y : ℝ) * (2 : ℝ) ^ j)^(-1/8 : ℝ)) + E) ∧
        Real.sqrt (q : ℝ) * E ≤ η * scaleSemiprime q



theorem band_limit_from_parts (D : KernelData) (X : AnalyticData D) (h : analyticInputs D X) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U → ∀ η δ : ℝ, 0 < η → 0 < δ →
      ∀ᶠ q : ℕ in oddPrimeFilter,
        |D.bandSumK q| ≤ C * (U * (η + δ) + U⁻¹) * |scaleSemiprime q| := by
  obtain ⟨C, hC, hrest⟩ := h.rough_endpoint_control h.envelope h.counts
  refine ⟨C+1, by positivity, ?_⟩
  intro U hU η δ hη hδ
  let z := U * (η + δ) + U⁻¹
  have hU' : 0 < U := zero_lt_one.trans_le hU
  have hz : 0 < z := by dsimp [z]; positivity
  have hprofile := h.pairProfiles U hU η hη
  have hpair := h.smoothPairs U hU η hη hprofile
  filter_upwards [h.approximation U hU η δ hη hδ, hrest U hU η δ hη hδ,
    h.interior_cancellation U hU η δ hη hδ hprofile hpair z hz] with q hq hr hi
  change |X.patch q U η δ| + |X.smallTail q U| ≤ C * z * |scaleSemiprime q| at hr
  calc
    _ = |X.interior q U η δ + (X.patch q U η δ + X.smallTail q U)| := by rw [hq, add_assoc]
    _ ≤ |X.interior q U η δ| + (|X.patch q U η δ| + |X.smallTail q U|) :=
      (abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)
    _ ≤ _ := by
      change _ ≤ (C + 1) * z * |scaleSemiprime q|
      exact (add_le_add hi hr).trans_eq (by ring)

theorem short_arc_aggregate_finite (D : KernelData) (X : AnalyticData D) (A : analyticInputs D X)
    (h : uniformDyadLittleO D.Dyad D.admissibleDyad D.shortArcSum
      (fun q d => (D.dyadScale q d)^2 / (Real.log q)^3)) : BeyondOneSixth D := by
  obtain ⟨dyads, C, hC, hdyads, hcover⟩ := A.band_aggregation
  intro ε hε
  let t : ℝ := ε / (2 * C^2)
  have ht : 0 < t := by dsimp [t]; positivity
  filter_upwards [hdyads, hcover (ε / 2) (half_pos hε), h (t^2) (by positivity),
    eventually_log_one] with q hq hband he hl
  let L := Real.log (q : ℝ)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hl
  let S := |scaleSemiprime q|
  have hs : 0 ≤ S := abs_nonneg _
  have hterm (d : D.Dyad q) (hd : d ∈ dyads q) :
      (S / L) * Real.sqrt (|D.shortArcSum q d| / ((D.dyadScale q d)^2 / L^3)) ≤
        (S / L) * t := by
    obtain ⟨hadm, hR⟩ := hq.2.2 d hd
    let z := (D.dyadScale q d)^2 / L^3
    have hz : 0 < z := by dsimp [z]; positivity
    have he' : |D.shortArcSum q d| ≤ t^2 * z := by
      have hen := he d hadm
      change |D.shortArcSum q d| ≤ t^2 * |z| at hen
      simpa only [abs_of_pos hz] using hen
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hs hL.le)
    have hr : |D.shortArcSum q d| / z ≤ t^2 := (div_le_iff₀ hz).2 he'
    exact (Real.sqrt_le_sqrt hr).trans_eq (Real.sqrt_sq ht.le)
  have hcard : ((dyads q).card : ℝ) ≤ C * L := hq.1
  have hsum : (∑ d ∈ dyads q, (S / L) *
      Real.sqrt (|D.shortArcSum q d| / ((D.dyadScale q d)^2 / L^3))) ≤ C * S * t := by
    calc
      _ ≤ ∑ _d ∈ dyads q, (S / L) * t := Finset.sum_le_sum hterm
      _ = ((dyads q).card : ℝ) * ((S / L) * t) := by simp
      _ ≤ (C * L) * ((S / L) * t) := mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (div_nonneg hs hL.le) ht.le)
      _ = C * S * t := by field_simp [hL.ne']
  calc
    |D.beyondBandSum q| ≤ _ := hband
    _ ≤ C * (C * S * t) + ε / 2 * S := add_le_add
      (mul_le_mul_of_nonneg_left hsum hC.le) le_rfl
    _ = ε * S := by
      dsimp [t]
      field_simp [hC.ne']
      norm_num

theorem family_lower_from_cusp_bump (D : KernelData) (E : EisensteinData D)
    (h : cusp_test_lower_bound D E) : FamilyProjectionLower D := by
  intro hw
  obtain ⟨c, C, hc, hC, hf⟩ := h.2.2.2 hw
  refine ⟨c / C, div_pos hc hC, ?_⟩
  filter_upwards [h.1, hf, eventually_base_one] with q hp hq hbase
  obtain ⟨hpair, hn, hb, hbup, _⟩ := hq
  refine ⟨hp, ?_⟩
  let x : ℝ := q
  have hx : 0 < x := by linarith
  have hpos : 0 < C * x ^ (-D.γ / 2) := by positivity
  have hnonneg : 0 ≤ D.familyNorm q := D.projNorm_nonneg q 0 _ _
  have hg : c * x ^ (-D.γ) ≤ (C * x ^ (-D.γ / 2)) * D.familyNorm q :=
    hpair.trans (hn.trans (mul_le_mul_of_nonneg_right hbup hnonneg))
  have hr : (c / C * x ^ (-D.γ / 2)) * (C * x ^ (-D.γ / 2)) =
      c * x ^ (-D.γ) := by
    have hpow : x ^ (-D.γ / 2) * x ^ (-D.γ / 2) = x ^ (-D.γ) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    calc
      _ = c * (x ^ (-D.γ / 2) * x ^ (-D.γ / 2)) := by field_simp
      _ = _ := congrArg (c * ·) hpow
  apply (le_of_mul_le_mul_right _ hpos)
  rw [hr, mul_comm (D.familyNorm q)]
  exact hg

theorem fourth_mass_from_trace (D : KernelData) (E : EisensteinData D)
    (h : hecke_fourth_mass D E) :
    littleOOnOddPrimes (fun q => D.fullMassSq q - (D.FD_normSq q)^2) (fun _ => 1) := by
  intro ε hε
  filter_upwards [h.1, h.2 ε hε] with q hq hw
  simpa only [hq] using hw

theorem dyadic_tail_to_signed_sectors (D : KernelData) (X : AnalyticData D)
    (A : analyticInputs D X) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 4 ≤ Y → ∀ η : ℝ, 0 < η →
      ∀ᶠ q : ℕ in oddPrimeFilter,
        |D.fullMoebius q -
          ∑ s ∈ Finite.smoothSquarefreeDivisors Y, D.twistedRough s q| ≤
          (C * (1 + Real.log (Y : ℝ)) * (Y : ℝ) ^ (-1 / 8 : ℝ) + η) *
            |scaleSemiprime q| := by
  obtain ⟨C₀, hC₀, htail⟩ := A.dyadic_sector_tail A.paired A.pairProfiles A.envelope
  obtain ⟨C, hC, hscaled⟩ := Exponents.rough_sector_tail_from_dyadic C₀ hC₀
  refine ⟨C, hC, ?_⟩
  intro Y hY η hη
  filter_upwards [htail Y hY η hη] with q hq
  obtain ⟨hp, hYP, n, E, hn, hE⟩ := hq
  have hP := hscaled (D.window q) q Y (D.roughCutoff q) n
    (fun t => D.component (D.kernel q t)) E η hp (by omega) hYP hn hE
  change |D.fullMoebius q - ∑ s ∈ Finite.smoothSquarefreeDivisors Y, D.twistedRough s q| ≤ _ at hP
  have hpositive : 0 ≤ scaleSemiprime q := by
    unfold scaleSemiprime
    have hb : 1 < (q : ℝ) := by exact_mod_cast hp
    exact div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.log_pos hb).le
  simpa only [abs_of_nonneg hpositive] using hP

end FareyGoldbach.HorocycleSemiprimeSpectrum.Analysis

namespace FareyGoldbach.HorocycleSemiprimeSpectrum

theorem analytic_bridge (D : KernelData) (X : Analysis.AnalyticData D)
    (F : FiniteSpec D) (h : Analysis.analyticInputs D X) : UnconditionalAnalyticSpec D where
  indices := h.indices
  semiprime_count := by
    have hc := h.counts.2.1
    rw [h.band_match.1, h.band_match.2.1, h.band_match.2.2] at hc
    simpa [SemiprimeCount, mul_div_assoc] using hc
  semiprime_limit_bound := Analysis.band_limit_from_parts D X h
  major_arc_strip_band := Analysis.band_stripping_at_fixed_cutoff D X.S X.fK
    h.stripping h.kernel_match.1 h.kernel_match.2
  rough_band_sieve := h.rough_sieve h.lattice h.progressions h.envelope
  rough_band_rows := h.rough_rows
  continuous_and_zero_and_typeI := by
    refine ⟨?_, h.zero_recombine h.poisson
      (Analysis.poisson_square_from_expansion D X.S X.P h.poisson) Finite.ramanujan_divisibility
      Finite.ramanujan_harmonic Finite.centered_residue_fibres_signed,
      h.typeI_interval_bound h.stripping
        (Analysis.stripped_fourier_on_range D X.S X.fK h.stripping)⟩
    have hraw := h.continuous_recombine h.poisson
      (Analysis.poisson_sumII_sq_le D X.S X.P h.poisson) h.separation
      (Analysis.poisson_truncated_eq_signed_sum D X.P h.poisson.2.1)
      (Analysis.conductor_box_bound X.H h.harmonic)
    intro ε hε
    obtain ⟨C, hC, hq⟩ := hraw ε hε
    have he : (1 - D.γ) + 1 / 2 + (7 / 2) * D.γ + ε =
        2 * (5 / 4 + (3 / 4) * D.γ) - (1 - D.γ) + ε := by
      calc
        _ = 2 * (((1 - D.γ) + (3 / 2 + (5 / 2) * D.γ)) / 2) - (1 - D.γ) + ε := by ring
        _ = _ := congrArg (fun x => 2 * x - (1 - D.γ) + ε) F.2.1
    rw [he] at hq
    exact ⟨C, hC, hq⟩
  cusp_block_aggregation := h.cusp_blocks
  projNorm_nonneg := D.projNorm_nonneg
  projNorm_mono_order := D.projNorm_mono_order
  eisenstein_projection_and_traces := by
    refine ⟨h.projection.2.2.2.2, Analysis.family_lower_from_cusp_bump D X.E h.cuspTest, ?_,
      h.cuspTest.1, h.alias_aggregate h.projection, ?_⟩
    · intro hw
      obtain ⟨c, hc, hlow⟩ := h.fd_compact_lower
        (Analysis.eisenstein_sample_at_log_cutoff D X.S X.E h.rayTrace h.kernel_match.2) hw
      refine ⟨c, hc, ?_⟩
      filter_upwards [hlow, h.fd_norm_match]
        with q hq he
      simpa only [he] using hq
    · intro ε hε
      obtain ⟨C, hC, hq⟩ := h.oldWhittaker.1 ε hε
      exact ⟨C, hC, hq.mono fun q hq => by
        have hn : 0 ≤ (q : ℝ) ^ (-3 / 8 + 15 / 8 * D.γ + ε) :=
          Real.rpow_nonneg (by positivity) _
        rw [abs_of_nonneg hn] at hq
        exact hq⟩
  cusp_mass_decomposition :=
    ⟨Analysis.fourth_mass_from_trace D X.E h.fourthMass, h.noncuspidal_mass h.projection⟩
  dyad_scale_range := h.dyad_scales
  short_arc_spectral_split := h.spectral_split h.oldWhittaker
  sparse_holder_to_new_maass := h.sparse_holder h.oldWhittaker
  diagonal_haar_small := h.variance.2
  variance_to_short_arc_sum := Analysis.variance_rows_bound D X.V h.variance
  short_arc_sum_to_beyond_band := Analysis.short_arc_aggregate_finite D X h
  rough_sector_tail := Analysis.dyadic_tail_to_signed_sectors D X h

def RouteO22Assembly (D : KernelData) : Prop :=
  ∀ X : Analysis.AnalyticData D, Analysis.analyticInputs D X →
    IndexCoverage D ∧ Theorem1 D ∧ Theorem2 D ∧ Theorem3 D ∧ Theorem4 D ∧
    (D.weightsNonzero → ∀ᶠ q : ℕ in oddPrimeFilter, 0 < D.FD_normSq q ∧ 0 < D.cuspMassSq q) ∧
    (JointCuspBudgetSpec D → EnhancedTypeII D) ∧
    ((SparseNewEighthSpec D ∨ PrimeShortArcVarianceSpec D) → BeyondOneSixth D) ∧
    (TwistedRoughCancellationSpec D → FullMoebius D) ∧
    (D.weightsNonzero → ∀ᶠ q : ℕ in oddPrimeFilter,
      X.E.projectedCoordinates q (D.primeFamily q).1 (D.primeFamily q).2 ≠ 0)

theorem routeO22_assembly (D : KernelData) : RouteO22Assembly D := by
  intro X h
  have F := finiteSpec_holds D
  have A := analytic_bridge D X F h
  have H₄ := theorem4_assembly D A
  exact ⟨A.indices, theorem1_assembly D A, theorem2_assembly D A, theorem3_assembly D F A, H₄,
    unconditional_outputs_nonzero D H₄, enhancedTypeII_assembly D A, beyondOneSixth_assembly D A,
    fullMoebius_assembly D A,
    Analysis.projection_coordinates_nonzero D X.E h.projection A.eisenstein_projection_and_traces.2.1⟩

end FareyGoldbach.HorocycleSemiprimeSpectrum

