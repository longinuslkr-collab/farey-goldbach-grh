module

public import Mathlib
public import FareyGoldbach.DirichletRatios

/-! # Paper 17 finite certificates and conditional assemblies

The finite calculations of Appendix A are formalized below. The analytic
estimates are supplied as explicit hypotheses. The assembly theorems state
the separate estimate budgets that they consume.
-/

@[expose] public section

open scoped BigOperators Matrix
noncomputable section

namespace FareyGoldbach.HorocycleMoebiusBalanced.Matrices

abbrev Mat₂ (K : Type*) := Matrix (Fin 2) (Fin 2) K
def g {K : Type*} [Field K] (M t : K) : Mat₂ K := !![M⁻¹, 0; t * M⁻¹, M]
def diag {K : Type*} [Field K] (u : K) : Mat₂ K := !![u⁻¹, 0; 0, u]
def lower (K : Type*) [Ring K] : Mat₂ K := !![1, 0; 1, 1]
def GammaUpper (N : ℕ) (A : Mat₂ ℤ) : Prop :=
  A.det = 1 ∧ (N : ℤ) ∣ A 0 1

def ConjGSpec : Prop :=
  ∀ (K : Type) [Field K] (M u t : K), M ≠ 0 → u ≠ 0 →
    diag u * g M t * diag (u⁻¹) = g M (u^2 * t)

theorem conj_g : ConjGSpec := by
  intro K _ M u t _ hu
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g, diag, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp

def ConjRealSpec : Prop :=
  ∀ (q p : ℕ) (t : ℤ), 0 < q → 0 < p →
    diag (Real.sqrt p) * g (Real.sqrt q) (t : ℝ) *
      diag ((Real.sqrt p)⁻¹) = g (Real.sqrt q) ((p : ℝ) * (t : ℝ))

theorem conj_real : ConjRealSpec := by
  intro q p t hq hp
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hp' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  simpa [Real.sq_sqrt (le_of_lt hp')] using
    conj_g ℝ (Real.sqrt q) (Real.sqrt p) (t : ℝ)
      (ne_of_gt (Real.sqrt_pos.2 hq')) (ne_of_gt (Real.sqrt_pos.2 hp'))

def LowerSpec : Prop :=
  (∀ N, GammaUpper N (lower ℤ)) ∧
  ∀ (K : Type) [Field K] (M t : K), M ≠ 0 →
    g M (t + M^2) = g M t * lower K

theorem lower_unipotent_mem_GammaUpper (N : ℕ) : GammaUpper N (lower ℤ) := by
  simp [GammaUpper, lower, Matrix.det_fin_two]

theorem lower_period : LowerSpec := by
  refine ⟨lower_unipotent_mem_GammaUpper, ?_⟩
  intro K _ M t hM
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g, lower, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

def integralMatrix (A : Mat₂ ℚ) : Prop :=
  ∃ B : Mat₂ ℤ, A = B.map (Int.castRingHom ℚ)

def conjRat (p : ℕ) (A : Mat₂ ℤ) : Mat₂ ℚ :=
  !![(A 0 0 : ℚ), (A 0 1 : ℚ) / p; (p : ℚ) * (A 1 0 : ℚ), (A 1 1 : ℚ)]

private theorem conjRat_integral_iff (p : ℕ) (hp : p ≠ 0) (A : Mat₂ ℤ) :
    integralMatrix (conjRat p A) ↔ (p : ℤ) ∣ A 0 1 := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  constructor
  · rintro ⟨B, hB⟩
    have he := congrArg (fun C : Mat₂ ℚ => C 0 1) hB
    change (A 0 1 : ℚ) / p = (B 0 1 : ℚ) at he
    refine ⟨B 0 1, ?_⟩
    have hq := (div_eq_iff hp').mp he
    exact_mod_cast hq.trans (mul_comm _ _)
  · rintro ⟨k, hk⟩
    refine ⟨!![A 0 0, k; (p : ℤ) * A 1 0, A 1 1], ?_⟩
    have hq : (A 0 1 : ℚ) = (p : ℚ) * (k : ℚ) := by exact_mod_cast hk
    ext i j
    fin_cases i <;> fin_cases j <;> simp [conjRat, hq, hp', mul_div_cancel_left₀]

def HeckeCoverSpec : Prop :=
  ∀ (p r : ℕ) (A : Mat₂ ℤ), Nat.Prime p → Nat.Prime r → p ≠ r → A.det = 1 →
    ((integralMatrix (conjRat p A) ∧ integralMatrix (conjRat r A)) ↔
      GammaUpper (p*r) A)

theorem hecke_cover : HeckeCoverSpec := by
  intro p r A hp hr hpr hdet
  rw [conjRat_integral_iff p hp.ne_zero, conjRat_integral_iff r hr.ne_zero, GammaUpper]
  simp only [hdet, eq_self, true_and, Nat.cast_mul]
  have hc : IsCoprime (p : ℤ) (r : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using (Nat.coprime_primes hp hr).2 hpr)
  exact ⟨fun h => hc.mul_dvd h.1 h.2, fun h => ⟨dvd_trans (dvd_mul_right _ _) h,
    dvd_trans (dvd_mul_left _ _) h⟩⟩

def HeckeIntersectionSpec : Prop :=
  ∀ (p r : ℕ) (B : Mat₂ ℤ), Nat.Prime p → Nat.Prime r → p ≠ r → B.det = 1 →
    ((∃ A : Mat₂ ℤ, GammaUpper (p*r) A ∧ conjRat p A = B.map (Int.castRingHom ℚ)) ↔
      (r : ℤ) ∣ B 0 1 ∧ (p : ℤ) ∣ B 1 0)

theorem hecke_intersection : HeckeIntersectionSpec := by
  intro p r B hp _ _ hdet
  have hpn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpi : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  constructor
  · rintro ⟨A, ⟨_, hdiv⟩, hA⟩
    have hup := congrArg (fun C : Mat₂ ℚ => C 0 1) hA
    have hlo := congrArg (fun C : Mat₂ ℚ => C 1 0) hA
    change (A 0 1 : ℚ) / p = (B 0 1 : ℚ) at hup
    change (p : ℚ) * (A 1 0 : ℚ) = (B 1 0 : ℚ) at hlo
    have hu : A 0 1 = B 0 1 * (p : ℤ) := by exact_mod_cast (div_eq_iff hpn).mp hup
    have hl : (p : ℤ) * A 1 0 = B 1 0 := by exact_mod_cast hlo
    obtain ⟨k, hk⟩ := hdiv
    push_cast at hk
    refine ⟨⟨k, ?_⟩, ⟨A 1 0, hl.symm⟩⟩
    have hh : (p : ℤ) * B 0 1 = (p : ℤ) * ((r : ℤ) * k) := by
      calc
        (p : ℤ) * B 0 1 = A 0 1 := by rw [hu, mul_comm]
        _ = (p : ℤ) * ((r : ℤ) * k) := hk.trans (mul_assoc _ _ _)
    exact mul_left_cancel₀ hpi hh
  · rintro ⟨⟨k, hk⟩, ⟨z, hz⟩⟩
    let A : Mat₂ ℤ := !![B 0 0, (p : ℤ) * B 0 1; z, B 1 1]
    refine ⟨A, ⟨?_, ?_⟩, ?_⟩
    · rw [← hdet, Matrix.det_fin_two, Matrix.det_fin_two]
      change B 0 0 * B 1 1 - (p : ℤ) * B 0 1 * z =
        B 0 0 * B 1 1 - B 0 1 * B 1 0
      rw [hz]
      ring
    · refine ⟨k, ?_⟩
      change (p : ℤ) * B 0 1 = ((p * r : ℕ) : ℤ) * k
      rw [hk, Nat.cast_mul, mul_assoc]
    · have hz' : (B 1 0 : ℚ) = (p : ℚ) * (z : ℚ) := by exact_mod_cast hz
      ext i j
      fin_cases i <;> fin_cases j <;> simp [conjRat, A, hz', hpn, mul_div_cancel_left₀]

def upper (t : ℝ) : Mat₂ ℝ := !![1, t; 0, 1]

def aDiag (x : ℝ) : Mat₂ ℝ :=
  !![Real.sqrt x, 0; 0, (Real.sqrt x)⁻¹]

def ProgressionRebaseSpec : Prop :=
  ∀ (q b J j : ℕ) (t : ℝ), 0 < q → 0 < b → 0 < J → j < J →
    aDiag b * aDiag J * upper ((j : ℝ) / J) *
        (aDiag ((q : ℝ) / ((b : ℝ) * J)) * upper t) =
      aDiag q * upper (t + (b : ℝ) * j / q)

private theorem aDiag_mul (x y : ℝ) (hx : 0 ≤ x) :
    aDiag x * aDiag y = aDiag (x * y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aDiag, Matrix.mul_apply, Fin.sum_univ_two, Real.sqrt_mul hx, mul_comm]

private theorem upper_add (x y : ℝ) :
    upper x * upper y = upper (x+y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem upper_mul_aDiag (x y : ℝ) (hy : 0 < y) :
    upper x * aDiag y = aDiag y * upper (x/y) := by
  have hs : Real.sqrt y ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hy)
  have hsq : (Real.sqrt y)^2 = y := Real.sq_sqrt hy.le
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, aDiag, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  rw [hsq]

theorem progression_rebase : ProgressionRebaseSpec := by
  intro q b J j t hq hb hJ _
  have qb : 0 < (q : ℝ) := by exact_mod_cast hq
  have bb : 0 < (b : ℝ) := by exact_mod_cast hb
  have jb : 0 < (J : ℝ) := by exact_mod_cast hJ
  let s : ℝ := (b : ℝ) * J
  let w : ℝ := (q : ℝ) / s
  have hs : 0 < s := mul_pos bb jb
  have hw : 0 < w := div_pos qb hs
  have hsw : s*w = (q : ℝ) := by unfold w; field_simp
  change aDiag (b : ℝ) * aDiag (J : ℝ) * upper ((j : ℝ) / (J : ℝ)) *
    (aDiag w * upper t) = aDiag (q : ℝ) * upper (t + (b : ℝ) * (j : ℝ) / (q : ℝ))
  rw [aDiag_mul _ _ bb.le]
  change aDiag s * upper ((j : ℝ) / (J : ℝ)) * (aDiag w * upper t) = _
  rw [mul_assoc (aDiag s), ← mul_assoc (upper _), upper_mul_aDiag _ _ hw,
    mul_assoc (aDiag w), upper_add, ← mul_assoc (aDiag s), aDiag_mul _ _ hs.le, hsw]
  congr 2
  unfold w s
  field_simp
  ring

/-- The stride in a nonempty moving progression is the product of the twist and step. -/
theorem progression_rebase_stride (q h ell J j : ℕ) (t₀ : ℝ)
    (hh : 0 < h) (hEll : 0 < ell) (hJ : 1 ≤ J) (hJq : J ≤ q) (hj : j < J) :
    let b := h * ell
    aDiag b * aDiag J * upper ((j : ℝ) / J) *
        (aDiag ((q : ℝ) / ((b : ℝ) * J)) * upper t₀) =
      aDiag q * upper (t₀ + (b : ℝ) * j / q) :=
  progression_rebase q (h * ell) J j t₀ (by omega) (Nat.mul_pos hh hEll) hJ hj

/-- A progression of length zero has an empty index set. -/
theorem progression_empty {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∑ j ∈ Finset.range 0, f j = 0 := by
  simp

def ReflectionSpec : Prop :=
  ∀ (K : Type) [Field K] (M t : K), M ≠ 0 →
    let R : Mat₂ K := !![1, 0; 0, -1]
    R * g M t * R = g M (-t)

theorem reflect_kernel : ReflectionSpec := by
  intro K _ M t _
  dsimp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]

open Matrix.SpecialLinearGroup
open scoped LinearAlgebra.Projectivization

abbrev SL₂ (R : Type*) [CommRing R] := Matrix.SpecialLinearGroup (Fin 2) R

def reducePair (p r : ℕ) : SL₂ ℤ →* SL₂ (ZMod p) × SL₂ (ZMod r) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p))).prod
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod r)))

private theorem simultaneous_cast {p r : ℕ} (h : p.Coprime r) (x : ZMod p) (y : ZMod r) :
    ∃ z : ℤ, ((z : ZMod p) = x) ∧ ((z : ZMod r) = y) := by
  let e := ZMod.chineseRemainder h
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (e.symm (x,y))
  have he : e (z : ZMod (p*r)) = (x,y) := by rw [hz, e.apply_symm_apply]
  rw [map_intCast] at he
  have hh : ((z : ZMod p), (z : ZMod r)) = (x,y) := he
  exact ⟨z, congrArg Prod.fst hh, congrArg Prod.snd hh⟩

private theorem map_transvection {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {i j : Fin 2} (h : i ≠ j) (a : R) :
    Matrix.SpecialLinearGroup.map f (transvection h a) = transvection h (f a) := by
  apply Subtype.ext
  ext I J
  simp only [Matrix.SpecialLinearGroup.map_apply_coe,
    transvection_coe, Matrix.map_apply, Matrix.add_apply, map_add]
  congr 1
  · simp [Matrix.one_apply]
  · simp only [Matrix.single_apply]
    split <;> simp

/-- Chinese remaindering on coefficients of elementary transvections lifts both reductions. -/
theorem reducePair_surjective {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) :
    Function.Surjective (reducePair p r) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact r.Prime := ⟨hr⟩
  have hcop := (Nat.coprime_primes hp hr).2 hpr
  let f := reducePair p r
  have left (A : SL₂ (ZMod p)) : (A, (1 : SL₂ (ZMod r))) ∈ f.range := by
    apply Matrix.SL2.transvection_induction (fun B : SL₂ (ZMod p) => (B, (1 : SL₂ (ZMod r))) ∈ f.range) _ _ A
    · intro i j hij x
      obtain ⟨z, hz, hz'⟩ := simultaneous_cast hcop x 0
      refine ⟨transvection hij z, ?_⟩
      change (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (transvection hij z),
        Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod r)) (transvection hij z)) = _
      simp [map_transvection, hz, hz']
    · intro A B ha hb
      simpa using f.range.mul_mem ha hb
  have right (B : SL₂ (ZMod r)) : ((1 : SL₂ (ZMod p)), B) ∈ f.range := by
    apply Matrix.SL2.transvection_induction (fun A : SL₂ (ZMod r) => ((1 : SL₂ (ZMod p)), A) ∈ f.range) _ _ B
    · intro i j hij x
      obtain ⟨z, hz, hz'⟩ := simultaneous_cast hcop 0 x
      refine ⟨transvection hij z, ?_⟩
      change (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (transvection hij z),
        Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod r)) (transvection hij z)) = _
      simp [map_transvection, hz, hz']
    · intro A B ha hb
      simpa using f.range.mul_mem ha hb
  rintro ⟨A,B⟩
  have h := f.range.mul_mem (left A) (right B)
  simpa using h

private theorem axis_ne_zero (K : Type*) [Field K] (i : Fin 2) :
    (Pi.single i (1 : K) : Fin 2 → K) ≠ 0 := by
  intro h
  have he := congrFun h i
  simp at he

private def axisPoint (K : Type*) [Field K] (i : Fin 2) : ℙ K (Fin 2 → K) :=
  Projectivization.mk K _ (axis_ne_zero K i)

private theorem mem_axis_stabilizer {K : Type*} [Field K] (A : SL₂ K) (i j : Fin 2)
    (hij : i ≠ j) :
    A ∈ MulAction.stabilizer (SL₂ K) (axisPoint K i) ↔ (A : Mat₂ K) j i = 0 := by
  rw [MulAction.mem_stabilizer_iff]
  unfold axisPoint
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  simp only [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec_single_one]
  constructor
  · rintro ⟨c, hc⟩
    have he := congrFun hc j
    simpa [Matrix.col_apply, Pi.smul_apply, Pi.single_eq_of_ne hij.symm] using he.symm
  · intro h
    refine ⟨(A : Mat₂ K) i i, ?_⟩
    funext k
    by_cases hk : k = i
    · subst k
      simp [Matrix.col_apply, Pi.smul_apply]
    · have hk' : k = j := by fin_cases i <;> fin_cases j <;> fin_cases k <;> tauto
      subst k
      simp [Matrix.col_apply, Pi.smul_apply, Pi.single_eq_of_ne hij.symm, h]

private theorem axis_index (p : ℕ) [Fact p.Prime] (i : Fin 2) :
    (MulAction.stabilizer (SL₂ (ZMod p)) (axisPoint (ZMod p) i)).index = p+1 := by
  rw [MulAction.index_stabilizer_of_transitive,
    Projectivization.card_of_finrank_two (ZMod p) (Fin 2 → ZMod p) (by simp)]
  simp [Nat.card_eq_fintype_card, ZMod.card]

def CoverDegreeSpec : Prop :=
  ∀ (p r : ℕ) (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)),
    Nat.Prime p → Nat.Prime r → p ≠ r →
    (∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ, A ∈ H ↔
      (p : ℤ) ∣ (A : Mat₂ ℤ) 1 0 ∧ (r : ℤ) ∣ (A : Mat₂ ℤ) 0 1) →
    H.index = (p+1)*(r+1)

theorem cover_degree : CoverDegreeSpec := by
  intro p r H hp hr hpr hmem
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact r.Prime := ⟨hr⟩
  let Hp := MulAction.stabilizer (SL₂ (ZMod p)) (axisPoint (ZMod p) 0)
  let Hr := MulAction.stabilizer (SL₂ (ZMod r)) (axisPoint (ZMod r) 1)
  have he : H = (Hp.prod Hr).comap (reducePair p r) := by
    ext A
    rw [hmem A]
    change _ ↔
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) A ∈ Hp ∧
        Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod r)) A ∈ Hr
    rw [show Hp = _ from rfl, show Hr = _ from rfl,
      mem_axis_stabilizer _ 0 1 (by decide), mem_axis_stabilizer _ 1 0 (by decide)]
    change _ ↔ ((A : Mat₂ ℤ) 1 0 : ZMod p) = 0 ∧ ((A : Mat₂ ℤ) 0 1 : ZMod r) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [he, Subgroup.index_comap_of_surjective _ (reducePair_surjective hp hr hpr), Subgroup.index_prod]
  exact congrArg₂ (· * ·) (axis_index p 0) (axis_index r 1)

end FareyGoldbach.HorocycleMoebiusBalanced.Matrices

open scoped BigOperators
open Finset
noncomputable section

namespace FareyGoldbach.HorocycleMoebiusBalanced.Sieve

def omega (P : Finset ℕ) (m : ℕ) : ℕ := (P.filter (fun p => p ∣ m)).card

def RamareSpec : Prop :=
  ∀ (P : Finset ℕ) (p m : ℕ),
    (∀ r ∈ P, Nat.Prime r) → p ∈ P → 0 < m → ¬ p ∣ m →
    omega P (p*m) = 1 + omega P m ∧
    (ArithmeticFunction.moebius (p*m) : ℚ) / (omega P (p*m) : ℚ) =
      -(ArithmeticFunction.moebius m : ℚ) / (1 + (omega P m : ℚ))

private theorem omega_mul_prime (P : Finset ℕ) {p m : ℕ}
    (hPrime : ∀ r ∈ P, Nat.Prime r) (hp : p ∈ P) (hpm : ¬ p ∣ m) :
    omega P (p * m) = 1 + omega P m := by
  have hpp : p.Prime := hPrime p hp
  have heq :
      P.filter (fun r => r ∣ p*m) = insert p (P.filter (fun r => r ∣ m)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hr, hd⟩
      have hrp := hPrime r hr
      rcases hrp.dvd_mul.mp hd with h | h
      · exact Or.inl ((hpp.dvd_iff_eq hrp.ne_one).mp h).symm
      · exact Or.inr ⟨hr, h⟩
    · rintro (rfl | ⟨hr, h⟩)
      · exact ⟨hp, dvd_mul_right _ _⟩
      · exact ⟨hr, dvd_mul_of_dvd_right h p⟩
  have hmem : p ∉ P.filter (fun r => r ∣ m) := by simpa [hp] using hpm
  unfold omega
  rw [heq, Finset.card_insert_of_notMem hmem, Nat.add_comm]

theorem ramare_coeff : RamareSpec := by
  intro P p m hPrime hp _ hpm
  have hpp := hPrime p hp
  have hcard := omega_mul_prime P hPrime hp hpm
  refine ⟨hcard, ?_⟩
  rw [hcard, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (hpp.coprime_iff_not_dvd.mpr hpm), ArithmeticFunction.moebius_apply_prime hpp]
  simp

theorem ramare_multiplicative {R : Type*} [Field R]
    (f : ℕ → R) (hf : ∀ m n, Nat.Coprime m n → f (m*n) = f m * f n)
    (P : Finset ℕ) {p m : ℕ} (hPrime : ∀ r ∈ P, Nat.Prime r)
    (hp : p ∈ P) (hpm : ¬ p ∣ m) :
    f (p*m) / (omega P (p*m) : R) = f p * f m / (1 + (omega P m : R)) := by
  rw [omega_mul_prime P hPrime hp hpm, hf p m ((hPrime p hp).coprime_iff_not_dvd.mpr hpm)]
  norm_cast

def block (P : Finset ℕ) (e : ℕ) : Finset ℕ :=
  P.filter fun p => 2^e ≤ p ∧ p < 2^(e+1)

def OccupiedSpec : Prop :=
  ∀ (P : Finset ℕ) (m : ℕ),
    (∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p) → (∃ p ∈ P, p ∣ m) →
    ∃! e : ℕ, (∃ p ∈ block P e, p ∣ m) ∧
      ∀ r ∈ P, 2^(e+1) ≤ r → ¬ r ∣ m

theorem occupied_prime_block : OccupiedSpec := by
  intro P m hprime hm
  let S : Finset ℕ := P.filter fun p => p ∣ m
  have hS : S.Nonempty := by
    obtain ⟨p, hp, hd⟩ := hm
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hd⟩⟩
  let a := S.max' hS
  have ha : a ∈ S := Finset.max'_mem S hS
  have haP := Finset.mem_filter.mp ha
  have hpos : a ≠ 0 := (hprime a haP.1).1.ne_zero
  let e := Nat.log 2 a
  have hlow : 2^e ≤ a := Nat.pow_log_le_self 2 hpos
  have hhigh : a < 2^(e+1) := Nat.lt_pow_succ_log_self (by decide) a
  refine ⟨e, ⟨⟨a, Finset.mem_filter.mpr ⟨haP.1, hlow, hhigh⟩, haP.2⟩, ?_⟩, ?_⟩
  · intro r hr hrpow hrdiv
    have hra : r ≤ a := Finset.le_max' S r (Finset.mem_filter.mpr ⟨hr, hrdiv⟩)
    exact (not_lt_of_ge (hrpow.trans hra)) hhigh
  · intro e' he'
    obtain ⟨p, hpblock, hpd⟩ := he'.1
    have hp := Finset.mem_filter.mp hpblock
    have hpa : p ≤ a := Finset.le_max' S p (Finset.mem_filter.mpr ⟨hp.1, hpd⟩)
    have hout : a < 2^(e'+1) := lt_of_not_ge fun hae =>
      he'.2 a haP.1 hae haP.2
    apply le_antisymm
    · apply le_of_not_gt
      intro hlt
      have hpow : 2^(e+1) ≤ 2^e' := Nat.pow_le_pow_right (by decide) hlt
      exact (not_lt_of_ge (hpow.trans (hp.2.1.trans hpa))) hhigh
    · apply le_of_not_gt
      intro hlt
      have hpow : 2^(e'+1) ≤ 2^e := Nat.pow_le_pow_right (by decide) hlt
      exact (not_lt_of_ge (hpow.trans hlow)) hout

def UpperBlockSpec : Prop :=
  ∀ (P : Finset ℕ) (e p v w : ℕ),
    (∀ r ∈ P, Nat.Prime r) → p ∈ block P e →
    let high := ∏ r ∈ P.filter (fun r => 2^(e+1) ≤ r), r
    v ∣ high → w ∣ high →
    Nat.Coprime p (Nat.lcm v w) ∧ Nat.lcm p (Nat.lcm v w) = p * Nat.lcm v w

private theorem prime_coprime_prime_of_ne {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hne : p ≠ r) : p.Coprime r := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  exact hne ((hr.dvd_iff_eq hp.ne_one).mp h).symm

theorem upper_block_modulus : UpperBlockSpec := by
  intro P e p v w hprime hp high hv hw
  have hp' := Finset.mem_filter.mp hp
  have hph : p.Coprime high := by
    apply Nat.Coprime.prod_right
    intro r hr
    have hr' := Finset.mem_filter.mp hr
    exact prime_coprime_prime_of_ne (hprime p hp'.1) (hprime r hr'.1)
      (ne_of_lt (hp'.2.2.trans_le hr'.2))
  have hc := hph.of_dvd_right (Nat.lcm_dvd hv hw)
  exact ⟨hc, hc.lcm_eq_mul⟩

def PeriodClasses (a : ℕ → Finset ℕ) (s : Finset ℕ) (l : ℕ) : Finset ℕ :=
  (Finset.range l).filter fun x => ∀ p ∈ s, x % p ∈ a p

def CRTCountSpec : Prop :=
  ∀ (s : Finset ℕ) (a : ℕ → Finset ℕ) (k : ℕ),
    (∀ p ∈ s, Nat.Prime p ∧ a p ⊆ Finset.range p ∧ (a p).card = k) →
    (PeriodClasses a s (∏ p ∈ s, p)).card = k ^ s.card

private def splitPeriodClasses (a : ℕ → Finset ℕ) (s : Finset ℕ) {p l : ℕ}
    (hc : p.Coprime l) (hp : p ≠ 0) (hl : l ≠ 0)
    (hrng : a p ⊆ Finset.range p) (hdvd : ∀ r ∈ s, r ∣ l) :
    ↥(PeriodClasses a (insert p s) (p*l)) ≃ ↥(a p) × ↥(PeriodClasses a s l) where
  toFun x := (
    ⟨(x : ℕ) % p, (Finset.mem_filter.mp x.property).2 p (Finset.mem_insert_self p s)⟩,
    ⟨(x : ℕ) % l, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hl)), fun r hr => by
        rw [Nat.mod_mod_of_dvd _ (hdvd r hr)]
        exact (Finset.mem_filter.mp x.property).2 r (Finset.mem_insert_of_mem hr)⟩⟩)
  invFun br := by
    let x := Nat.chineseRemainder hc (br.1 : ℕ) (br.2 : ℕ)
    refine ⟨x, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.chineseRemainder_lt_mul hc _ _ hp hl), ?_⟩⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrs
    · rw [x.property.1, Nat.mod_eq_of_lt (Finset.mem_range.mp (hrng br.1.property))]
      exact br.1.property
    · rw [← Nat.mod_mod_of_dvd (x : ℕ) (hdvd r hrs), x.property.2,
        Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp br.2.property).1)]
      exact (Finset.mem_filter.mp br.2.property).2 r hrs
  left_inv x := by
    apply Subtype.ext
    let y := Nat.chineseRemainder hc ((x : ℕ)%p) ((x : ℕ)%l)
    change (y : ℕ) = (x : ℕ)
    have hcon := Nat.chineseRemainder_modEq_unique hc
      (Nat.mod_modEq (x : ℕ) p).symm (Nat.mod_modEq (x : ℕ) l).symm
    change (x : ℕ) % (p*l) = (y : ℕ) % (p*l) at hcon
    rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp x.property).1),
      Nat.mod_eq_of_lt (Nat.chineseRemainder_lt_mul hc _ _ hp hl), eq_comm] at hcon
  right_inv br := by
    apply Prod.ext
    · apply Subtype.ext
      let y := Nat.chineseRemainder hc (br.1 : ℕ) (br.2 : ℕ)
      change (y : ℕ) % p = (br.1 : ℕ)
      rw [y.property.1, Nat.mod_eq_of_lt (Finset.mem_range.mp (hrng br.1.property))]
    · apply Subtype.ext
      let y := Nat.chineseRemainder hc (br.1 : ℕ) (br.2 : ℕ)
      change (y : ℕ) % l = (br.2 : ℕ)
      rw [y.property.2,
        Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp br.2.property).1)]

theorem crt_forbidden_classes : CRTCountSpec := by
  intro s a k hs
  induction s using Finset.induction_on with
  | empty => simp [PeriodClasses]
  | @insert p s hp ih =>
    let l := ∏ r ∈ s, r
    have hpp := hs p (Finset.mem_insert_self p s)
    have hs' r (hr : r ∈ s) := hs r (Finset.mem_insert_of_mem hr)
    have hco : p.Coprime l := Nat.Coprime.prod_right fun r hr =>
      prime_coprime_prime_of_ne hpp.1 (hs' r hr).1 (fun h => hp (by simpa [h] using hr))
    have hl : l ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r hr => (hs' r hr).1.ne_zero
    have he := Fintype.card_congr (splitPeriodClasses a s hco hpp.1.ne_zero hl hpp.2.1
      (fun r hr => Finset.dvd_prod_of_mem id hr))
    simp only [Fintype.card_coe, Fintype.card_prod] at he
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, he, hpp.2.2, ih hs',
      pow_succ, Nat.mul_comm]

def SelbergFormSpec : Prop :=
  ∀ (P : Finset ℕ) (Q : ℕ) (g w : ℕ → ℚ) (lam : ℕ → ℚ),
    let V := (Finset.range (Q+1)).filter fun v => 0 < v ∧ v ∣ (∏ p ∈ P, p)
    ∀ (_hg : ∀ v ∈ V, g v ≠ 0) (_hw : ∀ u ∈ V, w u ≠ 0),
      (∀ v ∈ V, ∀ e ∈ V,
        g (Nat.lcm v e) =
          g v * g e * ∑ u ∈ V.filter (fun u => u ∣ Nat.gcd v e), (w u)⁻¹) →
      ∑ v ∈ V, ∑ e ∈ V, lam v * lam e * g (Nat.lcm v e) =
        ∑ u ∈ V, (∑ v ∈ V.filter (fun v => u ∣ v), g v * lam v)^2 / w u

private theorem square_gram {ι : Type*} (s : Finset ι) (r : ι → ι → Prop)
    [∀ u v, Decidable (r u v)] (a w : ι → ℚ) :
    (∑ v ∈ s, ∑ e ∈ s, a v * a e * ∑ u ∈ s.filter (fun u => r u v ∧ r u e), w u) =
      ∑ u ∈ s, (∑ v ∈ s.filter (r u), a v) ^ 2 * w u := by
  let B := fun u v => if r u v then a v else 0
  have hab (u v e : ι) :
      a v * a e * (if r u v ∧ r u e then w u else 0) = B u v * B u e * w u := by
    by_cases h1 : r u v <;> by_cases h2 : r u e <;> simp [B, h1, h2]
  calc
    _ = ∑ v ∈ s, ∑ e ∈ s, ∑ u ∈ s, B u v * B u e * w u := by
      simp only [Finset.sum_filter, Finset.mul_sum, hab]
    _ = ∑ v ∈ s, ∑ u ∈ s, ∑ e ∈ s, B u v * B u e * w u :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ u ∈ s, ∑ v ∈ s, ∑ e ∈ s, B u v * B u e * w u := Finset.sum_comm
    _ = ∑ u ∈ s, (∑ v ∈ s, B u v) ^ 2 * w u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      calc
        _ = (∑ v ∈ s, ∑ e ∈ s, B u v * B u e) * w u := by simp only [Finset.sum_mul]
        _ = _ := by
          rw [pow_two]
          apply congrArg (fun x : ℚ => x * w u)
          calc
            _ = ∑ v ∈ s, B u v * ∑ e ∈ s, B u e :=
              Finset.sum_congr rfl fun v _ => (Finset.mul_sum s (B u) (B u v)).symm
            _ = _ := (Finset.sum_mul _ _ _).symm
    _ = _ := by simp only [B, Finset.sum_filter]

theorem selberg_square_and_form : SelbergFormSpec := by
  intro P Q g w lam V _hg _hw h
  calc
    _ = ∑ v ∈ V, ∑ e ∈ V, (g v * lam v) * (g e * lam e) *
        ∑ u ∈ V.filter (fun u => u ∣ v ∧ u ∣ e), (w u)⁻¹ := by
      refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun e he => ?_
      simp only [h v hv e he, Nat.dvd_gcd_iff]
      ring
    _ = _ := by
      simpa only [div_eq_mul_inv] using square_gram V (fun u v => u ∣ v)
        (fun v => g v * lam v) (fun u => (w u)⁻¹)

private theorem scaled_divisor_sum {x u : ℕ} (hu : u ≠ 0) (hx : x ∣ u) (F : ℕ → ℝ) :
    ∑ v ∈ u.divisors.filter (fun v => x ∣ v), F v =
      ∑ d ∈ (u/x).divisors, F (x*d) := by
  have hx0 := ne_zero_of_dvd_ne_zero hu hx
  have hux0 : u/x ≠ 0 := by
    have := Nat.div_mul_cancel hx
    exact fun h => hu (by simp_all)
  symm
  refine Finset.sum_bij (fun d _ => x*d) ?_ ?_ ?_ ?_
  · intro d hd
    have hd' := Nat.mem_divisors.mp hd
    have h := (Nat.dvd_div_iff_mul_dvd hx).mp hd'.1
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨by simpa only [Nat.mul_comm] using h, hu⟩,
      dvd_mul_right _ _⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx0) hab
  · intro v hv
    have h := Finset.mem_filter.mp hv
    have hvd := (Nat.mem_divisors.mp h.1).1
    refine ⟨v/x, Nat.mem_divisors.mpr ⟨?_, hux0⟩, ?_⟩
    · apply (Nat.dvd_div_iff_mul_dvd hx).mpr
      rwa [Nat.mul_comm x (v/x), Nat.div_mul_cancel h.2]
    · rw [Nat.mul_comm, Nat.div_mul_cancel h.2]
  · intro _ _
    rfl

private theorem moebius_divisor_sum (u : ℕ) :
    ∑ d ∈ u.divisors, (ArithmeticFunction.moebius d : ℝ) =
      (if u = 1 then 1 else 0) := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f u)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] using h

private theorem moebius_between {x u : ℕ} (hu : u ≠ 0) (hx : x ∣ u) :
    ∑ v ∈ u.divisors.filter (fun v => x ∣ v), (ArithmeticFunction.moebius (u/v) : ℝ) =
      (if u = x then 1 else 0) := by
  rw [scaled_divisor_sum hu hx]
  simp_rw [← Nat.div_div_eq_div_mul]
  rw [Nat.sum_div_divisors (f := fun n => (ArithmeticFunction.moebius n : ℝ)), moebius_divisor_sum]
  have he : u/x = 1 ↔ u = x := by
    constructor
    · intro h
      have hh := Nat.div_mul_cancel hx
      simpa [h] using hh.symm
    · rintro rfl
      exact Nat.div_self (Nat.pos_of_ne_zero hu)
  simp [he]

def upperMobius (P : ℕ) (y : ℕ → ℝ) (v : ℕ) : ℝ :=
  ∑ u ∈ P.divisors, if v ∣ u then (ArithmeticFunction.moebius (u/v) : ℝ)*y u else 0

private theorem upperMobius_inv {P : ℕ} (hP : P ≠ 0) (y : ℕ → ℝ)
    {x : ℕ} (hx : x ∈ P.divisors) :
    ∑ v ∈ P.divisors.filter (fun v => x ∣ v), upperMobius P y v = y x := by
  classical
  unfold upperMobius
  simp only [Finset.sum_filter, Finset.ite_sum_zero, ← ite_and]
  rw [Finset.sum_comm]
  calc
    _ = ∑ u ∈ P.divisors, (if u = x then y u else 0) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have huP := (Nat.mem_divisors.mp hu).1
      have hu0 := ne_zero_of_dvd_ne_zero hP huP
      by_cases hxu : x ∣ u
      · rw [← Finset.sum_filter]
        have hh : P.divisors.filter (fun v => x ∣ v ∧ v ∣ u) =
            u.divisors.filter (fun v => x ∣ v) := by
          ext v
          constructor
          · intro h
            obtain ⟨_, hxv, hvu⟩ := Finset.mem_filter.mp h
            exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hvu, hu0⟩, hxv⟩
          · intro h
            obtain ⟨hvu, hxv⟩ := Finset.mem_filter.mp h
            have hd := Nat.dvd_of_mem_divisors hvu
            exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd.trans huP, hP⟩, hxv, hd⟩
        rw [hh, ← Finset.sum_mul, moebius_between hu0 hxu]
        split_ifs <;> simp
      · have hne : u ≠ x := fun h => hxu (h ▸ dvd_rfl)
        rw [ite_eq_right hne]
        exact Finset.sum_eq_zero fun v _ => ite_eq_right fun hv => hxu (hv.1.trans hv.2)
    _ = _ := by simp [hx]

def selbergMass (s : BoundingSieve) (Q : ℕ) : ℝ :=
  ∑ u ∈ s.prodPrimes.divisors.filter (· ≤ Q), s.selbergTerms u

def selbergTarget (s : BoundingSieve) (Q u : ℕ) : ℝ :=
  if u ≤ Q then (ArithmeticFunction.moebius u : ℝ) * s.selbergTerms u / selbergMass s Q else 0

def selbergCoeff (s : BoundingSieve) (Q v : ℕ) : ℝ :=
  upperMobius s.prodPrimes (selbergTarget s Q) v / s.nu v

theorem selbergMass_pos (s : BoundingSieve) {Q : ℕ} (hQ : 1 ≤ Q) :
    0 < selbergMass s Q := by
  unfold selbergMass
  apply Finset.sum_pos'
  · intro u hu
    exact (BoundingSieve.selbergTerms_pos (s := s) (Nat.dvd_of_mem_divisors
      (Finset.mem_filter.mp hu).1)).le
  · exact ⟨1, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, s.prodPrimes_ne_zero⟩, hQ⟩,
      BoundingSieve.selbergTerms_pos (s := s) (one_dvd _)⟩

theorem selbergCoeff_one (s : BoundingSieve) {Q : ℕ} (hQ : 1 ≤ Q) :
    selbergCoeff s Q 1 = 1 := by
  have hmass := (selbergMass_pos s hQ).ne'
  unfold selbergCoeff upperMobius
  rw [show s.nu 1 = 1 from s.nu_mult.map_one, div_one]
  simp only [one_dvd, ↓reduceIte, Nat.div_one, selbergTarget, mul_ite, mul_zero, ← Finset.sum_filter]
  calc
    _ = ∑ u ∈ s.prodPrimes.divisors.filter (· ≤ Q), s.selbergTerms u / selbergMass s Q := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hh : (ArithmeticFunction.moebius u : ℝ)^2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes (Finset.mem_filter.mp hu).1)
      calc
        _ = (ArithmeticFunction.moebius u : ℝ)^2 *
            (s.selbergTerms u / selbergMass s Q) := by ring
        _ = _ := by rw [hh, one_mul]
    _ = _ := by rw [← Finset.sum_div, ← selbergMass, div_self hmass]

theorem selbergCoeff_upper_transform (s : BoundingSieve) (Q : ℕ)
    {u : ℕ} (hu : u ∈ s.prodPrimes.divisors) :
    ∑ v ∈ s.prodPrimes.divisors.filter (fun v => u ∣ v), s.nu v * selbergCoeff s Q v =
      selbergTarget s Q u := by
  calc
    _ = ∑ v ∈ s.prodPrimes.divisors.filter (fun v => u ∣ v),
          upperMobius s.prodPrimes (selbergTarget s Q) v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      unfold selbergCoeff
      field_simp [s.nu_ne_zero (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hv).1)]
    _ = _ := upperMobius_inv s.prodPrimes_ne_zero (selbergTarget s Q) hu

theorem selberg_density_exact (s : BoundingSieve) {Q : ℕ} (hQ : 1 ≤ Q) :
    s.mainSum (BoundingSieve.lambdaSquared (selbergCoeff s Q)) = 1 / selbergMass s Q := by
  have hmass := (selbergMass_pos s hQ).ne'
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  calc
    _ = ∑ u ∈ s.prodPrimes.divisors, (s.selbergTerms u)⁻¹ * (selbergTarget s Q u)^2 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← Finset.sum_filter, selbergCoeff_upper_transform s Q hu]
    _ = ∑ u ∈ s.prodPrimes.divisors, if u ≤ Q then s.selbergTerms u / (selbergMass s Q)^2 else 0 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hν : s.selbergTerms u ≠ 0 :=
        (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hu)).ne'
      have hμ : (ArithmeticFunction.moebius u : ℝ)^2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hu)
      by_cases h : u ≤ Q
      · simp only [selbergTarget, h, ↓reduceIte, div_pow, mul_pow, hμ, one_mul]
        field_simp [hν, hmass]
      · simp [selbergTarget, h]
    _ = _ := by
      rw [← Finset.sum_filter, ← Finset.sum_div, ← selbergMass]
      field_simp [hmass]

theorem selberg_square_majorizes (n : ℕ) (s : BoundingSieve) {Q : ℕ} (hQ : 1 ≤ Q) :
    (if n = 1 then (1 : ℝ) else 0) ≤
      ∑ d ∈ n.divisors, BoundingSieve.lambdaSquared (selbergCoeff s Q) d :=
  BoundingSieve.upperMoebius_lambdaSquared _ (selbergCoeff_one s hQ) n

private theorem selberg_followers_mass_le (s : BoundingSieve) (Q v : ℕ) (hv : v ∣ s.prodPrimes) :
    (∑ u ∈ (s.prodPrimes.divisors.filter (fun u => v ∣ u ∧ u ≤ Q)), s.selbergTerms u) ≤
      s.nu v * selbergMass s Q := by
  classical
  let D := (s.prodPrimes/v).divisors.filter (fun d => v*d ≤ Q)
  let Pairs := v.divisors ×ˢ D
  have hvpos := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hv)
  have hdvd (d : ℕ) (hd : d ∈ D) : v * d ∣ s.prodPrimes := by
    simpa only [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd hv).mp
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
  have hcop (d : ℕ) (hd : d ∈ D) : v.Coprime d :=
    Nat.coprime_of_squarefree_mul (s.squarefree_of_dvd_prodPrimes (hdvd d hd))
  have hpair (c : ℕ × ℕ) (hc : c ∈ Pairs) :
      c.1*c.2 ∣ s.prodPrimes ∧ c.1*c.2 ≤ Q := by
    have h := Finset.mem_product.mp hc
    have hcv := Nat.dvd_of_mem_divisors h.1
    exact ⟨(Nat.mul_dvd_mul_right hcv _).trans (hdvd _ h.2),
      (Nat.mul_le_mul_right _ (Nat.le_of_dvd hvpos hcv)).trans (Finset.mem_filter.mp h.2).2⟩
  have hinj : Set.InjOn (fun c : ℕ × ℕ => c.1*c.2) ↑Pairs := by
    intro c hc d hd hcd
    have hc' := Finset.mem_product.mp hc
    have hd' := Finset.mem_product.mp hd
    have hgc : Nat.gcd (c.1*c.2) v = c.1 := by
      rw [(hcop c.2 hc'.2).symm.gcd_mul_right_cancel c.1,
        Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hc'.1)]
    have hgd : Nat.gcd (d.1*d.2) v = d.1 := by
      rw [(hcop d.2 hd'.2).symm.gcd_mul_right_cancel d.1,
        Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hd'.1)]
    have hcd₁ := congrArg (fun n => Nat.gcd n v) hcd
    rw [hgc, hgd] at hcd₁
    apply Prod.ext hcd₁
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hc'.1)
    exact hcd.trans (by rw [hcd₁])
  have hsub : Pairs.image (fun c => c.1*c.2) ⊆
      s.prodPrimes.divisors.filter (· ≤ Q) := by
    intro z hz
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    have h := hpair c hc
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h.1,s.prodPrimes_ne_zero⟩,h.2⟩
  have hvw : ∑ e ∈ v.divisors, s.selbergTerms e =
      s.selbergTerms v * (s.nu v)⁻¹ := by
    rw [← s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hv,
      ← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hv]
  have hsum : ∑ u ∈ s.prodPrimes.divisors.filter (fun u => v ∣ u ∧ u ≤ Q), s.selbergTerms u =
      ∑ d ∈ D, s.selbergTerms (v*d) := by
    rw [← Finset.filter_filter, Finset.sum_filter,
      scaled_divisor_sum s.prodPrimes_ne_zero hv, ← Finset.sum_filter]
  have hnu := s.nu_pos_of_dvd_prodPrimes hv
  rw [mul_comm (s.nu v)]
  apply (div_le_iff₀ hnu).mp
  calc
    _ = ∑ d ∈ D, (s.selbergTerms (v*d)) / s.nu v := by rw [hsum, Finset.sum_div]
    _ = ∑ d ∈ D, ∑ e ∈ v.divisors, s.selbergTerms (e*d) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hcvd := hcop d hd
      calc
        _ = (s.selbergTerms v * (s.nu v)⁻¹) * s.selbergTerms d := by
          rw [BoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime hcvd]
          rw [div_eq_mul_inv]
          ring
        _ = _ := by
          rw [← hvw, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e he => ?_
          exact (BoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime
            (hcvd.of_dvd_left (Nat.dvd_of_mem_divisors he))).symm
    _ = ∑ c ∈ Pairs, s.selbergTerms (c.1*c.2) := by rw [Finset.sum_comm, Finset.sum_product]
    _ = ∑ n ∈ Pairs.image (fun c => c.1*c.2), s.selbergTerms n := (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ =>
      (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hn).1)).le

theorem abs_selbergCoeff_le_one (s : BoundingSieve) {Q v : ℕ}
    (hQ : 1 ≤ Q) (hv : v ∣ s.prodPrimes) : |selbergCoeff s Q v| ≤ 1 := by
  have hν := s.nu_pos_of_dvd_prodPrimes hv
  have hmass := selbergMass_pos s hQ
  have μbound (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  unfold selbergCoeff upperMobius
  rw [abs_div, abs_of_pos hν, div_le_iff₀ hν, one_mul, ← Finset.sum_filter]
  calc
    _ ≤ ∑ u ∈ s.prodPrimes.divisors.filter (fun u => v ∣ u),
        |(ArithmeticFunction.moebius (u/v) : ℝ) * selbergTarget s Q u| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ s.prodPrimes.divisors.filter (fun u => v ∣ u),
        if u ≤ Q then s.selbergTerms u / selbergMass s Q else 0 := by
      refine Finset.sum_le_sum fun u hu => ?_
      have hw := s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hu).1)
      by_cases h : u ≤ Q
      · simp only [selbergTarget, h, ↓reduceIte, abs_mul, abs_div, abs_of_pos hmass, abs_of_pos hw]
        calc
          _ ≤ (1 : ℝ) * (1 * s.selbergTerms u / selbergMass s Q) := by
            gcongr
            · exact μbound _
            · exact μbound _
          _ = _ := by simp
      · simp [selbergTarget, h]
    _ ≤ _ := by
      rw [← Finset.sum_filter, Finset.filter_filter, ← Finset.sum_div, div_le_iff₀ hmass]
      exact selberg_followers_mass_le s Q v hv

private theorem divisible_range_card (lo hi n : ℕ) (hn : 0 < n) :
    ((Finset.Ioc lo hi).filter (fun x => n ∣ x)).card = hi/n - lo/n := by
  have hfin : (Finset.Ioc lo hi).filter (fun x => n ∣ x) =
      (Finset.Ioc (lo/n) (hi/n)).image (fun k => n*k) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hI, hx⟩ := Finset.mem_filter.mp hx
      obtain ⟨k, rfl⟩ := hx
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hI
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Ioc.mpr
        ⟨(Nat.div_lt_iff_lt_mul hn).mpr (by simpa [Nat.mul_comm] using hlo),
          (Nat.le_div_iff_mul_le hn).mpr (by simpa [Nat.mul_comm] using hhi)⟩, rfl⟩
    · intro hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨by simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hn).mp hlo,
          by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hn).mp hhi⟩, dvd_mul_right _ _⟩
  rw [hfin, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hn h),
    Nat.card_Ioc]

private theorem divisible_range_error {lo hi n : ℕ} (hI : lo ≤ hi) (hn : 0 < n) :
    |(((Finset.Ioc lo hi).filter (fun x => n ∣ x)).card : ℝ) - ((hi : ℝ)-lo)/n| ≤ 1 := by
  rw [divisible_range_card lo hi n hn, Nat.cast_sub (Nat.div_le_div_right hI)]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hx (x : ℕ) : ((x/n : ℕ) : ℝ) = (x : ℝ)/n - ((x % n : ℕ) : ℝ)/n := by
    have h : ((x%n : ℕ) : ℝ) + (n : ℝ) * ((x/n : ℕ) : ℝ) = x := by
      exact_mod_cast Nat.mod_add_div x n
    field_simp [hnr.ne']
    nlinarith [h]
  have hrem (x : ℕ) : 0 ≤ ((x % n : ℕ) : ℝ)/n ∧ ((x % n : ℕ) : ℝ)/n ≤ 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hnr.le, (div_le_iff₀ hnr).mpr ?_⟩
    simpa only [one_mul] using (show ((x%n : ℕ) : ℝ) ≤ n by
      exact_mod_cast (Nat.mod_lt x hn).le)
  rw [hx lo, hx hi, sub_div]
  exact abs_le.mpr ⟨by linarith [(hrem lo).1, (hrem hi).2],
    by linarith [(hrem lo).2, (hrem hi).1]⟩

theorem square_factor_modulus {p l m : ℕ} (hp : 0 < p) (hc : Nat.Coprime p l) :
    (p ∣ m ∧ l ∣ m) ↔ p^2*l ∣ p*m := by
  rw [← Nat.lcm_dvd_iff, hc.lcm_eq_mul, pow_two, Nat.mul_assoc]
  exact ⟨Nat.mul_dvd_mul_left _, Nat.dvd_of_mul_dvd_mul_left hp⟩

theorem square_factor_weighted_count (V : Finset ℕ) (lam : ℕ → ℝ) {lo hi p : ℕ}
    (hI : lo ≤ hi) (hp : 0 < p) (hV : ∀ v ∈ V, 0 < v)
    (hLam : ∀ v ∈ V, |lam v| ≤ 1) :
    let δ := ∑ v ∈ V, ∑ w ∈ V, lam v * lam w / (Nat.lcm v w : ℝ)
    |(∑ v ∈ V, ∑ w ∈ V, lam v * lam w *
      (((Finset.Ioc lo hi).filter (fun d => p^2 * Nat.lcm v w ∣ d)).card : ℝ)) -
        ((hi : ℝ)-lo) / (p : ℝ)^2 * δ| ≤ (V.card : ℝ)^2 := by
  dsimp only
  have heq (v w : ℕ) :
      ((hi : ℝ)-lo)/(p : ℝ)^2 * (lam v * lam w / (Nat.lcm v w : ℝ)) =
        lam v * lam w * (((hi : ℝ)-lo) / ((p^2 * Nat.lcm v w : ℕ) : ℝ)) := by
    push_cast
    ring
  simp only [Finset.mul_sum, heq, ← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ v ∈ V, |∑ w ∈ V, lam v * lam w *
        ((((Finset.Ioc lo hi).filter (fun d => p^2 * Nat.lcm v w ∣ d)).card : ℝ) -
          ((hi : ℝ)-lo) / ((p^2 * Nat.lcm v w : ℕ) : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ V, ∑ w ∈ V, (1 : ℝ) := by
      refine Finset.sum_le_sum fun v hv => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun w hw => ?_
      have hn : 0 < p^2 * Nat.lcm v w := Nat.mul_pos (pow_pos hp _) (Nat.lcm_pos (hV v hv) (hV w hw))
      rw [abs_mul, abs_mul]
      have hab : |lam v| * |lam w| ≤ 1 := by
        simpa only [mul_one] using mul_le_mul (hLam v hv) (hLam w hw) (abs_nonneg _) zero_le_one
      simpa only [mul_one] using
        mul_le_mul hab (divisible_range_error hI hn) (abs_nonneg _) zero_le_one
    _ = _ := by simp [pow_two]

theorem first_odd_prime_block (P : Finset ℕ) (hp : ∀ p ∈ P, 3 ≤ p) :
    block P 1 = P.filter (· = 3) := by
  ext p
  simp only [block, Finset.mem_filter]
  norm_num
  intro h
  have := hp p h
  omega

private theorem dvd_square_lcm_iff {p v w d : ℕ} (hp : 0 < p)
    (hc : Nat.Coprime p (Nat.lcm v w)) :
    p^2 ∣ d ∧ v ∣ d/p ∧ w ∣ d/p ↔ p^2*Nat.lcm v w ∣ d := by
  have hstep (hpd : p^2 ∣ d) : p*(d/p) = d := by
    have hd : p ∣ d := (show p ∣ p^2 by simp [pow_two]).trans hpd
    rw [Nat.mul_comm, Nat.div_mul_cancel hd]
  constructor
  · rintro ⟨hpd, hv, hw⟩
    have hpp : p ∣ d/p := Nat.dvd_of_mul_dvd_mul_left hp (by rwa [hstep hpd, ← pow_two])
    rw [← hstep hpd]
    exact (square_factor_modulus hp hc).mp ⟨hpp, Nat.lcm_dvd hv hw⟩
  · intro h
    have hpd : p^2 ∣ d := (dvd_mul_right _ _).trans h
    have hh := (square_factor_modulus hp hc).mpr (by rwa [hstep hpd])
    exact ⟨hpd, Nat.lcm_dvd_iff.mp hh.2⟩

theorem square_factor_weighted_sum (V : Finset ℕ) (lam : ℕ → ℝ) {lo hi p : ℕ}
    (hp : 0 < p) (hc : ∀ v ∈ V, ∀ w ∈ V, Nat.Coprime p (Nat.lcm v w)) :
    ∑ d ∈ (Finset.Ioc lo hi).filter (fun d => p^2 ∣ d),
        (∑ v ∈ V.filter (fun v => v ∣ d/p), lam v)^2 =
      ∑ v ∈ V, ∑ w ∈ V, lam v * lam w *
        (((Finset.Ioc lo hi).filter (fun d => p^2 * Nat.lcm v w ∣ d)).card : ℝ) := by
  calc
    _ = ∑ v ∈ V, ∑ w ∈ V, ∑ _d ∈ (Finset.Ioc lo hi).filter
        (fun d => p^2*Nat.lcm v w ∣ d), lam v * lam w := by
      simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter, Finset.ite_sum_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun d _ => ?_
      have hh := dvd_square_lcm_iff (d := d) hp (hc v hv w hw)
      rw [pow_two] at hh
      by_cases hpd : p * p ∣ d <;> by_cases hvd : v ∣ d/p <;> by_cases hwd : w ∣ d/p <;>
        simp [hpd, hvd, hwd, ← hh]
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

theorem square_factor_sieve_error (V : Finset ℕ) (lam : ℕ → ℝ) {lo hi p : ℕ}
    (hI : lo ≤ hi) (hp : 0 < p) (hV : ∀ v ∈ V, 0 < v)
    (hLam : ∀ v ∈ V, |lam v| ≤ 1) (hc : ∀ v ∈ V, ∀ w ∈ V, Nat.Coprime p (Nat.lcm v w)) :
    let δ := ∑ v ∈ V, ∑ w ∈ V, lam v * lam w / (Nat.lcm v w : ℝ)
    |(∑ d ∈ (Finset.Ioc lo hi).filter (fun d => p^2 ∣ d),
        (∑ v ∈ V.filter (fun v => v ∣ d/p), lam v)^2) -
        ((hi : ℝ)-lo) / (p : ℝ)^2 * δ| ≤ (V.card : ℝ)^2 := by
  rw [square_factor_weighted_sum V lam hp hc]
  exact square_factor_weighted_count V lam hI hp hV hLam

theorem ramare_square_factor_error (f : ℕ → ℂ)
    (hf : ∀ m n, Nat.Coprime m n → f (m*n) = f m * f n)
    (hfBound : ∀ n, ‖f n‖ ≤ 1) (P : Finset ℕ) {p m : ℕ}
    (hPrime : ∀ r ∈ P, Nat.Prime r) (hp : p ∈ P) :
    ‖f (p*m) / (omega P (p*m) : ℂ) - f p * f m / (1 + (omega P m : ℂ))‖ ≤
      if p ∣ m then 2 else 0 := by
  by_cases hpm : p ∣ m
  · rw [ite_eq_left hpm]
    have hden : 1 ≤ omega P (p*m) := Finset.card_pos.mpr
      ⟨p, Finset.mem_filter.mpr ⟨hp, dvd_mul_right _ _⟩⟩
    have hden' : (1 : ℝ) ≤ omega P (p*m) := by exact_mod_cast hden
    have hf₁ : ‖f (p*m) / (omega P (p*m) : ℂ)‖ ≤ 1 := by
      rw [norm_div, norm_natCast]
      exact (div_le_iff₀ (by positivity)).mpr (by simpa only [one_mul] using (hfBound _).trans hden')
    have hf₂ : ‖f p * f m / (1 + (omega P m : ℂ))‖ ≤ 1 := by
      rw [norm_div, norm_mul, ← Nat.cast_one, ← Nat.cast_add, norm_natCast, Nat.cast_add, Nat.cast_one]
      refine (div_le_iff₀ (by positivity)).mpr ?_
      rw [one_mul]
      have hmul : ‖f p‖ * ‖f m‖ ≤ 1 := by
        simpa only [mul_one] using
          mul_le_mul (hfBound p) (hfBound m) (norm_nonneg _) zero_le_one
      exact hmul.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact (norm_sub_le _ _).trans (by linarith)
  · rw [ite_eq_right hpm, ramare_multiplicative f hf P hPrime hp hpm, sub_self, norm_zero]

theorem ramare_sum_identity (f : ℕ → ℂ) (P : Finset ℕ) (d : ℕ)
    (hP : (P.filter (fun p => p ∣ d)).Nonempty) :
    ∑ _p ∈ P.filter (fun p => p ∣ d), f d / (omega P d : ℂ) = f d := by
  rw [Finset.sum_const, nsmul_eq_mul]
  change (omega P d : ℂ) * (f d / (omega P d : ℂ)) = f d
  have h : (omega P d : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hP).ne'
  field_simp [h]

theorem selbergCoeff_eq_zero_of_lt (s : BoundingSieve) {Q v : ℕ} (h : Q < v) :
    selbergCoeff s Q v = 0 := by
  unfold selbergCoeff upperMobius
  suffices hsum : ∑ u ∈ s.prodPrimes.divisors, (if v ∣ u then
      (ArithmeticFunction.moebius (u/v) : ℝ)*selbergTarget s Q u else 0) = 0 by
    rw [hsum, zero_div]
  refine Finset.sum_eq_zero fun u hu => ?_
  by_cases hd : v ∣ u
  · have hq := h.trans_le (Nat.le_of_dvd (Nat.pos_of_mem_divisors hu) hd)
    simp [hd, selbergTarget, hq.not_ge]
  · simp [hd]

theorem two_forbidden_residues {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp₂ : 2 < p) (hpq : p < q) :
    ({0, (2*q)%p} : Finset ℕ) ⊆ Finset.range p ∧
      ({0, (2*q)%p} : Finset ℕ).card = 2 := by
  have hnonzero : (2*q)%p ≠ 0 := by
    intro h
    rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h) with h₂ | hq'
    · exact hp₂.not_ge (Nat.le_of_dvd (by decide) h₂)
    · exact hpq.ne ((hq.dvd_iff_eq hp.ne_one).mp hq').symm
  constructor
  · intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_range.mpr hp.pos
    · exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
  · simp [Finset.card_insert_of_notMem, hnonzero.symm]

end FareyGoldbach.HorocycleMoebiusBalanced.Sieve

open scoped BigOperators Matrix

noncomputable section

namespace FareyGoldbach.HorocycleMoebiusBalanced.Arithmetic

abbrev Mat₂ (K : Type*) := Matrix (Fin 2) (Fin 2) K

def InvMod (V : ℕ) (a b : ℤ) : Prop := (V : ℤ) ∣ a*b - 1

def FiberSpec : Prop :=
  ∀ (U V : ℕ) (j z y₁ y₂ : ℤ), 0 < V → InvMod V (U : ℤ) z →
    ((U : ℤ)*y₁ - (V : ℤ)*y₂ = j ↔
      (V : ℤ) ∣ y₁ - j*z ∧ y₂ = ((U : ℤ)*y₁ - j) / (V : ℤ))

theorem bilinear_fiber : FiberSpec := by
  intro U V j z y₁ y₂ hV hinv
  have hV0 : (V : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hV)
  obtain ⟨c, hc⟩ := hinv
  constructor
  · intro hy
    refine ⟨⟨y₂*z-c*y₁, ?_⟩, ?_⟩
    · linear_combination z * hy - y₁ * hc
    · have he : ((U : ℤ) * y₁ - j) = (V : ℤ)*y₂ := by linarith
      rw [he, Int.mul_ediv_cancel_left _ hV0]
  · rintro ⟨⟨b, hb⟩, he⟩
    have hdvd : (V : ℤ) ∣ (U : ℤ)*y₁ - j := by
      refine ⟨j*c+(U : ℤ)*b, ?_⟩
      linear_combination (U : ℤ)*hb + j*hc
    have hrec := Int.ediv_mul_cancel hdvd
    rw [← he] at hrec
    linarith

def GcdReduceSpec : Prop :=
  ∀ (N₁ N₂ : ℕ) (s j y₁ y₂ : ℤ), 0 < N₁ → 0 < N₂ →
    let g₀ := Nat.gcd N₁ N₂
    let U := N₁ / g₀
    let V := N₂ / g₀
    (N₁ : ℤ)*y₁ - (N₂ : ℤ)*y₂ = s →
      (g₀ : ℤ) ∣ s ∧
      (s = (g₀ : ℤ)*j → (U : ℤ)*y₁ - (V : ℤ)*y₂ = j)

theorem gcd_reduce : GcdReduceSpec := by
  intro N₁ N₂ s j y₁ y₂ h₁ h₂ g₀ U V h
  have hU : (g₀ : ℤ) * (U : ℤ) = (N₁ : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left N₁ N₂)
  have hV : (g₀ : ℤ) * (V : ℤ) = (N₂ : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right N₁ N₂)
  have hMain : (g₀ : ℤ) * ((U : ℤ)*y₁ - (V : ℤ)*y₂) = s := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hU, hV, h]
  refine ⟨⟨_, hMain.symm⟩, ?_⟩
  intro hs
  rw [hs] at hMain
  have hg : (g₀ : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left N₂ h₁).ne'
  exact mul_left_cancel₀ hg hMain

def kl (V : ℕ) [NeZero V] (e : ZMod V → ℂ) (a b : ZMod V) : ℂ :=
  ∑ x : (ZMod V)ˣ, e (a * (x : ZMod V) + b * ((x⁻¹ : (ZMod V)ˣ) : ZMod V))

def KlScaleSpec : Prop :=
  ∀ (V : ℕ) [NeZero V] (e : ZMod V → ℂ) (a b : ZMod V) (r : (ZMod V)ˣ),
    kl V e a (b * ((r⁻¹ : (ZMod V)ˣ) : ZMod V)) =
      kl V e (((r⁻¹ : (ZMod V)ˣ) : ZMod V) * a) b

theorem kloosterman_inverse_reindex : KlScaleSpec := by
  intro V _ e a b r
  unfold kl
  refine Fintype.sum_equiv (Equiv.mulLeft r) _ _ ?_
  intro x
  simp only [Equiv.coe_mulLeft, Units.val_mul, mul_inv_rev]
  congr 1
  have hr : ((r⁻¹ : (ZMod V)ˣ) : ZMod V) * (r : ZMod V) = 1 := r.inv_mul
  linear_combination -(a * (x : ZMod V)) * hr

def KlOneSpec : Prop := ∀ e : ZMod 1 → ℂ, kl 1 e 0 0 = e 0

theorem kloosterman_mod_one : KlOneSpec := by
  intro e
  simp [kl]

theorem kloosterman_neg_neg (V : ℕ) [NeZero V] (e : ZMod V → ℂ) (a b : ZMod V) :
    kl V e (-a) (-b) = kl V e a b := by
  unfold kl
  refine Fintype.sum_equiv (Equiv.mulLeft (-1 : (ZMod V)ˣ)) _ _ ?_
  intro x
  simp [Equiv.coe_mulLeft]

def AtkinPhaseSpec : Prop :=
  ∀ (r v V : ℕ) (a b d b₀ d₀ : ℤ), 0 < r → 0 < v → 0 < V →
    Nat.Coprime r v → v ∣ V →
    (r : ℤ)*d₀ - (v : ℤ)*b₀ = 1 →
    (r : ℤ)*a*d - b*(V : ℤ) = 1 →
      Nat.Coprime r V ∧
      ((r*v : ℕ) : ℤ) ∣ (r : ℤ)*((V : ℤ)*d₀ - (v : ℤ)*d) ∧
      InvMod V ((r : ℤ)*a) d

theorem atkin_moduli_phase : AtkinPhaseSpec := by
  intro r v V a b d b₀ d₀ _ _ _ _ hv _ hmat
  obtain ⟨k, hk⟩ := hv
  have hk' : (V : ℤ) = (v : ℤ) * (k : ℤ) := by
    simpa using congrArg (fun n : ℕ => (n : ℤ)) hk
  constructor
  · have h₁ : ((r.gcd V : ℕ) : ℤ) ∣ (r : ℤ) := by
      exact_mod_cast Nat.gcd_dvd_left r V
    have h₂ : ((r.gcd V : ℕ) : ℤ) ∣ (V : ℤ) := by
      exact_mod_cast Nat.gcd_dvd_right r V
    have h₃ : ((r.gcd V : ℕ) : ℤ) ∣ (1 : ℤ) := by
      rw [← hmat]
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h₁ a) d)
        (dvd_mul_of_dvd_right h₂ b)
    change r.gcd V = 1
    exact Nat.dvd_one.mp (by exact_mod_cast h₃)
  · refine ⟨⟨(k : ℤ)*d₀-d, ?_⟩, ⟨b, ?_⟩⟩
    · push_cast
      rw [hk']
      ring
    · linear_combination hmat

def AtkinMatrixSpec : Prop :=
  ∀ (r v V : ℕ) (a b d b₀ d₀ : ℤ) (u : ℝ),
    0 < r → 0 < v → 0 < V → u ≠ 0 → u^2 = (r : ℝ) →
    Nat.Coprime r v → v ∣ V →
    (r : ℤ)*d₀ - (v : ℤ)*b₀ = 1 → (r : ℤ)*a*d - b*(V : ℤ) = 1 →
    let h : Mat₂ ℤ :=
      !![(r:ℤ)*a*d₀ - b*(v:ℤ), b - a*b₀;
        (r:ℤ)*((V:ℤ)*d₀ - (v:ℤ)*d), (r:ℤ)*d - (V:ℤ)*b₀]
    let x : Mat₂ ℝ := !![(a:ℝ)*u, (b:ℝ)/u; (V:ℝ)*u, (d:ℝ)*u]
    let σinv : Mat₂ ℝ :=
      u⁻¹ • !![(r:ℝ)*(d₀:ℝ), -(b₀:ℝ); -(r:ℝ)*(v:ℝ), (r:ℝ)]
    h.det = 1 ∧ ((r*v:ℕ):ℤ) ∣ h 1 0 ∧ x * σinv = h.map (Int.castRingHom ℝ)

theorem atkin_integral_matrix : AtkinMatrixSpec := by
  intro r v V a b d b₀ d₀ u hr hv hV hu hu₂ hrv hdiv hBez hmat
  have hp := atkin_moduli_phase r v V a b d b₀ d₀ hr hv hV hrv hdiv hBez hmat
  dsimp only
  refine ⟨?_, hp.2.1, ?_⟩
  · simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      _ = ((r : ℤ) * d₀ - (v : ℤ) * b₀) * ((r : ℤ) * a * d - b * (V : ℤ)) := by ring
      _ = 1 := by rw [hBez, hmat, mul_one]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring_nf
    all_goals rw [hu₂]
    ring

def badPrimeDivisors (m n L : ℕ) : Finset ℕ :=
  (Nat.gcd m n).divisors.filter fun e => Nat.Coprime e L

def HeckeInversionSpec : Prop :=
  ∀ (L : ℕ) (lam : ℕ → ℂ), 0 < L →
    (∀ m n : ℕ, 0 < m → 0 < n →
      lam m * lam n = ∑ d ∈ badPrimeDivisors m n L, lam (m*n / d^2)) →
    ∀ m n : ℕ, 0 < m → 0 < n →
      lam (m*n) = ∑ e ∈ badPrimeDivisors m n L,
        (ArithmeticFunction.moebius e : ℂ) * lam (m/e) * lam (n/e)

private theorem div_divisor_reindex {G d k : ℕ} (hd : d ∣ G) (hk : k ∣ d)
    (hd0 : 0 < d) : G / (d / k) = (G / d) * k := by
  have hq : 0 < d / k := Nat.div_pos (Nat.le_of_dvd hd0 hk) (Nat.pos_of_dvd_of_pos hk hd0)
  calc
    G / (d / k) = ((G / d) * k * (d / k)) / (d / k) := by
      congr 1
      rw [mul_assoc, Nat.mul_div_cancel' hk, Nat.div_mul_cancel hd]
    _ = (G / d) * k := Nat.mul_div_cancel _ hq

private theorem divide_products {m n e k : ℕ} (he : 0 < e)
    (hem : e ∣ m) (hen : e ∣ n) :
    m * n / (e*k)^2 = ((m/e)*(n/e)) / k^2 := by
  calc
    _ = (e^2*((m/e)*(n/e))) / (e^2*k^2) := by
      have hm := Nat.mul_div_cancel' hem
      have hn := Nat.mul_div_cancel' hen
      rw [mul_pow]
      congr 1
      calc
        m * n = (e*(m/e))*(e*(n/e)) := by rw [hm, hn]
        _ = _ := by ring
    _ = _ := Nat.mul_div_mul_left _ _ (pow_pos he _)

theorem hecke_divisor_inversion : HeckeInversionSpec := by
  classical
  intro L lam _ hmul m n hm hn
  let G := Nat.gcd m n
  have hG : 0 < G := Nat.gcd_pos_of_pos_left n hm
  let f : ℕ → ℂ := fun i =>
    if Nat.Coprime (G/i) L then lam (m*n / (G/i)^2) else 0
  let F : ℕ → ℂ := fun i =>
    if Nat.Coprime (G/i) L then lam (m/(G/i))*lam (n/(G/i)) else 0
  have hdiv : ∀ a b : ℕ, a ∣ b → b ∈ {d : ℕ | d ∣ G} → a ∈ {d : ℕ | d ∣ G} :=
    fun _ _ h₁ h₂ => dvd_trans h₁ h₂
  have hmain : ∀ d > 0, d ∈ {d : ℕ | d ∣ G} →
      (∑ i ∈ d.divisors, f i) = F d := by
    intro d hd0 hd
    change d ∣ G at hd
    have hed : G/d ∣ G := Nat.div_dvd_of_dvd hd
    have hem : G/d ∣ m := dvd_trans hed (Nat.gcd_dvd_left m n)
    have hen : G/d ∣ n := dvd_trans hed (Nat.gcd_dvd_right m n)
    have he : 0 < G/d := Nat.div_pos (Nat.le_of_dvd hG hd) hd0
    rw [← Nat.sum_div_divisors d f]
    by_cases hc : Nat.Coprime (G/d) L
    · have hm' : 0 < m/(G/d) := Nat.div_pos (Nat.le_of_dvd hm hem) he
      have hn' : 0 < n/(G/d) := Nat.div_pos (Nat.le_of_dvd hn hen) he
      have hg : Nat.gcd (m/(G/d)) (n/(G/d)) = d := by
        apply mul_left_cancel₀ he.ne'
        rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hem, Nat.mul_div_cancel' hen,
          Nat.div_mul_cancel hd]
      rw [show F d = lam (m/(G/d))*lam (n/(G/d)) by simp [F, hc],
        hmul _ _ hm' hn', badPrimeDivisors, hg, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      have hcop : Nat.Coprime ((G/d)*k) L ↔ Nat.Coprime k L := by
        rw [Nat.coprime_mul_iff_left]
        exact and_iff_right hc
      simp only [f, div_divisor_reindex hd (Nat.dvd_of_mem_divisors hk) hd0,
        hcop, divide_products he hem hen]
    · rw [show F d = 0 by simp [F, hc]]
      apply Finset.sum_eq_zero
      intro k hk
      simp [f, div_divisor_reindex hd (Nat.dvd_of_mem_divisors hk) hd0,
        Nat.coprime_mul_iff_left, hc]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    (f := f) (g := F) {d : ℕ | d ∣ G} hdiv).mp hmain G hG dvd_rfl
  rw [Nat.sum_divisorsAntidiagonal (fun x y => (ArithmeticFunction.moebius x : ℂ) * F y)] at hinv
  have hf : f G = lam (m*n) := by simp [f, Nat.div_self hG]
  rw [← hf, ← hinv, badPrimeDivisors, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  have hquot : G / (G/e) = e := by
    simpa [Nat.div_self hG] using
      (div_divisor_reindex (G:=G) (d:=G) dvd_rfl (Nat.dvd_of_mem_divisors he) hG)
  simp only [F, hquot]
  split <;> ring

theorem bilinear_factor_dvd (g b m : ℕ) (hg : 0 < g) :
    g ∣ b*m ↔ g/(g.gcd b) ∣ m := by
  let d := g.gcd b
  let x := g/d
  let y := b/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left b hg
  have hx : d*x = g := Nat.mul_div_cancel' (Nat.gcd_dvd_left g b)
  have hy : d*y = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right g b)
  have hxy : x.Coprime y := by
    change x.gcd y = 1
    apply mul_left_cancel₀ hd.ne'
    rw [← Nat.gcd_mul_left, hx, hy, mul_one]
  change g ∣ b*m ↔ x ∣ m
  rw [← hx, ← hy, mul_assoc, Nat.mul_dvd_mul_iff_left hd]
  exact hxy.dvd_mul_left

theorem prime_residue_nonzero (q a g : ℕ) (k : ℤ) (hq : q.Prime)
    (ha : 0 < a) (hag : a < q) (hg : 0 < g) (hgq : g < q) :
    (a : ℤ)*(g : ℤ) - k*(q : ℤ) ≠ 0 := by
  intro hz
  have hint : (q : ℤ) ∣ ((a*g : ℕ) : ℤ) := by
    use k
    push_cast
    linear_combination hz
  have hn : q ∣ a*g := by exact_mod_cast hint
  rcases hq.dvd_mul.mp hn with h | h
  · exact (not_le_of_gt hag) (Nat.le_of_dvd ha h)
  · exact (not_le_of_gt hgq) (Nat.le_of_dvd hg h)

theorem oldform_density_exact (L L₀ d d' e a N : ℝ)
    (hL : L ≠ 0) (hL₀ : L₀ ≠ 0) (hd' : d' ≠ 0) (he : e ≠ 0) (hd : d = a*d') :
    (L₀/L)*d*(N/(d'*e))*(N/(d'*e*L₀)) = a*N^2/(L*d'*e^2) := by
  rw [hd]
  field_simp

theorem oldform_density_le (L d' e a N jL : ℝ)
    (hL : 0 < L) (hd' : 1 ≤ d') (he : 1 ≤ e) (ha : 0 ≤ a) (haj : a ≤ jL) :
    a*N^2/(L*d'*e^2) ≤ jL*N^2/L := by
  have hb : 1 ≤ d'*e^2 := one_le_mul_of_one_le_of_one_le hd' (one_le_pow₀ he)
  calc
    a*N^2/(L*d'*e^2) = (a*N^2/L)/(d'*e^2) := by ring
    _ ≤ a*N^2/L := div_le_self (div_nonneg (mul_nonneg ha (sq_nonneg _)) hL.le) hb
    _ ≤ jL*N^2/L :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right haj (sq_nonneg _)) hL.le

theorem gcd_frequency (j n L : ℕ) (hL : 0 < L) :
    (j*n).gcd L = (j.gcd L) * n.gcd (L/(j.gcd L)) := by
  let d := j.gcd L
  let x := j/d
  let y := L/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right j hL
  have hx : d*x = j := Nat.mul_div_cancel' (Nat.gcd_dvd_left j L)
  have hy : d*y = L := Nat.mul_div_cancel' (Nat.gcd_dvd_right j L)
  have hxy : x.Coprime y := Nat.coprime_div_gcd_div_gcd hd
  change (j*n).gcd L = d*n.gcd y
  calc
    _ = (d*(x*n)).gcd (d*y) := by rw [← mul_assoc, hx, hy]
    _ = d*n.gcd y := by rw [Nat.gcd_mul_left, hxy.gcd_mul_left_cancel n]

theorem divisor_allocate {a b d : ℕ} (h : d ∣ a*b) :
    ∃ d₁ d₂ : ℕ, d₁ ∣ a ∧ d₂ ∣ b ∧ d = d₁*d₂ :=
  exists_dvd_and_dvd_of_dvd_mul h

/-- The finite phase sum at the mixed cusp, using a unit supplied by the determinant. -/
def atkinPhaseSum (V : ℕ) [NeZero V] (e : ZMod V → ℂ)
    (ell jnu : ℤ) (r : (ZMod V)ˣ) : ℂ :=
  kl V e (ell : ZMod V) ((jnu : ZMod V) * ((r⁻¹ : (ZMod V)ˣ) : ZMod V))

theorem atkin_phase_sum (V : ℕ) [NeZero V] (e : ZMod V → ℂ)
    (ell jnu : ℤ) (r : ℕ) (h : r.Coprime V) :
    atkinPhaseSum V e ell jnu (ZMod.unitOfCoprime r h) =
      kl V e ((((ZMod.unitOfCoprime r h)⁻¹ : (ZMod V)ˣ) : ZMod V) * (ell : ZMod V))
        (jnu : ZMod V) :=
  kloosterman_inverse_reindex V e _ _ _

end FareyGoldbach.HorocycleMoebiusBalanced.Arithmetic

open scoped BigOperators
noncomputable section
namespace FareyGoldbach.HorocycleMoebiusBalanced.Characters

private theorem primitive_iff_ne_one {q : ℕ} (hq : q.Prime)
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

private def parityIndex (j : Bool) : Fin 2 := if j then 1 else 0
private def signature (j : Bool) : ℂ := if j then -1 else 1
private def evenIndicator (j : Bool) : ℂ := if j then 0 else 1

/-- The character index set of the paper is the primitive parity set at a prime. -/
private theorem paritySet {q : ℕ} (hq : q.Prime) (j : Bool)
    (X : Finset (DirichletCharacter ℂ q))
    (hX : ∀ χ, χ ∈ X ↔ χ ≠ 1 ∧ χ (-1) = signature j) :
    X = FareyGoldbach.DirichletRatios.primitiveParity q (parityIndex j) := by
  classical
  ext χ
  rw [hX]
  cases j <;> simp [FareyGoldbach.DirichletRatios.primitiveParity, parityIndex, signature,
    primitive_iff_ne_one hq]

private theorem parityRaw {q : ℕ} (hq : q.Prime) (hodd : 2 < q) (j : Bool)
    (X : Finset (DirichletCharacter ℂ q))
    (hX : ∀ χ, χ ∈ X ↔ χ ≠ 1 ∧ χ (-1) = signature j)
    (u n : (ZMod q)ˣ) :
    (∑ χ ∈ X, χ (u : ZMod q) * star (χ (n : ZMod q))) =
      ((q : ℂ) - 1) / 2 * ((if (u : ZMod q) = (n : ZMod q) then 1 else 0) +
        signature j * (if (u : ZMod q) = -(n : ZMod q) then 1 else 0)) - evenIndicator j := by
  let : NeZero q := ⟨hq.ne_zero⟩
  have ho : Odd q := hq.odd_of_ne_two (by omega)
  have hcast : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [paritySet hq j X hX]
  have h := FareyGoldbach.DirichletRatios.parity_orthogonality q hq ho (parityIndex j) u n
  cases j <;> simpa [parityIndex, signature, evenIndicator, hcast] using h

open scoped Classical in
def ParitySpec : Prop :=
  ∀ (q : ℕ) [NeZero q] (j : Bool) (X : Finset (DirichletCharacter ℂ q)),
    Nat.Prime q → 2 < q →
    (∀ χ, χ ∈ X ↔ χ ≠ 1 ∧ χ (-1) = (if j then -1 else 1)) →
    ∀ u n : (ZMod q)ˣ,
      (∑ χ ∈ X, χ (u : ZMod q) * star (χ (n : ZMod q))) / ((q : ℂ) - 2) =
        ((q : ℂ) - 1) / (2 * ((q : ℂ) - 2)) *
          ((if (u : ZMod q) = (n : ZMod q) then 1 else 0) +
           (if j then -1 else 1) * (if (u : ZMod q) = -(n : ZMod q) then 1 else 0)) -
        (if j then 0 else 1) / ((q : ℂ) - 2)

theorem paritySpec : ParitySpec := by
  classical
  intro q _ j X hq hodd hX u n
  rw [parityRaw hq hodd j X hX u n]
  unfold signature evenIndicator
  have hn : (q : ℂ) - 2 ≠ 0 := by
    intro h
    have hq' : (q : ℂ) = (2 : ℂ) := sub_eq_zero.mp h
    have : q = 2 := by exact_mod_cast hq'
    omega
  field_simp

private theorem additiveSumZero {q : ℕ} [NeZero q] {e : ZMod q → ℂ}
    (hmul : ∀ x y, e (x + y) = e x * e y) (hne : ∃ x, e x ≠ 1) :
    (∑ x, e x) = 0 := by
  obtain ⟨a, ha⟩ := hne
  refine eq_zero_of_mul_eq_self_left ha ?_
  rw [Finset.mul_sum]
  simp_rw [← hmul]
  exact Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)

open scoped Classical in
def GaussParitySpec : Prop :=
  ∀ (q : ℕ) [NeZero q] (j : Bool) (X : Finset (DirichletCharacter ℂ q))
    (e : ZMod q → ℂ), Nat.Prime q → 2 < q → e 0 = 1 →
    (∀ x y, e (x + y) = e x * e y) → (∃ x, e x ≠ 1) →
    (∀ χ, χ ∈ X ↔ χ ≠ 1 ∧ χ (-1) = (if j then -1 else 1)) →
    ∀ z : (ZMod q)ˣ,
      (∑ χ ∈ X, (∑ x : ZMod q, star (χ x) * e x) * χ (z : ZMod q)) /
        ((q : ℂ) - 2) =
      ((q : ℂ) - 1) / (2 * ((q : ℂ) - 2)) *
        (e (z : ZMod q) + (if j then -1 else 1) * e (-(z : ZMod q))) +
      (if j then 0 else 1) / ((q : ℂ) - 2)

theorem gaussParitySpec : GaussParitySpec := by
  classical
  intro q _ j X e hq hodd h0 hmul hne hX z
  let : Fact q.Prime := ⟨hq⟩
  have hz : (z : ZMod q) ≠ 0 := z.ne_zero
  have hzn : -(z : ZMod q) ≠ 0 := neg_ne_zero.mpr hz
  have hpoint (x : ZMod q) :
      (∑ χ ∈ X, χ (z : ZMod q) * star (χ x)) =
        ((q : ℂ) - 1) / 2 *
          ((if x = (z : ZMod q) then 1 else 0) +
           signature j * (if x = -(z : ZMod q) then 1 else 0)) -
        (if x = 0 then 0 else evenIndicator j) := by
    by_cases hx : x = 0
    · simp [hx, hz.symm, hzn.symm, MulChar.map_zero]
    · let u := Units.mk0 x hx
      have hh := parityRaw hq hodd j X hX z u
      have heq : ((z : ZMod q) = x) ↔ (x = (z : ZMod q)) := eq_comm
      have hneg : ((z : ZMod q) = -x) ↔ (x = -(z : ZMod q)) := by
        constructor
        · intro h
          rw [h, neg_neg]
        · intro h
          rw [h, neg_neg]
      simpa only [u, Units.val_mk0, heq, hneg, ite_eq_right hx] using hh
  have hprincipal : (∑ x : ZMod q, e x * (if x = 0 then 0 else evenIndicator j)) =
      -evenIndicator j := by
    have hterm (x : ZMod q) :
        e x * (if x = 0 then 0 else evenIndicator j) =
          e x * evenIndicator j - (if x = 0 then evenIndicator j else 0) := by
      split_ifs with hx
      · simp [hx, h0]
      · simp
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, additiveSumZero hmul hne, zero_mul]
    simp
  have hsum :
      (∑ χ ∈ X, (∑ x : ZMod q, star (χ x) * e x) * χ (z : ZMod q)) =
        ((q : ℂ) - 1) / 2 * (e (z : ZMod q) + signature j * e (-(z : ZMod q))) +
        evenIndicator j := by
    calc
      _ = ∑ x : ZMod q, e x * ∑ χ ∈ X, χ (z : ZMod q) * star (χ x) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro χ _
        ring
      _ = _ := by
        simp_rw [hpoint, mul_sub, Finset.sum_sub_distrib, hprincipal]
        simp_rw [mul_add, Finset.sum_add_distrib]
        simp
        ring
  rw [hsum]
  unfold signature evenIndicator
  have hn : (q : ℂ) - 2 ≠ 0 := by
    intro h
    have hq' : (q : ℂ) = (2 : ℂ) := sub_eq_zero.mp h
    have : q = 2 := by exact_mod_cast hq'
    omega
  field_simp

end FareyGoldbach.HorocycleMoebiusBalanced.Characters

open scoped BigOperators
noncomputable section
namespace FareyGoldbach.HorocycleMoebiusBalanced.HeathBrown

def mobiusCut (z : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≤ z then ArithmeticFunction.moebius n else 0, by simp⟩

def oneSeq : ArithmeticFunction ℤ := ArithmeticFunction.zeta

def HB3Spec : Prop :=
  ∀ z n : ℕ, 0 < n → n ≤ z^3 →
    ArithmeticFunction.moebius n =
      3 * mobiusCut z n - 3 * (oneSeq * (mobiusCut z)^2) n +
      (oneSeq^2 * (mobiusCut z)^3) n

private theorem cutoff_mul (z n : ℕ) (hn : n ≤ z) :
    (oneSeq * mobiusCut z) n = (1 : ArithmeticFunction ℤ) n := by
  rw [← ArithmeticFunction.coe_zeta_mul_moebius]
  unfold oneSeq
  simp only [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro ab hab
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hab).1
  have habpos := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hab
  have hle : ab.2 ≤ n := by
    calc
      ab.2 = 1 * ab.2 := by simp
      _ ≤ ab.1 * ab.2 := Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero habpos)
      _ = n := hprod
  simp [mobiusCut, hle.trans hn]

private theorem mul_support {f g : ArithmeticFunction ℤ} {X Y n : ℕ}
    (hf : ∀ j ≤ X, f j = 0) (hg : ∀ j ≤ Y, g j = 0) (hn : n ≤ X*Y) :
    (f*g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro ab hab
  by_cases ha : ab.1 ≤ X
  · simp [hf _ ha]
  · by_cases hb : ab.2 ≤ Y
    · simp [hg _ hb]
    · have hprod := (Nat.mem_divisorsAntidiagonal.mp hab).1
      have hmono := Nat.mul_le_mul (show X+1 ≤ ab.1 by omega) (show Y+1 ≤ ab.2 by omega)
      nlinarith

private theorem coefficient_zero {f g : ArithmeticFunction ℤ} {n : ℕ}
    (hg : ∀ j ≤ n, g j = 0) : (f*g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro ab hab
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hab).1
  have habpos := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hab
  have hle : ab.2 ≤ n := by
    calc
      ab.2 = 1 * ab.2 := by simp
      _ ≤ ab.1 * ab.2 := Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero habpos)
      _ = n := hprod
  simp [hg _ hle]

theorem heathBrownThree : HB3Spec := by
  intro z n _ hn
  let A : ArithmeticFunction ℤ := 1 - oneSeq * mobiusCut z
  have hA : ∀ j ≤ z, A j = 0 := by
    intro j hj
    simp [A, cutoff_mul z j hj]
  have hA2 : ∀ j ≤ z*z, (A*A) j = 0 := fun j hj => mul_support hA hA hj
  have hA3 : ∀ j ≤ n, (A^3) j = 0 := by
    intro j hj
    have h : j ≤ (z*z)*z := (by simpa [pow_succ, pow_two] using hj.trans hn)
    rw [show A ^ 3 = (A * A) * A by ring]
    exact mul_support hA2 hA h
  have hz : ArithmeticFunction.moebius * oneSeq = 1 := by
    rw [mul_comm]
    exact ArithmeticFunction.coe_zeta_mul_moebius
  have hp : ArithmeticFunction.moebius * (1 - A^3) =
      (3 : ℕ) • mobiusCut z - (3 : ℕ) • (oneSeq * (mobiusCut z)^2) +
        oneSeq^2 * (mobiusCut z)^3 := by
    calc
      _ = (ArithmeticFunction.moebius * oneSeq) *
          ((3 : ℕ) • mobiusCut z - (3 : ℕ) • (oneSeq * (mobiusCut z)^2) +
            oneSeq^2 * (mobiusCut z)^3) := by
        dsimp [A]
        simp only [nsmul_eq_mul]
        ring
      _ = _ := by rw [hz, one_mul]
  have he := congrArg (fun f : ArithmeticFunction ℤ => f n) hp
  rw [mul_sub, mul_one] at he
  have hthree (f : ArithmeticFunction ℤ) : (3 : ℕ) • f = f + f + f := by abel
  rw [hthree, hthree] at he
  simp only [sub_apply, add_apply] at he
  rw [coefficient_zero hA3, sub_zero] at he
  linarith

end FareyGoldbach.HorocycleMoebiusBalanced.HeathBrown

open scoped BigOperators
noncomputable section

namespace FareyGoldbach.HorocycleMoebiusBalanced.Dyadic

/-- The first moment of a convergent geometric series bounds every finite subsum. -/
theorem geometric_first_moment (R : Finset ℕ) {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    (∑ e ∈ R, ((e : ℝ) + 1) * x ^ e) ≤ (1 - x)⁻¹ ^ 2 := by
  have hx : ‖x‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hx₀]
  have hs : HasSum (fun n : ℕ => ((n : ℝ) + 1) * x ^ n) (1 / (1 - x) ^ 2) := by
    simpa only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one] using
      hasSum_choose_mul_geometric_of_norm_lt_one 1 hx
  calc
    (∑ e ∈ R, ((e : ℝ) + 1) * x ^ e) ≤ ∑' e : ℕ, ((e : ℝ) + 1) * x ^ e :=
      hs.summable.sum_le_tsum R (fun _ _ => by positivity)
    _ = (1 - x)⁻¹ ^ 2 := by rw [hs.tsum_eq, one_div, inv_pow]

theorem dyadic_first_moment (R : Finset ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (∑ e ∈ R, ((e : ℝ) + 1) * ((2 : ℝ) ^ (-δ)) ^ e) ≤ (1 - (2 : ℝ) ^ (-δ))⁻¹ ^ 2 :=
  geometric_first_moment R (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hδ))

private theorem dyadic_power (δ : ℝ) (e : ℕ) :
    ((2 : ℝ) ^ e) ^ (-δ) = ((2 : ℝ) ^ (-δ)) ^ e := by
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm,
    Real.rpow_mul_natCast (by norm_num)]

/-- The density in the highest occupied block preserves the logarithm in the dyadic sum. -/
theorem stratified_density (R : Finset ℕ) (density : ℕ → ℝ) {δ P : ℝ}
    (hδ : 0 < δ) (hP : 1 < P)
    (hDensity : ∀ e ∈ R, density e ≤ ((e : ℝ) + 1) * Real.log 2 / Real.log P) :
    (∑ e ∈ R, density e * ((2 : ℝ) ^ e) ^ (-δ)) ≤
      Real.log 2 / (Real.log P * (1 - (2 : ℝ) ^ (-δ)) ^ 2) := by
  have hScale : 0 ≤ Real.log 2 / Real.log P :=
    div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos hP).le
  calc
    (∑ e ∈ R, density e * ((2 : ℝ) ^ e) ^ (-δ)) ≤
        ∑ e ∈ R, (Real.log 2 / Real.log P) * (((e : ℝ) + 1) * ((2 : ℝ) ^ (-δ)) ^ e) := by
      apply Finset.sum_le_sum
      intro e he
      rw [dyadic_power]
      calc
        density e * ((2 : ℝ) ^ (-δ)) ^ e ≤
            (((e : ℝ) + 1) * Real.log 2 / Real.log P) * ((2 : ℝ) ^ (-δ)) ^ e :=
          mul_le_mul_of_nonneg_right (hDensity e he) (by positivity)
        _ = _ := by ring
    _ = (Real.log 2 / Real.log P) * ∑ e ∈ R, ((e : ℝ) + 1) * ((2 : ℝ) ^ (-δ)) ^ e :=
      by rw [Finset.mul_sum]
    _ ≤ (Real.log 2 / Real.log P) * (1 - (2 : ℝ) ^ (-δ))⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left (dyadic_first_moment R hδ) hScale
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]; ring

theorem stratified_density_pow (R : Finset ℕ) (density : ℕ → ℝ) {δ P : ℝ}
    (hδ : 0 < δ) (hP : 1 < P)
    (hDensity : ∀ e ∈ R, density e ≤ ((e : ℝ) + 1) * Real.log 2 / Real.log P) :
    (∑ e ∈ R, density e * ((2 : ℝ) ^ (-δ)) ^ e) ≤
      Real.log 2 / (Real.log P * (1 - (2 : ℝ) ^ (-δ)) ^ 2) := by
  simpa only [dyadic_power] using stratified_density R density hδ hP hDensity

/-- Any fixed positive power saving pays for a single logarithm, with an explicit constant. -/
theorem power_pays_for_log {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) :
    q ^ (-δ) ≤ δ⁻¹ / Real.log q := by
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hqδ : 0 < q ^ δ := Real.rpow_pos_of_pos hq₀ _
  have hlog : 0 < Real.log q := Real.log_pos hq
  rw [Real.rpow_neg hq₀.le, le_div_iff₀ hlog, ← div_eq_inv_mul, div_le_iff₀ hqδ]
  simpa only [div_eq_mul_inv, mul_comm] using Real.log_le_rpow_div hq₀.le hδ

theorem selberg_support_exponent {C β ρ κ : ℝ}
    (hC : 0 ≤ C) (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (hκ : κ ≤ 1)
    (hbudget : (9 * C / 8 + 2) * β + (2 * C + 2) * ρ < κ / 2) :
    0 < 1 - 2 * ρ - β := by
  nlinarith [mul_nonneg hC hβ, mul_nonneg hC hρ]

/-- The support-squared count can be absorbed into the main first-factor bound. -/
theorem selberg_support_absorption {q β ρ R : ℝ}
    (hq : 1 < q) (hβ : 0 < β) (hδ : 0 < 1 - 2 * ρ - β)
    (hR₁ : 1 ≤ R) (hRP : R ≤ q ^ β) (hP : 2 ≤ q ^ β) :
    q ^ (2 * ρ) ≤ (β / ((1 - 2 * ρ - β) * Real.log 2)) *
      ((q / R) * min 1 (Real.log (2 * R) / Real.log (q ^ β))) := by
  let δ : ℝ := 1 - 2 * ρ - β
  have hd : 0 < δ := hδ
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  have hp₀ : 0 < q ^ β := Real.rpow_pos_of_pos hq₀ _
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hlogP : 0 < Real.log (q ^ β) := Real.log_pos (by linarith)
  have hD : Real.log 2 / Real.log (q ^ β) ≤
      min 1 (Real.log (2 * R) / Real.log (q ^ β)) := by
    refine le_min ((div_le_one hlogP).2 (Real.log_le_log (by norm_num) hP)) ?_
    exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by linarith)) hlogP.le
  have hp : q ^ (1 - β) ≤ q / R := by
    rw [Real.rpow_sub hq₀, Real.rpow_one]
    exact div_le_div_of_nonneg_left hq₀.le hR₀ hRP
  calc
    q ^ (2 * ρ) = q ^ (1 - β) * q ^ (-δ) := by
      rw [← Real.rpow_add hq₀]
      congr 1
      unfold δ
      ring
    _ ≤ (q / R) * (δ⁻¹ / Real.log q) :=
      mul_le_mul hp (power_pays_for_log hq hd) (by positivity) (by positivity)
    _ = (β / (δ * Real.log 2)) * ((q / R) * (Real.log 2 / Real.log (q ^ β))) := by
      rw [Real.log_rpow hq₀]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hD (by positivity)) (by positivity)

/-- The same Selberg weight can be retained in both Cauchy–Schwarz factors. -/
theorem selberg_bilateral {ι : Type*} {active full : Finset ι}
    (hsub : active ⊆ full) (s f g : ι → ℝ)
    (hs : ∀ i ∈ full, 0 ≤ s i) (hs₁ : ∀ i ∈ active, s i = 1) :
    (∑ i ∈ active, f i * g i) ≤
      Real.sqrt (∑ i ∈ full, s i * f i ^ 2) *
        Real.sqrt (∑ i ∈ full, s i * g i ^ 2) := by
  have hBound (a : ι → ℝ) :
      (∑ i ∈ active, a i ^ 2) ≤ ∑ i ∈ full, s i * a i ^ 2 := by
    calc
      (∑ i ∈ active, a i ^ 2) = ∑ i ∈ active, s i * a i ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hs₁ i hi, one_mul]
      _ ≤ ∑ i ∈ full, s i * a i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun i hi _ => mul_nonneg (hs i hi) (sq_nonneg _))
  exact (Real.sum_mul_le_sqrt_mul_sqrt active f g).trans
    (mul_le_mul (Real.sqrt_le_sqrt (hBound f)) (Real.sqrt_le_sqrt (hBound g))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end FareyGoldbach.HorocycleMoebiusBalanced.Dyadic

namespace FareyGoldbach.HorocycleMoebiusBalanced.Exponents.Rational

def shortSaving (gamma : ℚ) : ℚ := min (gamma / 2) ((25 - 167 * gamma) / 128)

theorem shortSaving_pos (gamma : ℚ) :
    0 < shortSaving gamma ↔ 0 < gamma ∧ gamma < 25 / 167 := by
  rw [shortSaving, lt_min_iff]
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith

theorem shortSaving_peak (gamma : ℚ) : shortSaving gamma ≤ 25 / 462 := by
  by_cases h : gamma ≤ 25 / 231
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem shortSaving_peak_iff (gamma : ℚ) :
    shortSaving gamma = 25 / 462 ↔ gamma = 25 / 231 := by
  constructor
  · intro h
    have h1 : shortSaving gamma ≤ gamma / 2 := min_le_left _ _
    have h2 : shortSaving gamma ≤ (25 - 167 * gamma) / 128 := min_le_right _ _
    linarith
  · rintro rfl
    norm_num [shortSaving]

theorem shortSaving_one_eighth : shortSaving (1 / 8) = 33 / 1024 := by
  norm_num [shortSaving]

theorem smoothSaving_pos (d : ℚ) (h0 : 0 < d) (h1 : 2 * d < 25 / 167) :
    0 < min (d / 2) ((25 - 334 * d) / 128) := by
  rw [lt_min_iff]
  constructor <;> linarith

theorem thetaThresholds :
    (1 - 2 * (7 / 64 : ℚ)) / (5 + 2 * (7 / 64 : ℚ)) = 25 / 167 ∧
    (1 - 2 * (7 / 64 : ℚ)) / (7 + 2 * (7 / 64 : ℚ)) = 25 / 231 := by
  norm_num

theorem samplingLedger (κ C ξ beta rho : ℚ)
    (h : (9 * C / 8 + 2) * beta + (2 * C + 2) * rho < κ / 2)
    (hx : C * ξ < κ / 4) :
    -κ + C * ξ + (9 * C / 8 + 2) * beta + (2 * C + 2) * rho < - κ / 4 := by
  linarith

theorem doubleResidueLedger (κ C rho : ℚ)
    (h : (2 * C + 4) * rho < κ / 2) :
    -κ + (2 * C + 4) * rho < - κ / 2 := by
  linarith

theorem markovLedger (k C₀ beta rho : ℚ) (hk : k ≤ 2)
    (hb : 0 ≤ C₀ * beta) (hr : 0 < rho) (h : 4 * C₀ * beta < rho) :
    k * C₀ * beta / rho < 1 / 2 := by
  apply (div_lt_iff₀ hr).2
  calc
    k * C₀ * beta = k * (C₀ * beta) := by ring
    _ ≤ 2 * (C₀ * beta) := mul_le_mul_of_nonneg_right hk hb
    _ < 1 / 2 * rho := by linarith

end FareyGoldbach.HorocycleMoebiusBalanced.Exponents.Rational

open scoped BigOperators
noncomputable section
namespace FareyGoldbach.HorocycleMoebiusBalanced.Exponents

def theta : ℝ := 7 / 64
def shortSaving (γ : ℝ) : ℝ := min (γ / 2) ((25 - 167 * γ) / 128)

theorem thetaThresholds :
    (1 - 2 * theta) / (5 + 2 * theta) = 25 / 167 ∧
    (1 - 2 * theta) / (7 + 2 * theta) = 25 / 231 := by
  norm_num [theta]

theorem shortSaving_pos (γ : ℝ) :
    0 < shortSaving γ ↔ 0 < γ ∧ γ < 25 / 167 := by
  rw [shortSaving, lt_min_iff]
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith

theorem shortSaving_spectral_ledger (γ : ℝ) :
    shortSaving γ = min (γ/2) (3/2 - (5/4 + theta/2) * (1+γ)) := by
  unfold shortSaving theta
  congr 1
  ring

theorem shortSaving_peak (γ : ℝ) : shortSaving γ ≤ 25 / 462 := by
  by_cases h : γ ≤ 25 / 231
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem shortSaving_peak_iff (γ : ℝ) :
    shortSaving γ = 25 / 462 ↔ γ = 25 / 231 := by
  constructor
  · intro h
    have h1 : shortSaving γ ≤ γ / 2 := min_le_left _ _
    have h2 : shortSaving γ ≤ (25 - 167 * γ) / 128 := min_le_right _ _
    linarith
  · rintro rfl
    norm_num [shortSaving]

theorem shortSaving_one_eighth : shortSaving (1 / 8) = 33 / 1024 := by
  norm_num [shortSaving]

theorem longSmoothSaving (γ : ℝ) (h : 1 / 2 < γ) :
    0 < γ - 1 / 2 ∧ (2 - γ) = 3 / 2 - (γ - 1 / 2) := by
  constructor <;> linarith

theorem stripSaving (γ ϑ : ℝ) (hγ : 0 < γ ∧ γ < 25/167) (hϑ : 0 < ϑ) :
    0 < min (shortSaving γ) ϑ := lt_min ((shortSaving_pos γ).2 hγ) hϑ

theorem smoothPartSaving (d γ : ℝ) (hd : 0 < d) (hmax : 2*d < 25/167)
    (hlo : d ≤ γ) (hhi : γ ≤ 2*d) :
    0 < min (d/2) ((25-334*d)/128) ∧
      min (d/2) ((25-334*d)/128) ≤ shortSaving γ := by
  constructor
  · rw [lt_min_iff]
    constructor <;> linarith
  · exact min_le_min (by linarith) (by linarith)

theorem stratified_error_exponent (κ C ξ β ρ : ℝ)
    (h : (9*C/8+2)*β + (2*C+2)*ρ < κ/2) (hx : C*ξ < κ/4) :
    -κ + C*ξ + (9*C/8+2)*β + (2*C+2)*ρ < -κ/4 := by
  linarith

theorem two_residue_error_exponent (κ C ρ : ℝ) (h : (2*C+4)*ρ < κ/2) :
    -κ+(2*C+4)*ρ < -κ/2 := by
  linarith

theorem markov_half (k C₀ β ρ : ℝ) (hk : k ≤ 2)
    (hb : 0 ≤ C₀*β) (hr : 0 < ρ) (h : 4*C₀*β < ρ) :
    k*C₀*β/ρ < 1/2 := by
  apply (div_lt_iff₀ hr).2
  calc
    k*C₀*β = k*(C₀*β) := by ring
    _ ≤ 2*(C₀*β) := mul_le_mul_of_nonneg_right hk hb
    _ < 1/2*ρ := by linarith

/-- The primitive-level density term after the embedded oldform norm ratio. -/
theorem oldform_density (a d' e N L L₀ J : ℝ) (ha : 0 ≤ a) (haj : a ≤ J)
    (hd : 1 ≤ d') (he : 1 ≤ e) (_hN : 0 ≤ N) (hL : 0 < L) (hL₀ : 0 < L₀) :
    (L₀/L) * (a*d') * (N/(d'*e)) * (N/(d'*e*L₀)) =
      a*N^2/(L*d'*e^2) ∧
    a*N^2/(L*d'*e^2) ≤ J*N^2/L := by
  have hd0 : 0 < d' := by linarith
  have he0 : 0 < e := by linarith
  constructor
  · field_simp
  · have hden : L ≤ L*d'*e^2 := by
      have hsq : 1 ≤ e^2 := by nlinarith
      calc
        L ≤ L*d' := by nlinarith
        _ ≤ L*d'*e^2 := by nlinarith [mul_nonneg (mul_nonneg hL.le hd0.le) (sub_nonneg.mpr hsq)]
    exact (div_le_div_of_nonneg_left (mul_nonneg ha (sq_nonneg N)) hL hden).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right haj (sq_nonneg N)) hL.le)

theorem rescaleMoment (q B x y : ℝ) (hq : 0 < q) (hB : 0 < B) :
    (q/B)*(q^x*B^y) = q^(1+x)*B^(y-1) := by
  rw [Real.rpow_add hq, Real.rpow_sub hB, Real.rpow_one, Real.rpow_one]
  ring

theorem squareRootMoment (q B x y : ℝ) (hq : 0 < q) (hB : 0 < B) :
    Real.sqrt ((q/B)*(q^x*B^y)) = q^((1+x)/2)*B^((y-1)/2) := by
  rw [rescaleMoment q B x y hq hB, Real.sqrt_eq_rpow,
    Real.mul_rpow (Real.rpow_nonneg hq.le _) (Real.rpow_nonneg hB.le _),
    ← Real.rpow_mul hq.le, ← Real.rpow_mul hB.le]
  simp only [div_eq_mul_inv, one_mul]

theorem cusp_moment_scale (q B : ℝ) (hq : 0 < q) (hB : 0 < B) :
    Real.sqrt ((q/B)*(q^(3/2+theta)*B^(7/2+theta))) =
      q^(5/4+theta/2)*B^(5/4+theta/2) := by
  rw [squareRootMoment q B _ _ hq hB]
  congr 1 <;> congr 1 <;> ring

theorem continuous_moment_scale (q B : ℝ) (hq : 0 < q) (hB : 0 < B) :
    Real.sqrt ((q/B)*(q^(3/2 : ℝ)*B^(7/2 : ℝ))) =
      q^(5/4 : ℝ)*B^(5/4 : ℝ) := by
  rw [squareRootMoment q B _ _ hq hB]
  norm_num

theorem ramanujan_moment_scale (q B : ℝ) (hq : 0 < q) (hB : 0 < B) :
    Real.sqrt ((q/B)*(q^(3/2 : ℝ)*B^(3 : ℝ))) =
      q^(5/4 : ℝ)*B := by
  rw [squareRootMoment q B _ _ hq hB]
  norm_num

theorem diagonal_moment_scale (q B : ℝ) (hq : 0 < q) (hB : 0 < B) :
    Real.sqrt ((q/B)*(q^(2 : ℝ)*B^(0 : ℝ))) =
      q^(3/2 : ℝ)*B^(-1/2 : ℝ) := by
  rw [squareRootMoment q B _ _ hq hB]
  norm_num

/-- Positive real bases with their real logarithms, as in the Mellin profile. -/
def mellinPow (x : ℝ) (w : ℂ) : ℂ := Complex.exp ((Real.log x : ℂ) * w)

theorem mellin_scale (q : ℝ) (hq : 0 < q) (w : ℂ) :
    mellinPow (q/Real.pi) w * mellinPow (Real.sqrt q) (-2*w) =
      mellinPow Real.pi (-w) := by
  rw [mellinPow, mellinPow, mellinPow, ← Complex.exp_add,
    Real.log_div hq.ne' Real.pi_pos.ne', Real.log_sqrt hq.le]
  push_cast
  congr 1
  ring

theorem local_tile_scale (q η : ℝ) (hq : 1 < q) :
    q^(-(1/2+η)) * (Real.sqrt q)⁻¹ * (Real.sqrt q/q) *
        (q^(3/2 : ℝ)/Real.log q) = q^(-η)/Real.log q := by
  have hq0 : 0 < q := by linarith
  have hm : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq0).ne'
  calc
    _ = (q^(-(1/2+η))*q^(3/2 : ℝ)/q)/Real.log q := by field_simp
    _ = _ := by
      rw [← Real.rpow_add hq0]
      have he : q^(-(1/2+η)+3/2) / q = q^(-η) := by
        calc
          _ = q^(-(1/2+η)+3/2) / q^(1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by
            rw [← Real.rpow_sub hq0]
            congr 1
            ring
      rw [he]

end FareyGoldbach.HorocycleMoebiusBalanced.Exponents

namespace FareyGoldbach.HorocycleMoebiusBalanced.Characters

/-- Periodization of a reduced residue and an integer translate. -/
def periodization (q : ℕ) [NeZero q] : Fin q × ℤ ≃ ℤ :=
  (Equiv.prodComm (Fin q) ℤ).trans
    ((Equiv.neg ℤ).prodCongr (Equiv.refl (Fin q)) |>.trans (Int.divModEquiv q).symm)

theorem periodization_apply (q : ℕ) [NeZero q] (t : Fin q) (k : ℤ) :
    periodization q (t,k) = (t.val : ℤ) - (q : ℤ)*k := by
  change -k * (q : ℤ) + (t.val : ℤ) = _
  ring

theorem local_periodization (q : ℕ) [NeZero q] :
    Function.Bijective (fun tk : Fin q × ℤ => (tk.1.val : ℤ) - (q : ℤ)*tk.2) := by
  have h : (⇑(periodization q)) = fun tk : Fin q × ℤ => (tk.1.val : ℤ) - (q : ℤ)*tk.2 := by
    funext tk
    rcases tk with ⟨t,k⟩
    exact periodization_apply q t k
  rw [← h]
  exact (periodization q).bijective

end FareyGoldbach.HorocycleMoebiusBalanced.Characters

open scoped BigOperators
open MeasureTheory
noncomputable section

namespace FareyGoldbach.HorocycleMoebiusBalanced.Interfaces

/-! The fields below describe analytic inputs. No proof of an automorphic or
horocycle estimate is asserted by a finite certificate. -/

def siegel_mean {Φ X : Type*} [MeasurableSpace X]
    (φ : Φ → (ℝ × ℝ) → ℂ) (transform : Φ → X → ℂ) (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ test, Integrable (transform test) μ ∧
    (∫ x, transform test x ∂μ) = ∫ v, φ test v

open scoped Classical in
def cusp_cutoffs {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (sample : ℕ → ℕ → X) (shortest : X → ℝ) (F : X → ℂ)
    (G : ℝ → X → ℂ) (envelope : ℝ → X → ℝ)
    (comparison : ℝ → ℝ → X → ℝ)
    (complexNorm : ℕ → (X → ℂ) → ℝ) (realNorm : ℕ → (X → ℝ) → ℝ)
    (compactSmoothComplex : (X → ℂ) → Prop) (compactSmoothReal : (X → ℝ) → Prop)
    (T₀ C : ℝ) (derivativeConst derivativePower : ℕ → ℝ) : Prop :=
  (∀ u : ℝ, 0 < u → u ≤ 1 → (μ {x | shortest x ≤ u}).toReal ≤ C*u^2) ∧
  (∀ q : ℕ, q.Prime → ∀ u : ℝ, 0 < u → u ≤ 1 →
    (if (q : ℝ)^(-1/2 : ℝ) ≤ u
      then (((Finset.range q).filter (fun t => shortest (sample q t) ≤ u)).card : ℝ) ≤
        C*q*u^2
      else ((Finset.range q).filter (fun t => shortest (sample q t) ≤ u)).card = 0)) ∧
  (∀ T U : ℝ, T₀ ≤ U → U ≤ T →
    compactSmoothComplex (G T) ∧ compactSmoothReal (envelope T) ∧
    compactSmoothReal (comparison U T) ∧
    Integrable (G T) μ ∧ Integrable (envelope T) μ ∧ Integrable (comparison U T) μ ∧
    (∫ x, G T x ∂μ) = 0 ∧
    (∀ x, ‖G T x‖ ≤ C*T ∧ ‖G T x‖ ≤ envelope T x ∧
      ‖G T x - G U x‖ ≤ comparison U T x) ∧
    (∫ x, ‖G T x‖ ∂μ) ≤ C ∧
    (∫ x, envelope T x ∂μ) ≤ C ∧
    (∫ x, comparison U T x ∂μ) ≤ C/U ∧
    (∀ j : ℕ, complexNorm j (G T) ≤ derivativeConst j*T^(derivativePower j) ∧
      realNorm j (envelope T) ≤ derivativeConst j*T^(derivativePower j) ∧
      realNorm j (comparison U T) ≤ derivativeConst j*T^(derivativePower j)) ∧
    (∀ q : ℕ, q.Prime → (∑ t ∈ Finset.range q, ‖F (sample q t) - G T (sample q t)‖) ≤ C*q/T))

def hecke_pairing {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)
    (pair : ℕ → ℕ → (X → ℂ) → Y → ℂ)
    (op translate : ℕ → ℕ → (X → ℂ) → X → ℂ) (degree : ℕ → ℕ → ℕ)
    (C : ℝ) : Prop :=
  ∀ p r : ℕ, p.Prime → r.Prime → p ≠ r → degree p r = (p+1)*(r+1) ∧
    ∀ g : X → ℂ, Integrable g μ → MemLp g 2 μ → (∫ z, g z ∂μ) = 0 →
      (∫ y, pair p r g y ∂ν) =
        (∫ z, g z * star (op p r (translate p r g) z) ∂μ) ∧
      (∫ z, translate p r g z ∂μ) = 0 ∧
      (∫ z, ‖translate p r g z‖^2 ∂μ) = (∫ z, ‖g z‖^2 ∂μ) ∧
      Real.sqrt (∫ z, ‖op p r (translate p r g) z‖^2 ∂μ) ≤
        C*((p*r : ℕ) : ℝ)^(-1/2 + 7/64 : ℝ)*Real.sqrt (∫ z, ‖g z‖^2 ∂μ)

def progressionSum {X : Type*} (point : ℕ → ℕ → ℤ → X)
    (q level h ell J : ℕ) (m₀ : ℤ) (Φ : X → ℂ) : ℂ :=
  ∑ j ∈ Finset.range J, Φ (point q level ((h : ℤ)*(m₀ + (ell : ℤ)*j)))

theorem progression_empty {X : Type*} (point : ℕ → ℕ → ℤ → X)
    (q level h ell : ℕ) (m₀ : ℤ) (Φ : X → ℂ) :
    progressionSum point q level h ell 0 m₀ Φ = 0 := by
  simp [progressionSum]

def admissibleLevel (N : ℕ) : Prop :=
  N = 1 ∨ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 2 < p ∧ 2 < r ∧ p ≠ r ∧ N = p*r

/-- The quantitative sharp progression input on the base or the intermediate
congruence quotient. For a nonempty progression the rebasing certificate is
`Matrices.progression_rebase_stride`. An empty progression is
`progression_empty`. -/
def kl_sharp_progression {X : Type*} (point : ℕ → ℕ → ℤ → X)
    (mean : ℕ → (X → ℂ) → ℂ) (smoothCompact : ℕ → (X → ℂ) → Prop)
    (norm₀ : (X → ℂ) → ℝ) (C κ exponent : ℝ) : Prop :=
  0 < κ ∧ ∀ (q N h ell J : ℕ) (m₀ : ℤ) (Φ : X → ℂ),
    q.Prime → 2 < q → admissibleLevel N → smoothCompact N Φ →
    0 < h → 0 < ell → 1 ≤ J → J ≤ q →
      ‖progressionSum point q N h ell J m₀ Φ - (J : ℂ)*mean N Φ‖ ≤
        C*(q : ℝ)^(1-κ)*((h*ell : ℕ) : ℝ)^exponent*(N : ℝ)^(3/2 : ℝ)*norm₀ Φ

open scoped Classical in
def mertens_sieve_support (C₀ c C : ℝ) : Prop :=
  ∀ P : ℕ, 2 ≤ P →
    let ps := (Finset.range (P+1)).filter Nat.Prime
    (∑ p ∈ ps, Real.log p/p) ≤ C₀*Real.log P ∧
    c/Real.log P ≤ ∏ p ∈ ps, (1-1/(p : ℝ)) ∧
    (∏ p ∈ ps, (1-1/(p : ℝ))) ≤ C/Real.log P

open scoped Classical in
def residue_poisson_and_tails {Φ : Type*} (test transform : Φ → ℝ → ℂ)
    (scale : Φ → ℝ) (seminorm : ℕ → Φ → ℝ)
    (e : ℝ → ℂ) : Prop :=
  ∀ φ, 0 < scale φ →
    (∀ (c : ℕ) (b : ℤ), 1 ≤ c →
      Summable (fun n : ℤ => if (c : ℤ) ∣ n-b then test φ n else 0) ∧
      Summable (fun k : ℤ => transform φ ((k : ℝ)/c)*e ((k : ℝ)*b/c)) ∧
      (∑' n : ℤ, if (c : ℤ) ∣ n-b then test φ n else 0) =
        (c : ℂ)⁻¹ * ∑' k : ℤ, transform φ ((k : ℝ)/c)*e ((k : ℝ)*b/c)) ∧
    ∀ (D : ℕ) (x : ℝ), ‖transform φ x‖ ≤
      seminorm D φ * scale φ * (1+scale φ*|x|)^(-(D : ℝ))

def signed_inverse_kuznetsov {Test : Type*}
    (geo maass hol eisen : ℕ → ℕ → ℕ → ℤ → Test → ℂ) : Prop :=
  ∀ (r v m n : ℕ) (s : ℤ) (test : Test), 0 < r → 0 < v → r.Coprime v →
    0 < m → 0 < n → (s = 1 ∨ s = -1) →
    geo r v m (s*n) test = maass r v m (s*n) test + eisen r v m (s*n) test +
      (if s = 1 then hol r v m (s*n) test else 0)

open scoped Classical in
def bessel_transforms {Test : Type*}
    (scale : Test → ℝ) (wellScaled : Test → Prop)
    (frequency : Test → ℝ × ℝ) (fixedSeminorms : ℕ → Test → ℝ) (theta : ℝ)
    (maass : Test → ℂ → ℂ) (hol : Test → ℕ → ℂ) : Prop :=
  ∀ (test : Test) (D : ℕ),
    let Y := scale test
    let decay := fixedSeminorms D test *
      (1 + |(frequency test).1| + |(frequency test).2|)^(-(D : ℝ))
    wellScaled test → 0 < Y →
    (∀ t : ℝ, |t| ≤ 1 → ‖maass test t‖ ≤ decay*(1+|Real.log Y|)) ∧
    (∀ t : ℝ, 1 ≤ |t| → ‖maass test t‖ ≤
      decay*(1+Y)*(1+|t|)^(-5/2 : ℝ)) ∧
    (∀ k : ℕ, 2 ≤ k → ‖hol test k‖ ≤
      decay*(1+Y)*(1+(k : ℝ))^(-5/2 : ℝ)) ∧
    (∀ t : ℝ, |t| ≤ theta → ‖maass test ((t : ℂ)*Complex.I)‖ ≤
      decay*(1+|Real.log Y|)*max 1 (Y^(-2*theta)))

def supportedDyadic (N : ℝ) (A : Finset ℕ) : Prop :=
  ∀ n ∈ A, 0 < n ∧ N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*N

def di_unshifted {Form : Type*} (window : ℕ → ℝ → Finset Form)
    (coeff : ℕ → Form → ℕ → ℂ) (constant : ℝ → ℝ) : Prop :=
  ∀ (L₀ : ℕ) (N T ε : ℝ) (A : Finset ℕ) (c : ℕ → ℂ),
    0 < L₀ → 1/2 ≤ N → 1 ≤ T → 0 < ε → supportedDyadic N A →
      (∑ f ∈ window L₀ T, ‖∑ n ∈ A, c n * coeff L₀ f n‖^2) ≤
        constant ε*((L₀ : ℝ)*N*(1+T))^ε*((1+T)^2+N/L₀)*(∑ n ∈ A, ‖c n‖^2)

def bm_stretch_atkin_lehner {Form : Type*} (window : ℕ → ℝ → Finset Form)
    (base stretchAt cusp : ℕ → Form → ℕ → ℂ) (basisCoeff : ℕ → ℕ → ℕ → ℂ)
    (embedding : ℕ → ℕ → ℝ) (constant : ℝ → ℝ) : Prop :=
  (∀ (L₀ L d n : ℕ) (f : Form), 0 < L₀ → 0 < L → L₀ ∣ L → d ∣ L/L₀ → 0 < d →
    stretchAt d f n = if d ∣ n then (Real.sqrt d : ℂ)*base L₀ f (n/d) else 0) ∧
  (∀ (L₀ L d : ℕ) (ε : ℝ), 0 < L₀ → 0 < L → L₀ ∣ L → d ∣ L/L₀ → 0 < ε →
    ‖basisCoeff L₀ L d‖ ≤ constant ε * (L : ℝ)^ε ∧
    |embedding L₀ L| ≤ constant ε * (L : ℝ)^ε * Real.sqrt (L₀/L : ℝ)) ∧
  (∀ L v T (A : Finset ℕ) (c : ℕ → ℂ), 0 < L → 0 < v → v ∣ L →
    v.Coprime (L/v) →
    (∑ f ∈ window L T, ‖∑ n ∈ A, c n*cusp v f n‖^2) =
      ∑ f ∈ window L T, ‖∑ n ∈ A, c n*base L f n‖^2)

def kim_sarnak_parameters {Form : Type*} (maass holomorphic : ℕ → Form → Prop)
    (t : Form → ℂ) (eigenvalue : Form → ℕ → ℂ) (constant : ℝ → ℝ) : Prop :=
  (∀ (L : ℕ) (f : Form), 0 < L → maass L f →
    |(t f).im| ≤ 7/64 ∧ ∀ (n : ℕ) (ε : ℝ), 0 < n → 0 < ε →
      ‖eigenvalue f n‖ ≤ constant ε*(n : ℝ)^(7/64 + ε)) ∧
  (∀ (L : ℕ) (f : Form), 0 < L → holomorphic L f →
    ∀ (n : ℕ) (ε : ℝ), 0 < n → 0 < ε → ‖eigenvalue f n‖ ≤ constant ε*(n : ℝ)^ε)

def young_eisenstein {Datum : Type*} (basis : ℕ → Finset Datum)
    (G₀ : ℕ → Datum → ℕ) (normSq : ℕ → Datum → ℝ)
    (rhoInf : ℕ → Datum → ℝ → ℤ → ℂ) (rhoCusp : ℕ → ℕ → Datum → ℝ → ℤ → ℂ)
    (constant : ℝ → ℝ) : Prop :=
  (∀ L a, a ∈ basis L → normSq L a = 4*Real.pi*(Nat.totient (G₀ L a))) ∧
  (∀ (L : ℕ) (a : Datum) (n : ℤ), 0 < L → n ≠ 0 → a ∈ basis L →
    ContinuousAt (fun t => rhoInf L a t n) 0 ∧
    ∀ (v : ℕ), 0 < v → v ∣ L → v.Coprime (L/v) →
      ContinuousAt (fun t => rhoCusp L v a t n) 0) ∧
  ∀ (L : ℕ) (t : ℝ) (n : ℤ) (ε : ℝ), 0 < L → n ≠ 0 → 0 < ε →
    let bound := constant ε*((L : ℝ)*n.natAbs*(2+|t|))^ε*
      (Nat.gcd n.natAbs L : ℝ)/L
    (∑ a ∈ basis L, ‖rhoInf L a t n‖^2) ≤ bound ∧
    ∀ (v : ℕ), 0 < v → v ∣ L → v.Coprime (L/v) →
      (∑ a ∈ basis L, ‖rhoCusp L v a t n‖^2) ≤ bound

def divisor_ramanujan_weil (τ : ℕ → ℕ → ℕ) (ram : ℕ → ℤ → ℂ)
    (kl : ℕ → ℤ → ℤ → ℂ) (constant : ℕ → ℝ → ℝ) : Prop :=
  (∀ k n ε, 0 < k → 0 < n → 0 < ε →
    (τ k n : ℝ) ≤ constant k ε*(n : ℝ)^ε) ∧
  (∀ (c : ℕ) (n : ℤ), 0 < c → ‖ram c n‖ ≤
    ∑ d ∈ (Nat.gcd c n.natAbs).divisors, (d : ℝ)) ∧
  ∀ (c : ℕ) (m n : ℤ), 0 < c →
    ‖kl c m n‖ ≤ τ 2 c * Real.sqrt c * Real.sqrt (Nat.gcd (Nat.gcd m.natAbs n.natAbs) c)

open scoped Classical in
def perron_cutoff (approx : ℝ → ℝ → ℝ → ℂ) (C : ℝ) : Prop :=
  ∀ (q a b : ℕ) (k : ℤ), 1 < q → 0 < a → 0 < b →
    q/2 ≤ a*b → a*b ≤ 2*q →
      ‖approx ((q : ℝ)^6) ((k : ℝ)+1/2) (a*b) -
        (if (a*b : ℝ) ≤ (k : ℝ)+1/2 then 1 else 0)‖ ≤ C*(q : ℝ)^(-5 : ℝ)

def conditional_grh_comparison (reciprocal : ℕ → ℂ → ℂ) (C : ℝ → ℝ) : Prop :=
  ∀ (q : ℕ) (δ σ t : ℝ), Nat.Prime q → 0 < δ → δ < 1/4 →
    1/2+δ ≤ σ → σ ≤ 2 →
      ‖reciprocal q ((σ : ℂ)+(t : ℂ)*Complex.I)‖ ≤ C δ*((q : ℝ)*(2+|t|))^δ

def paper10_afe (direct reflected product multiplier : ℕ → ℕ → ℂ → ℂ → ℂ) : Prop :=
  ∀ (q parity : ℕ) (a b : ℂ), q.Prime → 2 < q → parity ≤ 1 →
    a.re = 1/2 → b.re = 1/2 →
    product q parity a b = direct q parity a b +
      multiplier q parity a b * reflected q parity (1-b) (1-a)

def paper10_scalar_transfer (scalar : ℕ → ℝ → ℂ) (discrepancy : ℕ → ℝ)
    (C : ℝ → ℝ → ℝ) : Prop :=
  ∀ (q : ℕ) (η ε : ℝ), q.Prime → 2 < q → 0 < η → η < 1/16 → 0 < ε →
    ‖(discrepancy q : ℂ) - (((q : ℝ)-2)/((q : ℝ)-1) *
      (2*q : ℝ)^(1+2*η) : ℝ) * scalar q η‖ ≤
      C η ε * (q : ℝ)^(1/2+η+ε)


/-- The raw growing-level sampling input, on the component containing the
basepoint. The sharp progression version also records the rebased period. -/
def kl_basepoint {X : Type*}
    (validLevel : ℕ → Prop) (smoothCompact : (X → ℂ) → Prop)
    (sample : ℕ → ℕ → X → ℕ → X) (mean : ℕ → X → (X → ℂ) → ℂ)
    (index : ℕ → ℕ) (inj : X → ℝ) (seminorm : ℕ → (X → ℂ) → ℝ)
    (j₀ : ℕ) (C c σ : ℝ) : Prop :=
  0 < σ ∧ 1 ≤ c ∧ ∀ (N J : ℕ) (x : X) (Φ : X → ℂ),
    validLevel N → 1 ≤ J → 0 < inj x → smoothCompact Φ →
      ‖(J : ℂ)⁻¹ * (∑ j ∈ Finset.range J, Φ (sample N J x j)) - mean N x Φ‖ ≤
        C * Real.sqrt (index N) * seminorm j₀ Φ * max 1 (inj x)^(-c) * (J : ℝ)^(-σ)

open scoped Classical in
def sharp_sieve_support (C₀ : ℝ) : Prop :=
  ∀ (P : ℕ) (Q β ρ q : ℝ) (k : ℕ) (ps : Finset ℕ) (g : ℕ → ℝ),
    1 < q → 2 ≤ P → 0 < β → 4*C₀*β < ρ → (P : ℝ) ≤ q^β → Q = q^ρ →
    (k = 1 ∨ k = 2) →
    (∀ p ∈ ps, p.Prime ∧ 3 ≤ p ∧ p ≤ P ∧ g p = (k : ℝ)/(p-k : ℕ)) →
      (∑ A ∈ ps.powerset, (∏ p ∈ A, g p))/2 ≤
        ∑ A ∈ ps.powerset.filter (fun (A : Finset ℕ) => (∏ p ∈ A, (p : ℝ)) ≤ Q),
          ∏ p ∈ A, g p

def euler_reciprocal (reciprocal : ℕ → ℝ → ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ (L : ℕ) (t ε : ℝ), 0 < L → 0 < ε →
    |reciprocal L t| ≤ C ε*((L : ℝ)*(2+|t|))^ε

def paper10_scalar_grh (grh : Prop) (scalar : ℕ → ℝ → ℂ)
    (C : ℝ → ℝ → ℝ) : Prop :=
  grh → ∀ (q : ℕ) (η ε : ℝ), q.Prime → 2 < q → 0 < η → η < 1/16 → 0 < ε →
    ‖scalar q η‖ ≤ C η ε * (q : ℝ)^(-2*η+ε)

def perron_and_conditional_comparison (grh : Prop) (approx : ℝ → ℝ → ℝ → ℂ)
    (reciprocal : ℕ → ℂ → ℂ) (C₁ : ℝ) (C₂ : ℝ → ℝ) : Prop :=
  perron_cutoff approx C₁ ∧ (grh → conditional_grh_comparison reciprocal C₂)

def paper10_afe_and_scalar_transfer (grh : Prop)
    (direct reflected product multiplier : ℕ → ℕ → ℂ → ℂ → ℂ)
    (scalar : ℕ → ℝ → ℂ) (discrepancy : ℕ → ℝ) (C₁ C₂ : ℝ → ℝ → ℝ) : Prop :=
  paper10_afe direct reflected product multiplier ∧
  (grh → paper10_scalar_transfer scalar discrepancy C₁) ∧ paper10_scalar_grh grh scalar C₂

end FareyGoldbach.HorocycleMoebiusBalanced.Interfaces

open scoped BigOperators
noncomputable section
namespace FareyGoldbach.HorocycleMoebiusBalanced.Moving

/-- The sampled sum after subtracting the Haar mean. -/
def centeredSum (I : Finset ℕ) (f : ℕ → ℂ) (F : ℕ → ℂ) (μ : ℂ) (h : ℕ) : ℂ :=
  ∑ d ∈ I, f d * (F (h*d) - μ)

def boundedMultiplicative (f : ℕ → ℂ) : Prop :=
  (∀ n, ‖f n‖ ≤ 1) ∧ ∀ m n, m.Coprime n → f (m*n) = f m*f n

def mobiusComplex (n : ℕ) : ℂ := ArithmeticFunction.moebius n

theorem mobius_bounded_multiplicative : boundedMultiplicative mobiusComplex := by
  constructor
  · intro n
    rw [mobiusComplex, Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  · intro m n h
    simp [mobiusComplex, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h]

/-- A block decomposition with the three separate costs from §3. The error
vectors are the unnormalized power errors; the common density is retained
in every block bound. -/
structure StratifiedLedger (q P C δ : ℝ) (S : ℂ) where
  blocks : Finset ℕ
  density : ℕ → ℝ
  tail : ℂ
  rough : ℂ
  height : ℕ → ℂ
  repeated : ℕ → ℂ
  prime : ℕ → ℂ
  errHeight : ℕ → ℝ
  errRepeated : ℕ → ℝ
  errPrime : ℕ → ℝ
  exact_sum : S = tail + rough + (∑ e ∈ blocks, (height e + repeated e + prime e))
  density_nonneg : ∀ e ∈ blocks, 0 ≤ density e
  density_le : ∀ e ∈ blocks, density e ≤ (((e : ℝ)+1)*Real.log 2)/Real.log P
  tail_bound : ‖tail‖ ≤ C*q^(1-δ)
  rough_bound : ‖rough‖ ≤ C*q/Real.log P + C*q^(1-δ)
  height_bound : ∀ e ∈ blocks,
    ‖height e‖ ≤ (C*q)*(density e*(2^(-1/8 : ℝ))^e)+errHeight e
  repeated_bound : ∀ e ∈ blocks,
    ‖repeated e‖ ≤ (C*q)*(density e*(2^(-7/8 : ℝ))^e)+errRepeated e
  prime_bound : ∀ e ∈ blocks,
    ‖prime e‖ ≤ (C*q)*(density e*(2^(-1/8 : ℝ))^e)+errPrime e
  power_error_bound : (∑ e ∈ blocks, (errHeight e + errRepeated e + errPrime e)) ≤ C*q^(1-δ)

def dyadicBudget (a : ℝ) : ℝ := Real.log 2 / (1-2^(-a : ℝ))^2

theorem log_le_power_div (q δ : ℝ) (hq : 1 < q) (hδ : 0 < δ) :
    Real.log q ≤ q^δ/δ := by
  have hq' : 0 < q := by linarith
  apply (le_div_iff₀ hδ).2
  rw [mul_comm, ← Real.log_rpow hq']
  exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq' δ)).trans (by linarith)

theorem power_error_log_bound (q δ : ℝ) (hq : 1 < q) (hδ : 0 < δ) :
    q^(1-δ) ≤ q/(δ*Real.log q) := by
  have hq' : 0 < q := by linarith
  have hlog : 0 < Real.log q := Real.log_pos hq
  rw [Real.rpow_sub hq', Real.rpow_one]
  apply div_le_div_of_nonneg_left hq'.le (mul_pos hδ hlog)
  simpa [mul_comm] using (le_div_iff₀ hδ).1 (log_le_power_div q δ hq hδ)

theorem strip_error_log_bound (q ϑ : ℝ) (hq : 1 < q) (hϑ : 0 < ϑ) :
    q^(3/2-ϑ) ≤ q^(3/2 : ℝ)/(ϑ*Real.log q) := by
  have hq' : 0 < q := by linarith
  rw [Real.rpow_sub hq']
  apply div_le_div_of_nonneg_left (Real.rpow_nonneg hq'.le _) (mul_pos hϑ (Real.log_pos hq))
  simpa [mul_comm] using (le_div_iff₀ hϑ).1 (log_le_power_div q ϑ hq hϑ)

theorem stratified_assembly (q P C δ : ℝ) (S : ℂ) (hC : 0 ≤ C)
    (hq : 1 < q) (hδ : 0 < δ) (D : StratifiedLedger q P C δ S)
    (hMass : ∀ a : ℝ, 0 < a →
      (∑ e ∈ D.blocks, D.density e*(2^(-a : ℝ))^e) ≤ dyadicBudget a/Real.log P) :
    ‖S‖ ≤ (C*q)*((1+2*dyadicBudget (1/8)+dyadicBudget (7/8))/Real.log P) +
      (3*C)*(q/(δ*Real.log q)) := by
  have hq' : 0 < q := by linarith
  have hCq : 0 ≤ C*q := mul_nonneg hC hq'.le
  have h8 := mul_le_mul_of_nonneg_left (hMass (1/8) (by norm_num)) hCq
  have h78 := mul_le_mul_of_nonneg_left (hMass (7/8) (by norm_num)) hCq
  have hpower := mul_le_mul_of_nonneg_left (power_error_log_bound q δ hq hδ) hC
  have hRows :
      (∑ e ∈ D.blocks, (‖D.height e‖+‖D.repeated e‖+‖D.prime e‖)) ≤
        (C*q)*(∑ e ∈ D.blocks, D.density e*(2^(-1/8 : ℝ))^e) +
        (C*q)*(∑ e ∈ D.blocks, D.density e*(2^(-7/8 : ℝ))^e) +
        (C*q)*(∑ e ∈ D.blocks, D.density e*(2^(-1/8 : ℝ))^e) +
        ∑ e ∈ D.blocks, (D.errHeight e + D.errRepeated e + D.errPrime e) := by
    have hh := Finset.sum_le_sum (fun e he => D.height_bound e he)
    have hr := Finset.sum_le_sum (fun e he => D.repeated_bound e he)
    have hp := Finset.sum_le_sum (fun e he => D.prime_bound e he)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hh hr hp ⊢
    linarith
  have hNorm :
      ‖S‖ ≤ ‖D.tail‖ + ‖D.rough‖ +
          ∑ e ∈ D.blocks, (‖D.height e‖+‖D.repeated e‖+‖D.prime e‖) := by
    calc
      ‖S‖ = ‖D.tail + D.rough + (∑ e ∈ D.blocks, (D.height e+D.repeated e+D.prime e))‖ :=
        congrArg norm D.exact_sum
      _ ≤ ‖D.tail + D.rough‖ + ‖∑ e ∈ D.blocks, (D.height e+D.repeated e+D.prime e)‖ :=
        norm_add_le _ _
      _ ≤ _ := by
        refine add_le_add (norm_add_le _ _) ?_
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
        exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have hb := D.tail_bound
  have hr := D.rough_bound
  have he := D.power_error_bound
  have heq : (C*q)*((1+2*dyadicBudget (1/8)+dyadicBudget (7/8))/Real.log P) =
      C*q/Real.log P + 2*((C*q)*(dyadicBudget (1/8)/Real.log P)) +
        (C*q)*(dyadicBudget (7/8)/Real.log P) := by ring
  rw [heq]
  linarith

/-- The order \(q/\log q\) follows from the explicit decomposition, the
three row estimates, and the weighted dyadic summation lemma. -/
theorem theorem3a (q : ℕ) (ξ β δ C : ℝ) (hq : 1 < q) (hβ : 0 < β)
    (hδ : 0 < δ) (hC : 0 ≤ C) (I : Finset ℕ) (F : ℕ → ℂ) (μ : ℂ)
    (decompose : ∀ (f : ℕ → ℂ) (h : ℕ), boundedMultiplicative f → 1 ≤ h →
      (h : ℝ) ≤ (q : ℝ)^ξ →
      StratifiedLedger (q : ℝ) ((q : ℝ)^β) C δ (centeredSum I f F μ h))
    (f : ℕ → ℂ) (hf : boundedMultiplicative f) (h : ℕ) (hh : 1 ≤ h)
    (hmax : (h : ℝ) ≤ (q : ℝ)^ξ) :
    ‖centeredSum I f F μ h‖ ≤
      (C*((1+2*dyadicBudget (1/8)+dyadicBudget (7/8))/β+3/δ))*((q : ℝ)/Real.log q) := by
  have hqr : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  let D := decompose f h hf hh hmax
  have h := stratified_assembly (q : ℝ) ((q : ℝ)^β) C δ _ hC hqr hδ D
    (fun a ha => by
      simpa only [dyadicBudget, div_div, mul_comm] using
        Dyadic.stratified_density_pow D.blocks D.density ha
          (Real.one_lt_rpow hqr hβ) D.density_le)
  rw [Real.log_rpow hq0] at h
  convert h using 1; ring

def mobiusSum (I : Finset ℕ) (K : ℕ → ℂ) : ℂ :=
  ∑ d ∈ I, mobiusComplex d*K d

theorem mobius_stripping (I : Finset ℕ) (K Kmaj : ℕ → ℂ) :
    ‖mobiusSum I (fun d => K d - Kmaj d)‖ ≤
      ‖mobiusSum I K‖ + ∑ d ∈ I, ‖Kmaj d‖ := by
  unfold mobiusSum
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (mobius_bounded_multiplicative.1 d)

/-- Fixed h=1 assembly. The orbit estimate is applied to µ with the zero Haar
mean supplied by the Siegel/Poisson input. The major-arc cost is separate. -/
theorem theorem1 (q C Cmaj ϑ : ℝ) (hq : 1 < q) (hϑ : 0 < ϑ) (hcmaj : 0 ≤ Cmaj)
    (I : Finset ℕ) (K Kmaj F : ℕ → ℂ)
    (poisson : ∀ d ∈ I, K d = (Real.sqrt q : ℂ)*F d)
    (orbitBound : ‖centeredSum I mobiusComplex F 0 1‖ ≤ C*(q/Real.log q))
    (majorMass : (∑ d ∈ I, ‖Kmaj d‖) ≤ Cmaj*q^(3/2-ϑ)) :
    ‖mobiusSum I K‖ ≤ C*(q^(3/2 : ℝ)/Real.log q) ∧
    ‖mobiusSum I (fun d => K d - Kmaj d)‖ ≤
      (C+Cmaj/ϑ)*(q^(3/2 : ℝ)/Real.log q) := by
  have hq0 : 0 < q := by linarith
  have hpow : Real.sqrt q*q = q^(3/2 : ℝ) := by
    calc
      _ = q^(1/2 : ℝ)*q^(1 : ℝ) := by rw [Real.sqrt_eq_rpow, Real.rpow_one]
      _ = q^(3/2 : ℝ) := by rw [← Real.rpow_add hq0]; norm_num
  have hid : mobiusSum I K = (Real.sqrt q : ℂ)*centeredSum I mobiusComplex F 0 1 := by
    unfold mobiusSum centeredSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [poisson d hd, one_mul, sub_zero]
    ring
  have hc : ‖mobiusSum I K‖ ≤ C*(q^(3/2 : ℝ)/Real.log q) := by
    rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ Real.sqrt q*(C*(q/Real.log q)) := mul_le_mul_of_nonneg_left orbitBound (Real.sqrt_nonneg _)
      _ = _ := by rw [← hpow]; ring
  refine ⟨hc, (mobius_stripping I K Kmaj).trans ?_⟩
  have hmaj := majorMass.trans
    (mul_le_mul_of_nonneg_left (strip_error_log_bound q ϑ hq hϑ) hcmaj)
  have he : (C+Cmaj/ϑ)*(q^(3/2 : ℝ)/Real.log q) =
      C*(q^(3/2 : ℝ)/Real.log q) + Cmaj*(q^(3/2 : ℝ)/(ϑ*Real.log q)) := by ring
  rw [he]
  exact add_le_add hc hmaj


/-- Fixed-kernel and stripped-kernel estimates from the same moving-orbit ledger. -/
theorem theorem1_from_strata (q : ℕ) (ξ β δ C Cmaj ϑ : ℝ)
    (hq : 1 < q) (hξ : 0 ≤ ξ) (hβ : 0 < β) (hδ : 0 < δ)
    (hC : 0 ≤ C) (hϑ : 0 < ϑ) (hCmaj : 0 ≤ Cmaj)
    (I : Finset ℕ) (K Kmaj F : ℕ → ℂ)
    (poisson : ∀ d ∈ I, K d = (Real.sqrt q : ℂ)*F d)
    (decompose : ∀ (f : ℕ → ℂ) (h : ℕ), boundedMultiplicative f → 1 ≤ h →
      (h : ℝ) ≤ (q : ℝ)^ξ →
      StratifiedLedger (q : ℝ) ((q : ℝ)^β) C δ (centeredSum I f F 0 h))
    (majorMass : (∑ d ∈ I, ‖Kmaj d‖) ≤ Cmaj*(q : ℝ)^(3/2-ϑ)) :
    let D := C*((1+2*dyadicBudget (1/8)+dyadicBudget (7/8))/β+3/δ)
    ‖mobiusSum I K‖ ≤ D*((q : ℝ)^(3/2 : ℝ)/Real.log q) ∧
    ‖mobiusSum I (fun d => K d - Kmaj d)‖ ≤
      (D+Cmaj/ϑ)*((q : ℝ)^(3/2 : ℝ)/Real.log q) := by
  have hqr : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hstep : ((1 : ℕ) : ℝ) ≤ (q : ℝ)^ξ := by
    exact_mod_cast Real.one_le_rpow hqr.le hξ
  exact theorem1 (q : ℝ) _ Cmaj ϑ hqr hϑ hCmaj I K Kmaj F poisson
    (theorem3a q ξ β δ C hq hβ hδ hC I F 0 decompose mobiusComplex
      mobius_bounded_multiplicative 1 le_rfl hstep) majorMass

def liouvilleComplex (n : ℕ) : ℂ := ArithmeticFunction.liouville n

theorem liouville_bounded_multiplicative : boundedMultiplicative liouvilleComplex := by
  constructor
  · intro n
    by_cases hn : n = 0
    · subst n
      simp [liouvilleComplex]
    · rw [liouvilleComplex, ArithmeticFunction.liouville_apply hn]
      push_cast
      simp
  · intro m n _
    simp [liouvilleComplex, ArithmeticFunction.liouville_apply_mul]

theorem liouville_sign_indicator (n : ℕ) (hn : 0 < n) (s : ℤ)
    (hs : s = 1 ∨ s = -1) :
    (if ArithmeticFunction.liouville n = s then (1 : ℂ) else 0) =
      (1 + (s : ℂ)*liouvilleComplex n)/2 := by
  have hsign : ArithmeticFunction.liouville n = 1 ∨ ArithmeticFunction.liouville n = -1 := by
    rw [ArithmeticFunction.liouville_apply hn.ne']
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (ArithmeticFunction.cardFactors n)
    · left
      rw [hk, pow_mul]
      norm_num
    · right
      rw [hk, pow_succ, pow_mul]
      norm_num
  rcases hs with rfl | rfl <;> rcases hsign with H | H <;> norm_num [liouvilleComplex, H]

theorem sign_class_assembly (I : Finset ℕ) (F : ℕ → ℂ) (μ : ℂ) (h : ℕ)
    (hI : ∀ n ∈ I, 0 < n) (s : ℤ) (hs : s = 1 ∨ s = -1) (D : ℝ)
    (hunweighted : ‖centeredSum I (fun _ => 1) F μ h‖ ≤ D)
    (hweighted : ‖centeredSum I liouvilleComplex F μ h‖ ≤ D) :
    ‖centeredSum I (fun n => if ArithmeticFunction.liouville n = s then 1 else 0) F μ h‖ ≤ D := by
  have hid : centeredSum I (fun n => if ArithmeticFunction.liouville n = s then 1 else 0) F μ h =
      (centeredSum I (fun _ => 1) F μ h + (s : ℂ)*centeredSum I liouvilleComplex F μ h)/2 := by
    unfold centeredSum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    change (if ArithmeticFunction.liouville n = s then (1 : ℂ) else 0) * _ = _
    rw [liouville_sign_indicator n (hI n hn) s hs]
    ring
  rw [hid, norm_div]
  have hnum := norm_add_le (centeredSum I (fun _ => 1) F μ h)
    ((s : ℂ)*centeredSum I liouvilleComplex F μ h)
  have hs' : ‖(s : ℂ)‖ = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [norm_mul, hs', one_mul] at hnum
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [htwo]
  linarith
end FareyGoldbach.HorocycleMoebiusBalanced.Moving

open scoped BigOperators NNReal

noncomputable section

namespace FareyGoldbach.HorocycleMoebiusBalanced.Bounds

/-- A finite row of the balanced exponential-kernel block. -/
def kernelRow (J : Finset ℤ) (b : ℤ → ℂ) (K : ℤ → ℂ) (a : ℤ) : ℂ :=
  ∑ y ∈ J, b y * K (a*y)

def bilinearSum (I J : Finset ℤ) (a b : ℤ → ℂ) (K : ℤ → ℂ) : ℂ :=
  ∑ x ∈ I, a x * kernelRow J b K x

def coefficientNorm (I : Finset ℤ) (a : ℤ → ℂ) : ℝ :=
  (I.sup (fun x => ‖a x‖₊) : ℝ≥0)

theorem coefficientNorm_nonneg (I : Finset ℤ) (a : ℤ → ℂ) :
    0 ≤ coefficientNorm I a := by
  unfold coefficientNorm
  positivity

def secondMoment (I J : Finset ℤ) (W : ℤ → ℝ) (b K : ℤ → ℂ) : ℝ :=
  ∑ x ∈ I, W x * ‖kernelRow J b K x‖ ^ 2

def theta : ℝ := 7/64

def degenerateScale (q B : ℝ) : ℝ := q ^ (3/2 : ℝ) * B ^ (-(1/2) : ℝ)
def cuspScale (q B : ℝ) : ℝ := q ^ (5/4+theta/2) * B ^ (5/4+theta/2)
def continuousScale (q B : ℝ) : ℝ := q ^ (5/4 : ℝ) * B ^ (5/4 : ℝ)
def ramanujanScale (q B : ℝ) : ℝ := q ^ (5/4 : ℝ) * B

/-- The components of the finite quadratic expansion, before taking absolute values. -/
structure MomentPieces where
  collision : ℝ
  zero : ℝ
  ramanujan : ℝ
  cuspidal : ℝ
  continuous : ℝ

def MomentPieces.total (P : MomentPieces) : ℝ :=
  P.collision + P.zero + P.ramanujan + P.cuspidal + P.continuous

/-- Exact finite expansion, Cauchy factor, and the five analytic bounds of Section 4. -/
structure BilinearInputs (I J : Finset ℤ) (W : ℤ → ℝ)
    (a b K : ℤ → ℂ) (q B D eps : ℝ) (P : MomentPieces) : Prop where
  D_nonneg : 0 ≤ D
  split_eq : secondMoment I J W b K = P.total
  cauchy : ‖bilinearSum I J a b K‖ ^ 2 ≤
    coefficientNorm I a ^ 2 * (q/B * secondMoment I J W b K)
  collision_le : P.collision ≤ (D * coefficientNorm J b * q ^ eps) ^ 2 * q^2
  zero_le : P.zero ≤ (D * coefficientNorm J b * q ^ eps) ^ 2 * q^2
  ramanujan_le : P.ramanujan ≤ (D * coefficientNorm J b * q ^ eps) ^ 2 *
    (q ^ (3/2 : ℝ) * B^3)
  cusp_le : P.cuspidal ≤ (D * coefficientNorm J b * q ^ eps) ^ 2 *
    (q ^ (3/2+theta) * B ^ (7/2+theta))
  continuous_le : P.continuous ≤ (D * coefficientNorm J b * q ^ eps) ^ 2 *
    (q ^ (3/2 : ℝ) * B ^ (7/2 : ℝ))

private theorem scaled_square (q B x y : ℝ) (hq : 0 < q) (hB : 0 < B) :
    q/B * (q^x * B^y) = (q^((x+1)/2) * B^((y-1)/2))^2 := by
  rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul hq.le, ← Real.rpow_mul hB.le]
  norm_num only [Nat.cast_ofNat]
  rw [show (x+1)/2*(2:ℝ) = x+1 by ring, show (y-1)/2*(2:ℝ) = y-1 by ring,
    Real.rpow_add hq, Real.rpow_sub hB, Real.rpow_one, Real.rpow_one]
  ring

theorem degenerate_scale_exact {q B : ℝ} (hq : 0 < q) (hB : 0 < B) :
    q/B * q^2 = degenerateScale q B ^ 2 := by
  unfold degenerateScale
  simpa only [Real.rpow_two, Real.rpow_zero, mul_one, show ((2:ℝ)+1)/2 = 3/2 by norm_num,
    show ((0:ℝ)-1)/2 = -(1/2) by norm_num]
    using scaled_square q B 2 0 hq hB

theorem cuspidal_scale_exact {q B : ℝ} (hq : 0 < q) (hB : 0 < B) :
    q/B * (q ^ (3/2+theta) * B ^ (7/2+theta)) = cuspScale q B ^ 2 := by
  unfold cuspScale
  simpa only [show ((3:ℝ)/2+theta+1)/2 = 5/4+theta/2 by ring,
    show ((7:ℝ)/2+theta-1)/2 = 5/4+theta/2 by ring]
    using scaled_square q B (3/2+theta) (7/2+theta) hq hB

theorem continuous_scale_exact {q B : ℝ} (hq : 0 < q) (hB : 0 < B) :
    q/B * (q ^ (3/2 : ℝ) * B ^ (7/2 : ℝ)) = continuousScale q B ^ 2 := by
  unfold continuousScale
  simpa only [Real.rpow_ofNat, show ((3:ℝ)/2+1)/2 = 5/4 by norm_num,
    show ((7:ℝ)/2-1)/2 = 5/4 by norm_num]
    using scaled_square q B (3/2) (7/2) hq hB

theorem ramanujan_scale_exact {q B : ℝ} (hq : 0 < q) (hB : 0 < B) :
    q/B * (q ^ (3/2 : ℝ) * B^3) = ramanujanScale q B ^ 2 := by
  unfold ramanujanScale
  simpa only [Real.rpow_ofNat, show ((3:ℝ)/2+1)/2 = 5/4 by norm_num,
    show ((3:ℝ)-1)/2 = 1 by norm_num, Real.rpow_one]
    using scaled_square q B (3/2) 3 hq hB

private theorem four_scales_square {x y z w : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    x^2+x^2+y^2+z^2+w^2 ≤ (2*(x+y+z+w))^2 := by
  nlinarith [mul_nonneg hx hy, mul_nonneg hx hz, mul_nonneg hx hw, mul_nonneg hy hz,
    mul_nonneg hy hw, mul_nonneg hz hw, sq_nonneg x, sq_nonneg y, sq_nonneg z, sq_nonneg w]

/-- Conditional assembly of (1.2), with the implicit constant made explicit. -/
theorem theorem2 {q B D eps : ℝ} (hq : 0 < q) (hB : 0 < B)
    {I J : Finset ℤ} {W : ℤ → ℝ} {a b K : ℤ → ℂ} {P : MomentPieces}
    (h : BilinearInputs I J W a b K q B D eps P) :
    ‖bilinearSum I J a b K‖ ≤
      2*D*coefficientNorm I a*coefficientNorm J b*q ^ eps *
        (degenerateScale q B + cuspScale q B + continuousScale q B + ramanujanScale q B) := by
  let x := degenerateScale q B
  let y := cuspScale q B
  let z := continuousScale q B
  let w := ramanujanScale q B
  let c := coefficientNorm I a
  let f := D * coefficientNorm J b * q ^ eps
  have hx : 0 ≤ x := by dsimp [x, degenerateScale]; positivity
  have hy : 0 ≤ y := by dsimp [y, cuspScale]; positivity
  have hz : 0 ≤ z := by dsimp [z, continuousScale]; positivity
  have hw : 0 ≤ w := by dsimp [w, ramanujanScale]; positivity
  have hc : 0 ≤ c := coefficientNorm_nonneg I a
  have hf : 0 ≤ f := mul_nonneg (mul_nonneg h.D_nonneg (coefficientNorm_nonneg J b))
    (Real.rpow_nonneg hq.le _)
  have hscale : q/B * secondMoment I J W b K ≤ f^2 * (x^2+x^2+y^2+z^2+w^2) := by
    rw [h.split_eq, MomentPieces.total]
    calc
      _ ≤ q/B * (f^2*q^2 + f^2*q^2 + f^2*(q ^ (3/2 : ℝ)*B^3) +
          f^2*(q ^ (3/2+theta)*B ^ (7/2+theta)) + f^2*(q ^ (3/2 : ℝ)*B ^ (7/2 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (add_le_add (add_le_add h.collision_le h.zero_le)
            h.ramanujan_le) h.cusp_le) h.continuous_le) (div_nonneg hq.le hB.le)
      _ = f^2*(q/B*q^2+q/B*q^2+q/B*(q ^ (3/2+theta)*B ^ (7/2+theta))+
          q/B*(q ^ (3/2 : ℝ)*B ^ (7/2 : ℝ))+q/B*(q ^ (3/2 : ℝ)*B^3)) := by ring
      _ = _ := by rw [degenerate_scale_exact hq hB, cuspidal_scale_exact hq hB,
        continuous_scale_exact hq hB, ramanujan_scale_exact hq hB]
  have hs := le_trans h.cauchy (mul_le_mul_of_nonneg_left hscale (sq_nonneg c))
  have hb : ‖bilinearSum I J a b K‖ ^ 2 ≤ (2*c*f*(x+y+z+w))^2 := by
    refine le_trans hs ?_
    calc
      c^2 * (f^2 * (x^2+x^2+y^2+z^2+w^2)) ≤ c^2 * (f^2 * (2*(x+y+z+w))^2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (four_scales_square hx hy hz hw) (sq_nonneg f)) (sq_nonneg c)
      _ = _ := by ring
  have hright : 0 ≤ 2*c*f*(x+y+z+w) := by positivity
  convert le_of_sq_le_sq hb hright using 1
  dsimp [c, f, x, y, z, w]
  ring

def absoluteWeightSum (I : Finset ℕ) (W : ℕ → ℝ) (K : ℤ → ℂ) : ℝ :=
  ∑ d ∈ I, W d * ‖K (d : ℤ)‖

/-- The cutoff comparison, regular sieve mass, and exceptional mass on one window.
The logarithmic weight bound is supplied separately, so the same data work for
the single and double Mangoldt weights. -/
structure PrimeKernelInputs (q cap : ℝ) (I : Finset ℕ) (K : ℤ → ℂ) where
  sifted : Finset ℕ
  original : ℕ → ℂ
  truncated : ℕ → ℂ
  envelope : ℕ → ℝ
  Ctail : ℝ
  Cregular : ℝ
  Cexceptional : ℝ
  rescale : ∀ d ∈ I, K (d : ℤ) = (Real.sqrt q : ℂ) * original d
  majorant : ∀ d ∈ I, ‖truncated d‖ ≤ envelope d
  cutoff_tail : ∑ d ∈ I, ‖original d - truncated d‖ ≤ Ctail * (q/cap)
  sifted_mass : ∑ d ∈ I.filter (fun d => d ∈ sifted), envelope d ≤ Cregular * (q/cap)
  exceptional_mass :
    ∑ d ∈ I.filter (fun d => d ∉ sifted), envelope d ≤ Cexceptional * (q/cap)

private theorem root_times_q (q : ℝ) (hq : 0 < q) :
    Real.sqrt q * q = q ^ (3/2 : ℝ) := by
  calc
    Real.sqrt q * q = q ^ (1/2 : ℝ) * q ^ (1 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_one]
    _ = q ^ (1/2+1 : ℝ) := (Real.rpow_add hq _ _).symm
    _ = _ := by norm_num

/-- Assembly of an absolute kernel bound from one finite weighted sieve window. -/
theorem prime_kernel_assembly {q cap : ℝ} (hq : 0 < q) (hc : 0 < cap)
    {I : Finset ℕ} {K : ℤ → ℂ} (P : PrimeKernelInputs q cap I K)
    (W : ℕ → ℝ) (hW : ∀ d ∈ I, 0 ≤ W d ∧ W d ≤ cap) :
    absoluteWeightSum I W K ≤
      (P.Ctail+P.Cregular+P.Cexceptional) * q ^ (3/2 : ℝ) := by
  classical
  have htri (d : ℕ) (hd : d ∈ I) :
      ‖P.original d‖ ≤ ‖P.original d - P.truncated d‖ + P.envelope d := by
    calc
      ‖P.original d‖ = ‖(P.original d - P.truncated d) + P.truncated d‖ := by rw [sub_add_cancel]
      _ ≤ ‖P.original d - P.truncated d‖ + ‖P.truncated d‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right (P.majorant d hd) _
  have hnorm (d : ℕ) (hd : d ∈ I) :
      ‖K (d : ℤ)‖ = Real.sqrt q * ‖P.original d‖ := by
    rw [P.rescale d hd, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg q)]
  have henv : ∑ d ∈ I, P.envelope d ≤ (P.Cregular+P.Cexceptional)*(q/cap) := by
    rw [← Finset.sum_filter_add_sum_filter_not I (fun d => d ∈ P.sifted), add_mul]
    exact add_le_add P.sifted_mass P.exceptional_mass
  unfold absoluteWeightSum
  calc
    _ ≤ ∑ d ∈ I, Real.sqrt q * cap * (‖P.original d-P.truncated d‖ + P.envelope d) := by
      apply Finset.sum_le_sum
      intro d hd
      rw [hnorm d hd]
      calc
        W d * (Real.sqrt q * ‖P.original d‖)
            ≤ cap * (Real.sqrt q * ‖P.original d‖) :=
          mul_le_mul_of_nonneg_right (hW d hd).2 (by positivity)
        _ = Real.sqrt q * cap * ‖P.original d‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (htri d hd) (by positivity)
    _ = Real.sqrt q * cap * ((∑ d ∈ I, ‖P.original d - P.truncated d‖) +
          ∑ d ∈ I, P.envelope d) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ Real.sqrt q * cap * ((P.Ctail+P.Cregular+P.Cexceptional)*(q/cap)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ P.Ctail*(q/cap) + (P.Cregular+P.Cexceptional)*(q/cap) :=
          add_le_add P.cutoff_tail henv
        _ = _ := by ring
    _ = _ := by
      rw [← root_times_q q hq]
      field_simp

/-- Both assertions of (1.6) under their distinct sieve inputs. -/
theorem theorem3b (q X : ℕ) (hq : 0 < q) (hX : 1 < X) (I : Finset ℕ) (K : ℤ → ℂ)
    (hI : ∀ d ∈ I, 0 < d ∧ d ≤ X)
    (P : PrimeKernelInputs (q : ℝ) (Real.log X) I K)
    (Q : PrimeKernelInputs (q : ℝ) ((Real.log (2*(q : ℝ)))^2) (Finset.Ioo 0 (2*q)) K) :
    (absoluteWeightSum I ArithmeticFunction.vonMangoldt K ≤
      (P.Ctail+P.Cregular+P.Cexceptional) * (q : ℝ) ^ (3/2 : ℝ)) ∧
    (absoluteWeightSum (Finset.Ioo 0 (2*q))
      (fun d => ArithmeticFunction.vonMangoldt d * ArithmeticFunction.vonMangoldt (2*q-d)) K ≤
      (Q.Ctail+Q.Cregular+Q.Cexceptional) * (q : ℝ) ^ (3/2 : ℝ)) := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  have hlog : 0 < Real.log (2*(q : ℝ)) := Real.log_pos (by linarith)
  constructor
  · refine prime_kernel_assembly hqR hp P _ ?_
    intro d hd
    exact ⟨ArithmeticFunction.vonMangoldt_nonneg,
      ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (hI d hd).1) (by exact_mod_cast (hI d hd).2))⟩
  · refine prime_kernel_assembly hqR (pow_pos hlog _) Q _ ?_
    intro d hd
    obtain ⟨hd0, hdq⟩ := Finset.mem_Ioo.mp hd
    have hd₁ : ArithmeticFunction.vonMangoldt d ≤ Real.log (2*(q : ℝ)) :=
      ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hd0) (by exact_mod_cast hdq.le))
    have hd₂ : ArithmeticFunction.vonMangoldt (2*q-d) ≤ Real.log (2*(q : ℝ)) :=
      ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
        (by exact_mod_cast (Nat.sub_pos_of_lt hdq))
        (by exact_mod_cast (Nat.sub_le (2*q) d)))
    rw [pow_two]
    exact ⟨mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      mul_le_mul hd₁ hd₂ ArithmeticFunction.vonMangoldt_nonneg hlog.le⟩

end FareyGoldbach.HorocycleMoebiusBalanced.Bounds
