import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Abel
open scoped BigOperators ComplexConjugate Matrix
noncomputable section
namespace FareyGoldbach.PrimePowerWeilCompressions
/-! ### Unit fibers and their orthogonal increments -/
abbrev Residue (p k : ℕ) := ZMod (p ^ k)
abbrev Slot (p k : ℕ) := (Residue p k)ˣ

section FiberMatrices
variable {α : Type*} [Fintype α]
/-- The members of the fiber of one point for a finite equivalence relation. -/
noncomputable def fiber (r : α → α → Prop) (a : α) : Finset α := by
  classical
  exact Finset.univ.filter (r a)
theorem mem_fiber (r : α → α → Prop) {a b : α} : b ∈ fiber r a ↔ r a b := by
  classical
  simp [fiber]
theorem fiber_eq_of_related (r : α → α → Prop) (hr : Equivalence r) {a b : α}
    (hab : r a b) : fiber r a = fiber r b := by
  ext c
  rw [mem_fiber, mem_fiber]
  exact ⟨hr.trans (hr.symm hab), hr.trans hab⟩
/-- The matrix of averaging on each fiber, in the counting basis. -/
noncomputable def fiberAverage (r : α → α → Prop) : Matrix α α ℂ := by
  classical
  exact fun a b ↦ if r a b then ((fiber r a).card : ℂ)⁻¹ else 0
theorem fiberAverage_entry (r : α → α → Prop) (a b : α) [Decidable (r a b)] :
    fiberAverage r a b = if r a b then ((fiber r a).card : ℂ)⁻¹ else 0 := by
  classical
  by_cases h : r a b <;> simp [fiberAverage, h]
theorem fiberAverage_symm (r : α → α → Prop) (hr : Equivalence r) (a b : α) :
    fiberAverage r a b = fiberAverage r b a := by
  classical
  by_cases h : r a b
  · rw [fiberAverage_entry, fiberAverage_entry, ite_eq_left h, ite_eq_left (hr.symm h),
      fiber_eq_of_related r hr h]
  · rw [fiberAverage_entry, fiberAverage_entry, ite_eq_right h, ite_eq_right (h ∘ hr.symm)]
theorem fiberAverage_transpose (r : α → α → Prop) (hr : Equivalence r) :
    (fiberAverage r)ᵀ = fiberAverage r := by
  ext a b
  exact fiberAverage_symm r hr b a
theorem fiberAverage_conjTranspose (r : α → α → Prop) (hr : Equivalence r) :
    (fiberAverage r)ᴴ = fiberAverage r := by
  classical
  ext a b
  change star (fiberAverage r b a) = fiberAverage r a b
  rw [fiberAverage_symm r hr b a, fiberAverage_entry]
  by_cases h : r a b <;> simp [h]
theorem fiberAverage_row_sum (r : α → α → Prop) (hr : Equivalence r) (a : α) :
    ∑ b : α, fiberAverage r a b = 1 := by
  classical
  have hcard : (fiber r a).card ≠ 0 := by
    apply Finset.card_ne_zero_of_mem
    exact (mem_fiber r).2 (hr.refl a)
  have hcast : ((fiber r a).card : ℂ) ≠ 0 := by exact_mod_cast hcard
  simp_rw [fiberAverage_entry]
  rw [← Finset.sum_filter]
  change (∑ _b ∈ fiber r a, ((fiber r a).card : ℂ)⁻¹) = 1
  simp [hcast]
theorem fiberAverage_mul_of_refinement (fine coarse : α → α → Prop)
    (hcoarse : Equivalence coarse) (hfine : Equivalence fine)
    (hrefine : ∀ {a b : α}, fine a b → coarse a b) :
    fiberAverage fine * fiberAverage coarse = fiberAverage coarse := by
  classical
  ext a b
  rw [Matrix.mul_apply]
  calc
    ∑ c : α, fiberAverage fine a c * fiberAverage coarse c b =
        ∑ c : α, fiberAverage fine a c * fiberAverage coarse a b := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases h : fine a c
      · have hac := hrefine h
        have hiff : coarse c b ↔ coarse a b :=
          ⟨hcoarse.trans hac, hcoarse.trans (hcoarse.symm hac)⟩
        have hc : fiberAverage coarse c b = fiberAverage coarse a b := by
          rw [fiberAverage_entry, fiberAverage_entry, ← hiff, fiber_eq_of_related coarse hcoarse hac]
        rw [hc]
      · simp only [fiberAverage_entry, ite_eq_right h, zero_mul]
    _ = fiberAverage coarse a b := by rw [← Finset.sum_mul, fiberAverage_row_sum fine hfine, one_mul]
theorem fiberAverage_mul_of_coarsening (fine coarse : α → α → Prop)
    (hcoarse : Equivalence coarse) (hfine : Equivalence fine)
    (hrefine : ∀ {a b : α}, fine a b → coarse a b) :
    fiberAverage coarse * fiberAverage fine = fiberAverage coarse := by
  have h := congrArg Matrix.transpose (fiberAverage_mul_of_refinement fine coarse
    hcoarse hfine hrefine)
  simpa only [Matrix.transpose_mul, fiberAverage_transpose fine hfine,
    fiberAverage_transpose coarse hcoarse] using h
end FiberMatrices

section SlotFibers
variable (p k : ℕ)
/-- Congruence of the two canonical unit representatives at the specified depth. -/
def SameFiber (j : ℕ) (u v : Slot p k) : Prop :=
  (u.val : Residue p k).val ≡ (v.val : Residue p k).val [MOD p ^ j]
theorem sameFiber_equivalence (j : ℕ) : Equivalence (SameFiber p k j) :=
  ⟨fun _ ↦ Nat.ModEq.refl _, Nat.ModEq.symm, Nat.ModEq.trans⟩
theorem sameFiber_of_le {i j : ℕ} (hij : i ≤ j) {u v : Slot p k}
    (h : SameFiber p k j u v) : SameFiber p k i u v :=
  h.of_dvd (Nat.pow_dvd_pow p hij)
theorem sameFiber_zero (u v : Slot p k) : SameFiber p k 0 u v := by
  simp [SameFiber, Nat.ModEq, Nat.mod_one]
theorem sameFiber_top [NeZero (p ^ k)] {u v : Slot p k} : SameFiber p k k u v ↔ u = v := by
  constructor
  · intro h
    apply Units.ext
    apply ZMod.val_injective (p ^ k)
    simpa only [SameFiber, Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _)] using h
  · rintro rfl
    exact (sameFiber_equivalence p k k).refl u
variable [NeZero (p ^ k)]
/-- The slot fiber projector at depth j, with E 0 the mean on the whole unit set. -/
noncomputable def E (j : ℕ) : Matrix (Slot p k) (Slot p k) ℂ :=
  fiberAverage (SameFiber p k j)
theorem E_hermitian (j : ℕ) : (E p k j)ᴴ = E p k j :=
  fiberAverage_conjTranspose _ (sameFiber_equivalence p k j)
theorem E_mul (i j : ℕ) : E p k i * E p k j = E p k (min i j) := by
  rcases le_total i j with hij | hji
  · rw [min_eq_left hij]
    exact fiberAverage_mul_of_coarsening _ _ (sameFiber_equivalence p k i)
      (sameFiber_equivalence p k j) (sameFiber_of_le p k hij)
  · rw [min_eq_right hji]
    exact fiberAverage_mul_of_refinement _ _ (sameFiber_equivalence p k j)
      (sameFiber_equivalence p k i) (sameFiber_of_le p k hji)
theorem E_idempotent (j : ℕ) : E p k j * E p k j = E p k j := by
  simpa only [min_self] using E_mul p k j j
theorem E_zero_entry (u v : Slot p k) :
    E p k 0 u v = (Fintype.card (Slot p k) : ℂ)⁻¹ := by
  classical
  have h : fiber (SameFiber p k 0) u = Finset.univ := by
    ext x
    simp [mem_fiber, sameFiber_zero]
  simp [E, fiberAverage_entry, sameFiber_zero, h]
theorem E_top : E p k k = 1 := by
  classical
  ext u v
  have h : fiber (SameFiber p k k) u = {u} := by
    ext x
    simp only [mem_fiber, sameFiber_top, Finset.mem_singleton, eq_comm]
  simp [E, fiberAverage_entry, h, sameFiber_top, Matrix.one_apply]
/-- The depth-zero layer is the constant projector. The other layers are increments. -/
noncomputable def Q (j : ℕ) : Matrix (Slot p k) (Slot p k) ℂ :=
  match j with
  | 0 => E p k 0
  | j + 1 => E p k (j + 1) - E p k j
theorem Q_hermitian (j : ℕ) : (Q p k j)ᴴ = Q p k j := by
  cases j with
  | zero => exact E_hermitian p k 0
  | succ j => simp [Q, E_hermitian]
theorem Q_idempotent (j : ℕ) : Q p k j * Q p k j = Q p k j := by
  cases j with
  | zero => exact E_idempotent p k 0
  | succ j =>
      simp only [Q, Matrix.sub_mul, Matrix.mul_sub, E_mul, min_self,
        min_eq_right (Nat.le_succ j), min_eq_left (Nat.le_succ j)]
      abel
theorem Q_mul_eq_zero {i j : ℕ} (h : i ≠ j) : Q p k i * Q p k j = 0 := by
  cases i with
  | zero =>
      cases j with
      | zero => exact (h rfl).elim
      | succ j => simp [Q, Matrix.mul_sub, E_mul]
  | succ i =>
      cases j with
      | zero => simp [Q, Matrix.sub_mul, E_mul]
      | succ j =>
          rcases lt_or_gt_of_ne h with hij | hij
          · have hs : i.succ ≤ j := Nat.lt_succ_iff.mp hij
            simp only [Q, Matrix.sub_mul, Matrix.mul_sub, E_mul,
              min_eq_left (show i.succ ≤ j.succ by omega), min_eq_left hs,
              min_eq_left (show i ≤ j.succ by omega), min_eq_left (show i ≤ j by omega),
              sub_self]
          · have hs : j.succ ≤ i := Nat.lt_succ_iff.mp hij
            simp only [Q, Matrix.sub_mul, Matrix.mul_sub, E_mul,
              min_eq_right (show j.succ ≤ i.succ by omega), min_eq_right hs,
              min_eq_right (show j ≤ i.succ by omega), min_eq_right (show j ≤ i by omega),
              sub_self]
theorem sum_Q (n : ℕ) : ∑ j ∈ Finset.range (n + 1), Q p k j = E p k n := by
  induction n with
  | zero => simp [Q]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Q]
      abel
theorem sum_Q_top : ∑ j ∈ Finset.range (k + 1), Q p k j = 1 :=
  (sum_Q p k k).trans (E_top p k)
end SlotFibers
/-! ### Finite characters and the Ramanujan conductor cut -/

section Ramanujan
theorem additive_orthogonality (n : ℕ) [NeZero n] (t : ZMod n) :
    (∑ x : ZMod n, ZMod.stdAddChar (t * x)) = if t = 0 then (n : ℂ) else 0 := by
  classical
  by_cases h : t = 0
  · simp [h, ZMod.card]
  · rw [ite_eq_right h]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)
variable (p : ℕ) [Fact p.Prime]
local instance primePowerNonzero (d : ℕ) : NeZero (p ^ d) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
/-- Ring reduction between any two levels of a fixed prime-power tower. -/
def reduce (k j : ℕ) (hj : j ≤ k) : Residue p k →+* Residue p j :=
  ZMod.castHom (Nat.pow_dvd_pow p hj) _
omit [Fact p.Prime] in
theorem reduce_natCast (k j : ℕ) (hj : j ≤ k) (a : ℕ) :
    reduce p k j hj (a : Residue p k) = (a : Residue p j) :=
  map_natCast _ _
theorem sameFiber_iff_reduce_eq (k j : ℕ) (hj : j ≤ k) (u v : Slot p k) :
    SameFiber p k j u v ↔
      reduce p k j hj (u : Residue p k) = reduce p k j hj (v : Residue p k) := by
  rw [← ZMod.natCast_zmod_val (u : Residue p k), ← ZMod.natCast_zmod_val (v : Residue p k),
    reduce_natCast, reduce_natCast, ZMod.natCast_eq_natCast_iff]
  rfl
/-- The nonunits in the next layer are the natural representatives divisible by p. -/
def liftMultiple (j : ℕ) (x : Residue p j) : Residue p (j + 1) :=
  (p * x.val : ℕ)
theorem liftMultiple_val (j : ℕ) (x : Residue p j) :
    (liftMultiple p j x).val = p * x.val := by
  apply ZMod.val_natCast_of_lt
  rw [pow_succ']
  exact Nat.mul_lt_mul_of_pos_left x.val_lt (Fact.out : p.Prime).pos
theorem liftMultiple_injective (j : ℕ) : Function.Injective (liftMultiple p j) := by
  intro a b h
  apply ZMod.val_injective (p ^ j)
  exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (by
    simpa only [liftMultiple_val] using congrArg ZMod.val h)
private theorem liftMultiple_surj_nonunit (j : ℕ) (x : Residue p (j + 1))
    (hx : ¬ IsUnit x) : ∃ a, liftMultiple p j a = x := by
  have hdiv : p ∣ x.val := by
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_natCast_iff_not_dvd_pow
      (Fact.out : p.Prime) (Nat.zero_lt_succ j), not_not] at hx
    exact hx
  obtain ⟨b, hb⟩ := hdiv
  have hlt : b < p ^ j := by
    have hv := x.val_lt
    rw [hb, pow_succ'] at hv
    exact (Nat.mul_lt_mul_left (Fact.out : p.Prime).pos).mp hv
  refine ⟨(b : Residue p j), ?_⟩
  apply ZMod.val_injective (p ^ (j + 1))
  rw [liftMultiple_val, ZMod.val_natCast_of_lt hlt, ← hb]
private noncomputable def nonunitEquiv (j : ℕ) :
    Residue p j ≃ { x : Residue p (j + 1) // ¬ IsUnit x } :=
  Equiv.ofBijective (fun x ↦ ⟨liftMultiple p j x, by
    simpa only [liftMultiple, ZMod.isUnit_natCast_iff_not_dvd_pow
      (Fact.out : p.Prime) (Nat.zero_lt_succ j), not_not] using
        dvd_mul_right p x.val⟩)
    ⟨fun _ _ h ↦ liftMultiple_injective p j (congrArg Subtype.val h), fun x ↦ by
      obtain ⟨a, ha⟩ := liftMultiple_surj_nonunit p j x.val x.prop
      exact ⟨a, Subtype.ext ha⟩⟩
private noncomputable def unitEquivSubtype (j : ℕ) :
    Slot p j ≃ { x : Residue p j // IsUnit x } :=
  Equiv.ofBijective (fun x ↦ ⟨x, x.isUnit⟩)
    ⟨fun _ _ h ↦ Units.ext (congrArg Subtype.val h), fun x ↦ by
      obtain ⟨a, ha⟩ := x.prop
      exact ⟨a, Subtype.ext ha⟩⟩
theorem liftMultiple_character (j : ℕ) (x : Residue p j) (t : Residue p (j + 1)) :
    ZMod.stdAddChar (liftMultiple p j x * t) =
      ZMod.stdAddChar (x * reduce p (j + 1) j (Nat.le_succ j) t) := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective t
  rw [reduce_natCast, ← ZMod.natCast_zmod_val x]
  rw [show liftMultiple p j (x.val : Residue p j) = (p * x.val : ℕ) by
    simp only [liftMultiple, ZMod.natCast_zmod_val]]
  simp only [← Nat.cast_mul]
  rw [← Int.cast_natCast (R := Residue p (j + 1)), ← Int.cast_natCast (R := Residue p j),
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  rw [pow_succ']
  push_cast
  congr 1
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpj : (p : ℂ)^j ≠ 0 := pow_ne_zero _ hp
  field_simp
/-- Ramanujan sum at a prime-power conductor, with the standard positive phase. -/
noncomputable def Ramanujan (j : ℕ) (t : Residue p j) : ℂ :=
  ∑ u : Slot p j, ZMod.stdAddChar (t * (u : Residue p j))
theorem ramanujan_eq (j : ℕ) (t : Residue p (j + 1)) :
    Ramanujan p (j + 1) t =
      (if t = 0 then ((p ^ (j + 1) : ℕ) : ℂ) else 0) -
      (if reduce p (j + 1) j (Nat.le_succ j) t = 0 then ((p ^ j : ℕ) : ℂ) else 0) := by
  classical
  have hu := Fintype.sum_equiv (unitEquivSubtype p (j + 1))
    (fun b : Slot p (j + 1) ↦ ZMod.stdAddChar (t * (b : Residue p (j + 1))))
    (fun b : {b : Residue p (j + 1) // IsUnit b} ↦ ZMod.stdAddChar (t * b.1)) (fun _ ↦ rfl)
  have hnu := Fintype.sum_equiv (nonunitEquiv p j)
    (fun x : Residue p j ↦ ZMod.stdAddChar (t * liftMultiple p j x))
    (fun b : {b : Residue p (j + 1) // ¬ IsUnit b} ↦ ZMod.stdAddChar (t * b.1)) (fun _ ↦ rfl)
  have h := Fintype.sum_subtype_add_sum_subtype (fun b : Residue p (j + 1) ↦ IsUnit b)
    (fun b ↦ ZMod.stdAddChar (t * b))
  have hn : ∑ x : Residue p j, ZMod.stdAddChar (t * liftMultiple p j x) =
      if reduce p (j + 1) j (Nat.le_succ j) t = 0 then ((p ^ j : ℕ) : ℂ) else 0 := by
    calc
      _ = ∑ x : Residue p j, ZMod.stdAddChar (reduce p (j + 1) j (Nat.le_succ j) t * x) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [mul_comm t, liftMultiple_character, mul_comm x]
      _ = _ := additive_orthogonality _ _
  rw [← hu, ← hnu, hn, additive_orthogonality (p ^ (j + 1)) t] at h
  exact eq_sub_of_add_eq h
end Ramanujan
/-! ### Exact size of every positive-depth unit fiber -/

section FiberCard
variable (p : ℕ) [Fact p.Prime]
local instance primePowerNonzeroCard (d : ℕ) : NeZero (p ^ d) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
private def fiberRep (k j : ℕ) (u : Slot p k) (a : Fin (p ^ (k - j))) : ℕ :=
  (u.val : Residue p k).val % p ^ j + p ^ j * a.val
private theorem fiberRep_modEq (k j : ℕ) (u : Slot p k) (a : Fin (p ^ (k - j))) :
    fiberRep p k j u a ≡ (u.val : Residue p k).val [MOD p ^ j] := by
  simp [fiberRep, Nat.ModEq, Nat.add_mod]
private theorem fiberRep_lt (k j : ℕ) (hjk : j ≤ k) (u : Slot p k)
    (a : Fin (p ^ (k - j))) : fiberRep p k j u a < p ^ k := by
  have hpow : p ^ j * p ^ (k - j) = p ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hjk]
  rw [← hpow]
  have hmod := Nat.mod_lt (u.val : Residue p k).val (NeZero.pos (p ^ j))
  have hs : a.val + 1 ≤ p ^ (k - j) := a.isLt
  calc
    fiberRep p k j u a < p ^ j * (a.val + 1) := by
      unfold fiberRep
      rw [Nat.mul_add, Nat.mul_one]
      omega
    _ ≤ p ^ j * p ^ (k - j) := Nat.mul_le_mul_left _ hs
private theorem fiberRep_isUnit (k j : ℕ) (hj0 : 0 < j) (hjk : j ≤ k) (u : Slot p k)
    (a : Fin (p ^ (k - j))) : IsUnit (fiberRep p k j u a : Residue p k) := by
  have hp := (Fact.out : p.Prime)
  have hu : ¬p ∣ (u.val : Residue p k).val := by
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (hj0.trans_le hjk)).mp
    simpa only [ZMod.natCast_zmod_val] using u.isUnit
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (hj0.trans_le hjk)).mpr
  exact fun hd ↦ hu (((fiberRep_modEq p k j u a).dvd_iff (dvd_pow_self p hj0.ne')).mp hd)
private noncomputable def fiberUnit (k j : ℕ) (hj0 : 0 < j) (hjk : j ≤ k)
    (u : Slot p k) (a : Fin (p ^ (k - j))) : Slot p k :=
  (fiberRep_isUnit p k j hj0 hjk u a).unit
private theorem fiberUnit_value (k j : ℕ) (hj0 : 0 < j) (hjk : j ≤ k)
    (u : Slot p k) (a : Fin (p ^ (k - j))) :
    ((fiberUnit p k j hj0 hjk u a : Slot p k).val : Residue p k).val =
      fiberRep p k j u a := by
  unfold fiberUnit
  rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt (fiberRep_lt p k j hjk u a)]
private noncomputable def fiberEquiv (k j : ℕ) (hj0 : 0 < j) (hjk : j ≤ k) (u : Slot p k) :
    Fin (p ^ (k - j)) ≃ {v : Slot p k // v ∈ fiber (SameFiber p k j) u} :=
  Equiv.ofBijective (fun a ↦ ⟨fiberUnit p k j hj0 hjk u a, by
    rw [mem_fiber, SameFiber, fiberUnit_value]
    exact (fiberRep_modEq p k j u a).symm⟩)
    ⟨fun a b h ↦ by
      apply Fin.ext
      have he := congrArg (fun v : {v : Slot p k // v ∈ fiber (SameFiber p k j) u} ↦
        (v.1.val : Residue p k).val) h
      simp only [fiberUnit_value, fiberRep, Nat.add_right_inj] at he
      exact Nat.eq_of_mul_eq_mul_left (NeZero.pos (p ^ j)) he,
    fun v ↦ by
      have hv : SameFiber p k j u v.1 := (mem_fiber _).mp v.2
      have hfactor : p ^ j * p ^ (k - j) = p ^ k := by
        rw [← pow_add, Nat.add_sub_of_le hjk]
      let a : Fin (p ^ (k - j)) := ⟨(v.1.val : Residue p k).val / p ^ j, by
        apply (Nat.div_lt_iff_lt_mul (NeZero.pos (p ^ j))).mpr
        rw [mul_comm, hfactor]
        exact ZMod.val_lt _⟩
      refine ⟨a, Subtype.ext (Units.ext (ZMod.val_injective (p ^ k) ?_))⟩
      rw [fiberUnit_value]
      unfold fiberRep
      rw [show (u.val : Residue p k).val % p ^ j = (v.1.val : Residue p k).val % p ^ j
        from hv]
      exact Nat.mod_add_div _ _⟩
theorem fiber_card (k j : ℕ) (hj0 : 0 < j) (hjk : j ≤ k) (u : Slot p k) :
    (fiber (SameFiber p k j) u).card = p ^ (k - j) := by
  simpa using (Fintype.card_congr (fiberEquiv p k j hj0 hjk u)).symm
theorem E_entry (k j : ℕ) (hj0 : 0 < j) (hjk : j ≤ k) (u v : Slot p k)
    [Decidable (SameFiber p k j u v)] :
    E p k j u v = if SameFiber p k j u v then (p ^ (k - j) : ℂ)⁻¹ else 0 := by
  unfold E
  rw [fiberAverage_entry, fiber_card p k j hj0 hjk u, Nat.cast_pow]
end FiberCard
open scoped BigOperators

/-! ### Algebraic stationary phase and the hyperbolic chart -/

section PhaseAlgebra
variable {R : Type*} [CommRing R]
theorem inverse_add_sqzero (u ui d : R) (hu : u * ui = 1) (hd : d ^ 2 = 0) :
    (u + d) * (ui - d * ui ^ 2) = 1 := by
  calc
    (u + d) * (ui - d * ui ^ 2) =
        u * ui + d * ui * (1 - u * ui) - d ^ 2 * ui ^ 2 := by ring
    _ = 1 := by rw [hu, hd]; ring
theorem inverse_add_cubezero (u ui d : R) (hu : u * ui = 1) (hd : d ^ 3 = 0) :
    (u + d) * (ui - d * ui ^ 2 + d ^ 2 * ui ^ 3) = 1 := by
  calc
    (u + d) * (ui - d * ui ^ 2 + d ^ 2 * ui ^ 3) =
        u * ui + d * ui * (1 - u * ui) +
          d ^ 2 * ui ^ 2 * (u * ui - 1) + d ^ 3 * ui ^ 3 := by ring
    _ = 1 := by rw [hu, hd]; ring
theorem phase_linear_add (u ui d D : R) :
    (u + d) + D * (ui - d * ui ^ 2) =
      (u + D * ui) + d * (1 - D * ui ^ 2) := by ring
theorem phase_critical_quadratic (u ui d : R) (hu : u * ui = 1) :
    (u + d) + u ^ 2 * (ui - d * ui ^ 2 + d ^ 2 * ui ^ 3) =
      2 * u + d ^ 2 * ui := by
  calc
    (u + d) + u ^ 2 * (ui - d * ui ^ 2 + d ^ 2 * ui ^ 3) =
        u + u * (u * ui) + d * (1 - (u * ui) ^ 2) +
          d ^ 2 * ui * (u * ui) ^ 2 := by ring
    _ = 2 * u + d ^ 2 * ui := by rw [hu]; ring
theorem hyperbolic_chart_forward (z zi a κ : R) (hz : z * zi = 1) :
    κ * (z + a * zi) ^ 2 - κ * (z - a * zi) ^ 2 = 4 * κ * a := by
  calc
    κ * (z + a * zi) ^ 2 - κ * (z - a * zi) ^ 2 =
        4 * κ * a * (z * zi) := by ring
    _ = 4 * κ * a := by rw [hz, mul_one]
theorem hyperbolic_chart_backward (s t z zi a i2 : R)
    (h2 : 2 * i2 = 1) (hz : z * zi = 1)
    (hsum : 2 * z = s + t) (hquad : s ^ 2 - t ^ 2 = 4 * a) :
    s = z + a * zi ∧ t = z - a * zi := by
  have hdiff : s - t = 2 * a * zi := by
    calc
      s - t = (s - t) * (2 * i2) * (z * zi) := by rw [h2, hz, mul_one, mul_one]
      _ = ((2 * z) * (s - t)) * i2 * zi := by ring
      _ = (s ^ 2 - t ^ 2) * i2 * zi := by rw [hsum]; ring
      _ = (2 * a * zi) * (2 * i2) := by rw [hquad]; ring
      _ = 2 * a * zi := by rw [h2, mul_one]
  constructor
  · calc
      s = s * (2 * i2) := by rw [h2, mul_one]
      _ = ((s + t) + (s - t)) * i2 := by ring
      _ = (z + a * zi) * (2 * i2) := by rw [← hsum, hdiff]; ring
      _ = z + a * zi := by rw [h2, mul_one]
  · calc
      t = t * (2 * i2) := by rw [h2, mul_one]
      _ = ((s + t) - (s - t)) * i2 := by ring
      _ = (z - a * zi) * (2 * i2) := by rw [← hsum, hdiff]; ring
      _ = z - a * zi := by rw [h2, mul_one]
theorem hyperbolic_phase_sum (z zi w wi a κ : R) :
    κ * (z + a * zi) * (w + a * wi) + κ * (z - a * zi) * (w - a * wi) =
      2 * κ * (z * w + a ^ 2 * (zi * wi)) := by ring
theorem hyperbolic_phase_difference (z zi w wi a κ : R) :
    κ * (z + a * zi) * (w + a * wi) - κ * (z - a * zi) * (w - a * wi) =
      2 * κ * a * (z * wi + w * zi) := by ring
theorem centered_top_congruence (p s t x y z i4 : R)
    (h4 : 4 * i4 = 1) (hx : x ^ 2 = (p + 2 * s) * (p + 2 * t))
    (hy : y ^ 2 = (p - 2 * s) * (p - 2 * t)) (hz : x + y = 4 * z) :
    4 * (4 * z ^ 2 - p ^ 2) * (z ^ 2 - s * t) + p ^ 2 * (s - t) ^ 2 = 0 := by
  have hv : z * (x - y) = p * (s + t) := by
    calc
      z * (x - y) = (4 * z) * (x - y) * i4 := by
        calc
          z * (x - y) = z * (x - y) * (4 * i4) := by rw [h4, mul_one]
          _ = _ := by ring
      _ = (x ^ 2 - y ^ 2) * i4 := by rw [← hz]; ring
      _ = p * (s + t) * (4 * i4) := by rw [hx, hy]; ring
      _ = p * (s + t) := by rw [h4, mul_one]
  have hv2 : (x - y) ^ 2 = 4 * p ^ 2 + 16 * s * t - 16 * z ^ 2 := by
    calc
      (x - y) ^ 2 = 2 * x ^ 2 + 2 * y ^ 2 - (x + y) ^ 2 := by ring
      _ = 4 * p ^ 2 + 16 * s * t - 16 * z ^ 2 := by rw [hx, hy, hz]; ring
  calc
    4 * (4 * z ^ 2 - p ^ 2) * (z ^ 2 - s * t) + p ^ 2 * (s - t) ^ 2 =
        (p * (s + t)) ^ 2 - z ^ 2 * (4 * p ^ 2 + 16 * s * t - 16 * z ^ 2) := by ring
    _ = 0 := by rw [← hv, ← hv2]; ring
end PhaseAlgebra

section CharacterSums
theorem digit_sum_cancels {A : Type*} [AddGroup A] [Fintype A]
    (f : A → ℂ) (t : A) (ω : ℂ) (hω : ω ≠ 1)
    (hf : ∀ x, f (x + t) = ω * f x) :
    (∑ x, f x) = 0 := by
  have hshift : (∑ x, f x) = ω * ∑ x, f x := by
    calc
      (∑ x, f x) = ∑ x, f (x + t) := (Equiv.sum_comp (Equiv.addRight t) f).symm
      _ = ω * ∑ x, f x := by simp_rw [hf, Finset.mul_sum]
  have hz : (ω - 1) * (∑ x, f x) = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hω)
theorem additive_digit_orthogonality {R : Type*} [CommRing R] [Fintype R]
    (ψ : AddChar R ℂ) (a t : R) (ht : ψ (a * t) ≠ 1) :
    (∑ x : R, ψ (a * x)) = 0 := by
  apply digit_sum_cancels _ t (ψ (a * t)) ht
  intro x
  rw [mul_add, AddChar.map_add_eq_mul, mul_comm]
theorem mellin_gram {G : Type*} [Group G] [Fintype G]
    (χ : G →* ℂ) (f : G → ℂ) (hχ : ∀ y, χ y * star (χ y) = 1) :
    (∑ x, χ x * f x) * star (∑ x, χ x * f x) =
      ∑ u, χ u * ∑ y, f (u * y) * star (f y) := by
  calc
    (∑ x, χ x * f x) * star (∑ x, χ x * f x) =
        ∑ y, ∑ x, (χ x * f x) * star (χ y * f y) := by
      rw [star_sum, Finset.mul_sum]
      simp_rw [Finset.sum_mul]
    _ = ∑ y, ∑ u, (χ (u * y) * f (u * y)) * star (χ y * f y) := by
      apply Finset.sum_congr rfl
      intro y _
      exact (Equiv.sum_comp (Equiv.mulRight y) (fun x => (χ x * f x) * star (χ y * f y))).symm
    _ = ∑ y, ∑ u, χ u * (f (u * y) * star (f y)) := by
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro u _
      rw [map_mul, star_mul]
      calc
        (χ u * χ y * f (u * y)) * (star (f y) * star (χ y)) =
            (χ y * star (χ y)) * (χ u * (f (u * y) * star (f y))) := by ring
        _ = _ := by rw [hχ, one_mul]
    _ = ∑ u, χ u * ∑ y, f (u * y) * star (f y) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
end CharacterSums

/-! ### Mellin coefficients and coarse fibers -/

section ConductorSums
variable {G : Type*} [Group G] [Fintype G]
theorem multiplicative_digit_sum_cancels (f : G → ℂ) (t : G) (ω : ℂ)
    (hω : ω ≠ 1) (hf : ∀ y, f (t * y) = ω * f y) :
    (∑ y, f y) = 0 := by
  have hshift : (∑ y, f y) = ω * ∑ y, f y := by
    calc
      (∑ y, f y) = ∑ y, f (t * y) := (Equiv.sum_comp (Equiv.mulLeft t) f).symm
      _ = ω * ∑ y, f y := by simp_rw [hf, Finset.mul_sum]
  have hz : (ω - 1) * (∑ y, f y) = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hω)
theorem nontrivial_character_sum_zero (χ : G →* ℂ) (u : G) (hu : χ u ≠ 1) :
    (∑ y, χ y) = 0 := by
  exact multiplicative_digit_sum_cancels χ u (χ u) hu (fun y => map_mul χ u y)
theorem imprimitive_mellin_zero (χ : G →* ℂ) (f : G → ℂ) (t : G) (ω : ℂ)
    (hχ : χ t = 1) (hω : ω ≠ 1) (hf : ∀ y, f (t * y) = ω * f y) :
    (∑ y, χ y * f y) = 0 := by
  apply multiplicative_digit_sum_cancels _ t ω hω
  intro y
  rw [map_mul, hχ, one_mul, hf]
  ring
def hankel (f v : G → ℂ) (x : G) : ℂ :=
  ∑ y, f (x * y) * v y
theorem hankel_mellin (f : G → ℂ) (χ : G →* ℂ) (x : G) :
    hankel f χ x = χ x⁻¹ * (∑ z, χ z * f z) := by
  unfold hankel
  calc
    (∑ y, f (x * y) * χ y) = ∑ z, f (x * (x⁻¹ * z)) * χ (x⁻¹ * z) :=
      (Equiv.sum_comp (Equiv.mulLeft x⁻¹) (fun y => f (x * y) * χ y)).symm
    _ = χ x⁻¹ * (∑ z, χ z * f z) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      simp [← mul_assoc]
      ring
theorem primitive_correlation_sum [DecidableEq G] (χ : G →* ℂ) (corr : G → ℂ)
    (fiber : Finset G) (m q : ℂ) (hχ : ∑ u ∈ fiber, χ u = 0)
    (hcorr : ∀ u, corr u = (if u = 1 then q else 0) -
      (if u ∈ fiber then m else 0)) :
    (∑ u, χ u * corr u) = q := by
  classical
  have h1 : (∑ u : G, if u = 1 then χ u * q else 0) = q := by simp
  have hf : (∑ u : G, if u ∈ fiber then χ u * m else 0) = 0 := by
    rw [← Finset.sum_filter]
    have heq : Finset.univ.filter (· ∈ fiber) = fiber := by ext z; simp
    rw [heq, ← Finset.sum_mul, hχ, zero_mul]
  simp_rw [hcorr, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
  rw [h1, hf, sub_zero]
theorem monomial_counting_energy {ι : Type*} [Fintype ι]
    (σ : ι ≃ ι) (a v : ι → ℂ) (q : ℝ) (ha : ∀ i, Complex.normSq (a i) = q) :
    (∑ i, Complex.normSq (a i * v (σ i))) = q * (∑ i, Complex.normSq (v i)) := by
  simp_rw [Complex.normSq_mul, ha, ← Finset.mul_sum]
  rw [Equiv.sum_comp σ (fun i => Complex.normSq (v i))]
end ConductorSums
open scoped BigOperators

section ReducedRootDifferences
theorem valuationRootDifferenceSquare {R : Type*} [CommRing R] (κ s Δ : R) :
    (κ * (s + Δ)^2 - κ * s^2)^2 + (κ * Δ^2)^2 =
      (κ * Δ^2) * (2 * (κ * (s + Δ)^2 + κ * s^2)) := by
  ring
theorem valuationReducedCongruence {D m x lam Y : ℤ} (hD : D ≠ 0)
    (h : (D^2 * m) ∣ (D*x)^2 + (D^2 * lam)^2 - (D^2 * lam)*Y) :
    m ∣ x^2 + D^2*lam^2 - lam*Y := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hD)
  calc
    D^2 * (x^2 + D^2*lam^2 - lam*Y) =
        (D*x)^2 + (D^2 * lam)^2 - (D^2 * lam)*Y := by ring
    _ = (D^2 * m) * c := hc
    _ = D^2 * (m*c) := by ring
theorem balancedReducedCongruence {p : ℤ} {h a : ℕ} (hp : p ≠ 0) (ha : a ≤ h)
    (x lam Y : ℤ)
    (hcong : p^(2*h) ∣ (p^a*x)^2 + ((p^a)^2 * lam)^2 - ((p^a)^2 * lam)*Y) :
    p^(2*(h-a)) ∣ x^2 + (p^a)^2*lam^2 - lam*Y := by
  apply valuationReducedCongruence (pow_ne_zero a hp)
  convert hcong using 1
  rw [← pow_mul, ← pow_add]
  congr 1
  omega
theorem rootDifferenceRecoversLeft {R : Type*} [CommRing R]
    {κ δ s t : R} (hU : IsUnit (2 * κ * δ))
    (heq : κ * (s + δ)^2 - κ * s^2 = κ * (t + δ)^2 - κ * t^2) :
    s = t := by
  apply hU.mul_left_inj.mp
  linear_combination heq
theorem reducedBoxFiberCard {ι : Type*} (S : Finset ι) (X : ι → ℤ) (B : ℕ)
    (hb : ∀ s ∈ S, X s ∈ Finset.Icc (-(B : ℤ)) (B : ℤ))
    (hi : Set.InjOn X (↑S : Set ι)) :
    S.card ≤ 2 * B + 1 := by
  classical
  have h := Finset.card_le_card_of_injOn X hb hi
  rw [Int.card_Icc] at h
  omega
end ReducedRootDifferences

section PairedTraceArithmetic
variable {ι : Type*} [DecidableEq ι]
def rootCyclePairContribution (a b c d : ι) : ℤ :=
  (if c = a then 4 else 0) + (if d = b then 4 else 0) -
    (if c = a ∧ d = b then 2 else 0)
theorem pairedContribution_values (a b c d : ι) :
    rootCyclePairContribution a b c d =
      if c = a then (if d = b then 6 else 4) else (if d = b then 4 else 0) := by
  by_cases ha : c = a <;> by_cases hb : d = b <;> simp [rootCyclePairContribution, ha, hb]
variable [Fintype ι]
private theorem sumPairedDelta (a : ι) (x : ℤ) :
    (∑ i : ι, if i = a then x else 0) = x := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · simp
theorem pairedTraceMainTerm :
    (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, rootCyclePairContribution a b c d) =
      8 * (Fintype.card ι : ℤ)^3 - 2 * (Fintype.card ι : ℤ)^2 := by
  let n := (Fintype.card ι : ℤ)
  have h (a b : ι) :
      (∑ c : ι, ∑ d : ι, rootCyclePairContribution a b c d) = 8*n - 2 := by
    unfold rootCyclePairContribution
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h₁ (c : ι) : (∑ d : ι, (ite (c = a) 4 0 : ℤ)) =
        if c = a then n*4 else 0 := by
      by_cases hc : c = a <;> simp [hc, n]
    have h₃ (c : ι) : (∑ d : ι, (ite (c = a ∧ d = b) 2 0 : ℤ)) =
        if c = a then 2 else 0 := by
      by_cases hc : c = a
      · simpa only [hc, true_and, ite_true] using sumPairedDelta b 2
      · simp [hc]
    simp only [h₁, h₃, sumPairedDelta, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [n]
    ring
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  dsimp [n]
  ring
end PairedTraceArithmetic

section HighestTwoDigitExtraction
variable {m d : ℕ} [NeZero m] [NeZero (m*d)]
def topDigitReduce : ZMod (m*d) →+* ZMod m :=
  ZMod.castHom (dvd_mul_right m d) (ZMod m)
private theorem topDigitChar (t : ZMod m) (z : ZMod (m*d)) :
    ZMod.stdAddChar ((d : ZMod (m*d)) * (t.val : ZMod (m*d)) * z) =
      ZMod.stdAddChar (t * topDigitReduce z) := by
  obtain ⟨j, rfl⟩ := ZMod.natCast_zmod_surjective z
  rw [show topDigitReduce (j : ZMod (m*d)) = (j : ZMod m) by simp]
  have ht : (t.val : ZMod m) = t := ZMod.natCast_zmod_val t
  rw [show (d : ZMod (m*d)) * (t.val : ZMod (m*d)) * (j : ZMod (m*d)) =
    ((d*t.val*j : ℕ) : ZMod (m*d)) by simp only [Nat.cast_mul]]
  rw [show t * (j : ZMod m) = ((t.val*j : ℕ) : ZMod m) by simp only [Nat.cast_mul, ht]]
  have hlarge : ZMod.stdAddChar ((d*t.val*j : ℕ) : ZMod (m*d)) =
      Complex.exp (2 * Real.pi * Complex.I * ((d*t.val*j : ℕ) : ℂ) / (↑(m*d) : ℂ)) := by
    simpa only [Int.cast_natCast] using
      (ZMod.stdAddChar_coe (N := m*d) ((d*t.val*j : ℕ) : ℤ))
  have hsmall : ZMod.stdAddChar ((t.val*j : ℕ) : ZMod m) =
      Complex.exp (2 * Real.pi * Complex.I * ((t.val*j : ℕ) : ℂ) / (m : ℂ)) := by
    simpa only [Int.cast_natCast] using
      (ZMod.stdAddChar_coe (N := m) ((t.val*j : ℕ) : ℤ))
  rw [hlarge, hsmall]
  apply congrArg Complex.exp
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hd : d ≠ 0 := by
    intro hh
    exact NeZero.ne (m*d) (by simp [hh])
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  push_cast
  field_simp
theorem topDigitOrthogonality (b₀ z : ZMod (m*d)) :
    (∑ t : ZMod m, ZMod.stdAddChar ((b₀ + (d : ZMod (m*d)) * (t.val : ZMod (m*d))) * z)) =
      if topDigitReduce z = 0 then (m : ℂ) * ZMod.stdAddChar (b₀*z) else 0 := by
  simp_rw [add_mul, AddChar.map_add_eq_mul, topDigitChar, ← Finset.mul_sum]
  have h : (∑ t : ZMod m, ZMod.stdAddChar (t * topDigitReduce z)) =
      if topDigitReduce z = 0 then (m : ℂ) else 0 := by
    by_cases h : topDigitReduce z = 0 <;>
      simpa only [ZMod.card, h, ite_true, ite_false, Nat.cast_zero] using
        AddChar.sum_mulShift (topDigitReduce z) (ZMod.isPrimitive_stdAddChar m)
  rw [h]
  split_ifs <;> simp [mul_comm]
theorem topTwoDigitOrthogonality {p a : ℕ} [NeZero (p^2)] [NeZero (p^2*p^a)]
    (b₀ z : ZMod (p^2*p^a)) :
    (∑ t : ZMod (p^2), ZMod.stdAddChar ((b₀ + (p^a : ZMod (p^2*p^a)) * (t.val : ZMod (p^2*p^a))) * z)) =
      if topDigitReduce z = (0 : ZMod (p^2)) then
        ((p^2 : ℕ) : ℂ) * ZMod.stdAddChar (b₀*z) else 0 := by
  simpa only [Nat.cast_pow] using (topDigitOrthogonality (m := p^2) (d := p^a) b₀ z)
theorem topDigitParamInjective (b₀ : ZMod (m*d)) :
    Function.Injective (fun t : ZMod m => b₀ + (d : ZMod (m*d)) * (t.val : ZMod (m*d))) := by
  have hd : 0 < d := by
    have hn := NeZero.ne (m*d)
    by_contra! h
    have hd : d = 0 := by omega
    simp [hd] at hn
  have hval (t : ZMod m) :
      ((d : ZMod (m*d)) * (t.val : ZMod (m*d))).val = d*t.val := by
    rw [← Nat.cast_mul]
    apply ZMod.val_natCast_of_lt
    calc
      d*t.val < d*m := Nat.mul_lt_mul_of_pos_left t.val_lt hd
      _ = m*d := Nat.mul_comm _ _
  intro a b h
  have h := congrArg ZMod.val (add_left_cancel h)
  rw [hval, hval] at h
  exact ZMod.val_injective m (Nat.eq_of_mul_eq_mul_left hd h)
theorem topDigitWeightedExtraction {ι : Type*} [Fintype ι]
    (coefficient : ι → ℂ) (phase : ι → ZMod (m*d)) (b₀ : ZMod (m*d)) :
    (∑ t : ZMod m, ∑ i : ι,
      coefficient i * ZMod.stdAddChar ((b₀ + (d : ZMod (m*d)) * (t.val : ZMod (m*d))) * phase i))
      = (m : ℂ) * ∑ i : ι,
        if topDigitReduce (phase i) = 0 then
          coefficient i * ZMod.stdAddChar (b₀ * phase i)
        else 0 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, topDigitOrthogonality]
  by_cases h : topDigitReduce (phase i) = 0
  · simp only [h, ite_true]
    ring
  · simp [h]
end HighestTwoDigitExtraction

section MomentBounds
theorem evenSignedCycleFactor {R : Type*} [CommRing R] (a b c d u v : R) :
    a*b + u*b*c + u*v*c*d + v*d*a = (a+u*c)*(b+v*d) := by
  ring
theorem oddSignedCycleFactor {R : Type*} [CommRing R] (a b c d : R) :
    a*b - b*c + c*d + d*a = (a-c)*b + (a+c)*d := by
  ring
theorem firstMomentPairedRatio (n : ℝ) (hn : n ≠ 0) :
    (2*n)*(16*n^3 - 4*n^2)/(4*n^2)^2 = 2 - 1/(2*n) := by
  field_simp
  ring
theorem normalizationMomentPointwise {A R : ℝ}
    (hA₀ : 0 ≤ A) (hA₂ : A ≤ 2) (hR : 0 ≤ R) :
    |R - A^2*R| ≤ 3*R*|A-1| := by
  have hA : 0 ≤ 1 + A := by linarith
  calc
    |R - A^2*R| = |((1 - A)*(1 + A))*R| := by
      congr 1
      ring
    _ = ((1 + A)*R)*|A-1| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hR, abs_sub_comm (1 : ℝ) A]
      ring
    _ ≤ 3*R*|A-1| := by
      gcongr
      linarith
theorem normalizationMomentBootstrap {r b D : ℝ}
    (hr : 0 ≤ r) (hD : 0 ≤ D) (hclose : |r-b| ≤ 3*Real.sqrt (D*r)) :
    r ≤ 2*b + 9*D := by
  have hs : (Real.sqrt (D*r))^2 = D*r := Real.sq_sqrt (mul_nonneg hD hr)
  have hnon1 : 0 ≤ 3*Real.sqrt (D*r) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hnon2 : 0 ≤ (r+9*D)/2 := by linarith
  have hsq : (3*Real.sqrt (D*r))^2 ≤ ((r+9*D)/2)^2 := by
    nlinarith [sq_nonneg (r-9*D)]
  have hhalf : 3*Real.sqrt (D*r) ≤ (r+9*D)/2 := (sq_le_sq₀ hnon1 hnon2).mp hsq
  have habs : r-b ≤ |r-b| := le_abs_self _
  linarith
theorem normalizedSecondMomentError {r b D : ℝ}
    (hr : 0 ≤ r) (hD : 0 ≤ D) (hclose : |r-b| ≤ 3*Real.sqrt (D*r)) :
    |r-2| ≤ |b-2| + 3*Real.sqrt (D*(2*b+9*D)) := by
  have hrb := normalizationMomentBootstrap hr hD hclose
  calc
    |r-2| = |(r-b)+(b-2)| := by rw [sub_add_sub_cancel]
    _ ≤ |r-b| + |b-2| := abs_add_le _ _
    _ ≤ |b-2| + 3*Real.sqrt (D*(2*b+9*D)) := by
      rw [add_comm |b-2|]
      exact add_le_add
        (hclose.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hrb hD))
          (by norm_num))) le_rfl
end MomentBounds

section SignedCycleGauge
theorem oddCycleSignGauge {R : Type*} [CommRing R] (a b c d e₁ e₂ e₃ e₄ : R)
    (h₁ : e₁^2 = 1) (h₂ : e₂^2 = 1) (h₄ : e₄^2 = 1)
    (hpar : e₁*e₂*e₃*e₄ = -1) :
    e₁*a*b + e₂*b*c + e₃*c*d + e₄*d*a =
      (a - (-(e₁*e₂)*c)) * (e₁*b) + (a + (-(e₁*e₂)*c)) * (e₄*d) := by
  have h₃ : e₃ = -(e₁*e₂*e₄) := by
    calc
      e₃ = (e₁^2*e₂^2*e₄^2)*e₃ := by rw [h₁, h₂, h₄]; simp
      _ = (e₁*e₂*e₃*e₄)*(e₁*e₂*e₄) := by ring
      _ = -(e₁*e₂*e₄) := by rw [hpar]; ring
  rw [h₃]
  linear_combination -(b*c*e₂)*h₁
theorem signedCycleMobiusInjective {R : Type*} [CommRing R] {u v : R}
    (h₂ : IsUnit (2 : R)) (h : (1-u)*(1+v) = (1-v)*(1+u)) : u = v := by
  apply h₂.mul_left_inj.mp
  linear_combination -h
theorem shortProductCongruenceIsEquality {m x y z w : ℤ} (hm : 0 < m)
    (hshort : |x*y-z*w| < m) (hcong : m ∣ x*y-z*w) : x*y = z*w := by
  obtain ⟨k, hk⟩ := hcong
  by_contra h
  have hk₀ : k ≠ 0 := by
    intro hn
    rw [hn, mul_zero, sub_eq_zero] at hk
    exact h hk
  have hk₁ : 1 ≤ |k| := by
    have hpos : 0 < |k| := abs_pos.mpr hk₀
    omega
  rw [hk, abs_mul, abs_of_pos hm] at hshort
  have hlarge := mul_le_mul_of_nonneg_left hk₁ hm.le
  linarith
theorem linearValuationCongruence {D m x y : ℤ} (hD : D ≠ 0)
    (h : (D*m) ∣ D*x-D*y) : m ∣ x-y := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c, mul_left_cancel₀ hD ?_⟩
  linear_combination hc
end SignedCycleGauge
open scoped BigOperators

/-! ### Exact digit and Gauss sums, and twisted-ratio cancellation -/

section ExactFiniteDigits
variable {D : Type*} [CommRing D] [Fintype D] [DecidableEq D]
theorem stationary_linear_digit_sum (ψ : AddChar D ℂ) (A : ℂ) (l : D)
    (hψ : ∀ a : D, a ≠ 0 → ∃ t, ψ (a * t) ≠ 1) :
    (∑ x : D, A * ψ (l * x)) = if l = 0 then (Fintype.card D : ℂ) * A else 0 := by
  by_cases hl : l = 0
  · simp [hl, AddChar.map_zero_eq_one, nsmul_eq_mul]
  · obtain ⟨t, ht⟩ := hψ l hl
    rw [← Finset.mul_sum, additive_digit_orthogonality ψ l t ht, mul_zero, ite_eq_right hl]
theorem stationary_quadratic_digit_sum (ψ : AddChar D ℂ) (A : ℂ) (l lam : D)
    (hψ : ∀ a : D, a ≠ 0 → ∃ t, ψ (a * t) ≠ 1) :
    (∑ z : D × D, A * ψ (l * z.2 + lam * z.1 ^ 2)) =
      if l = 0 then (Fintype.card D : ℂ) * A * (∑ x : D, ψ (lam * x ^ 2)) else 0 := by
  rw [Fintype.sum_prod_type]
  have heq (x : D) : (∑ y : D, A * ψ (l * y + lam * x ^ 2)) =
      (∑ y : D, A * ψ (l * y)) * ψ (lam * x ^ 2) := by
    simp_rw [AddChar.map_add_eq_mul, Finset.sum_mul, mul_assoc]
  simp_rw [heq, stationary_linear_digit_sum ψ A l hψ, ← Finset.mul_sum]
  split <;> simp
end ExactFiniteDigits

section GaussMagnitude
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
omit [DecidableEq F] in
theorem quadratic_gauss_gram (ψ : AddChar F ℂ) (lam : F)
    (hunit : ∀ z, ψ z * star (ψ z) = 1) :
    (∑ x : F, ψ (lam * x ^ 2)) * star (∑ x : F, ψ (lam * x ^ 2)) =
      ∑ d : F, ∑ y : F, ψ (lam * (d ^ 2 + 2 * d * y)) := by
  have hstar (z : F) : star (ψ z) = ψ (-z) := by
    have hone : ψ (-z) * ψ z = 1 := by
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
    calc
      star (ψ z) = (ψ (-z) * ψ z) * star (ψ z) := by rw [hone, one_mul]
      _ = ψ (-z) * (ψ z * star (ψ z)) := by rw [mul_assoc]
      _ = _ := by rw [hunit, mul_one]
  calc
    (∑ x : F, ψ (lam * x ^ 2)) * star (∑ x : F, ψ (lam * x ^ 2)) =
        ∑ y : F, ∑ x : F, ψ (lam * x ^ 2) * star (ψ (lam * y ^ 2)) := by
      rw [star_sum, Finset.mul_sum]
      simp_rw [Finset.sum_mul]
    _ = ∑ y : F, ∑ d : F, ψ (lam * (d + y) ^ 2) * star (ψ (lam * y ^ 2)) := by
      apply Finset.sum_congr rfl
      intro y _
      exact (Equiv.sum_comp (Equiv.addRight y) (fun x => ψ (lam * x ^ 2) * star (ψ (lam * y ^ 2)))).symm
    _ = ∑ y : F, ∑ d : F, ψ (lam * (d ^ 2 + 2 * d * y)) := by
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro d _
      rw [hstar, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    _ = ∑ d : F, ∑ y : F, ψ (lam * (d ^ 2 + 2 * d * y)) := Finset.sum_comm
theorem quadratic_gauss_normsq (ψ : AddChar F ℂ) (lam : F)
    (hlam : lam ≠ 0) (h2 : (2 : F) ≠ 0)
    (hunit : ∀ z, ψ z * star (ψ z) = 1)
    (hψ : ∀ a : F, a ≠ 0 → ∃ t, ψ (a * t) ≠ 1) :
    Complex.normSq (∑ x : F, ψ (lam * x ^ 2)) = Fintype.card F := by
  have hs := quadratic_gauss_gram ψ lam hunit
  change (∑ x : F, ψ (lam * x ^ 2)) * (starRingEnd ℂ) (∑ x : F, ψ (lam * x ^ 2)) = _ at hs
  rw [Complex.mul_conj] at hs
  have hval : (∑ d : F, ∑ y : F, ψ (lam * (d ^ 2 + 2 * d * y))) = (Fintype.card F : ℂ) := by
    refine (Finset.sum_eq_single 0 ?_ ?_).trans ?_
    · intro d _ hd
      have hp : lam * 2 * d ≠ 0 := mul_ne_zero (mul_ne_zero hlam h2) hd
      have heq (y : F) : lam * (d ^ 2 + 2 * d * y) = lam * d ^ 2 + (lam * 2 * d) * y := by ring
      simp_rw [heq, AddChar.map_add_eq_mul,
        stationary_linear_digit_sum ψ (ψ (lam * d ^ 2)) (lam * 2 * d) hψ, ite_eq_right hp]
    · simp
    · simp [AddChar.map_zero_eq_one]
  rw [hval] at hs
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_natCast] using hs)
end GaussMagnitude

section PrimitiveMagnitude
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
theorem primitive_mellin_normsq (χ : G →* ℂ) (f : G → ℂ) (fiber : Finset G)
    (m : ℂ) (q : ℝ) (hunit : ∀ u, χ u * star (χ u) = 1)
    (hsum : ∑ u ∈ fiber, χ u = 0)
    (hcorr : ∀ u : G, (∑ y, f (u * y) * star (f y)) =
      (if u = 1 then (q : ℂ) else 0) - (if u ∈ fiber then m else 0)) :
    Complex.normSq (∑ x, χ x * f x) = q := by
  have hs := mellin_gram χ f hunit
  rw [primitive_correlation_sum χ (fun u => ∑ y, f (u * y) * star (f y)) fiber
    m (q : ℂ) hsum hcorr] at hs
  change (∑ x, χ x * f x) * (starRingEnd ℂ) (∑ x, χ x * f x) = _ at hs
  rw [Complex.mul_conj] at hs
  exact Complex.ofReal_injective hs
end PrimitiveMagnitude

section NilpotentDigits
theorem prime_power_digit_nilpotent (p k h a : ℕ) (hle : k ≤ h * a)
    (x : ZMod (p ^ k)) : (((p : ZMod (p ^ k)) ^ h) * x) ^ a = 0 := by
  have hz : (p : ZMod (p ^ k)) ^ k = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hdeg : h * a = k + (h * a - k) := (Nat.add_sub_of_le hle).symm
  calc
    (((p : ZMod (p ^ k)) ^ h) * x) ^ a =
        (p : ZMod (p ^ k)) ^ (h * a) * x ^ a := by rw [mul_pow, ← pow_mul]
    _ = 0 := by rw [hdeg, pow_add, hz, zero_mul, zero_mul]
variable {R : Type*} [CommRing R]
theorem square_root_lift_step (u e invTwoU : R)
    (hi : (2 * u) * invTwoU = 1) (he : e ^ 2 = 0) :
    (u + e * invTwoU) ^ 2 = u ^ 2 + e := by
  calc
    (u + e * invTwoU) ^ 2 = u ^ 2 + e * ((2 * u) * invTwoU) + e ^ 2 * invTwoU ^ 2 := by ring
    _ = u ^ 2 + e := by rw [hi, he]; ring
theorem square_root_unique_same_branch (x y sumInv : R)
    (hunit : (x + y) * sumInv = 1) (hsq : x ^ 2 = y ^ 2) :
    x = y := by
  apply eq_of_sub_eq_zero
  calc
    x - y = (x - y) * ((x + y) * sumInv) := by rw [hunit, mul_one]
    _ = (x ^ 2 - y ^ 2) * sumInv := by ring
    _ = 0 := by rw [hsq, sub_self, zero_mul]
def twistedUnitPhase (c : R) (y : Rˣ) : R :=
  (y : R) + c * ((y⁻¹ : Rˣ) : R)
theorem twisted_ratio_phase_shift (u h y : Rˣ) (c : R)
    (hkill : c * (((u⁻¹ : Rˣ) : R) - 1) * (((h⁻¹ : Rˣ) : R) - 1) = 0) :
    (twistedUnitPhase c (u * (h * y)) - twistedUnitPhase c (h * y)) -
      (twistedUnitPhase c (u * y) - twistedUnitPhase c y) =
    ((u : R) - 1) * ((h : R) - 1) * (y : R) := by
  simp only [twistedUnitPhase, Units.val_mul, mul_inv_rev]
  linear_combination ((y⁻¹ : Rˣ) : R) * hkill
end NilpotentDigits

section FilteredCancellation
variable {G : Type*} [Group G] [Fintype G]
theorem multiplicative_residue_sum_cancels (P : G → Prop) [DecidablePred P]
    (f : G → ℂ) (t : G) (ω : ℂ) (hω : ω ≠ 1)
    (hmem : ∀ y, P (t * y) ↔ P y)
    (hf : ∀ y, P y → f (t * y) = ω * f y) :
    (∑ y ∈ Finset.univ.filter P, f y) = 0 := by
  rw [Finset.sum_filter]
  apply multiplicative_digit_sum_cancels _ t ω hω
  intro y
  by_cases hy : P y
  · simp [hy, (hmem y).mpr hy, hf y hy]
  · have hty : ¬ P (t * y) := fun h => hy ((hmem y).mp h)
    simp [hty, hy]
end FilteredCancellation

section ExplicitRatioCancellation
variable {R : Type*} [CommRing R]
def twistedRatioKernel (ψ : AddChar R ℂ) (c alpha : R) (u y : Rˣ) : ℂ :=
  ψ (alpha * (twistedUnitPhase c (u * y) - twistedUnitPhase c y))
theorem twisted_ratio_kernel_shift (ψ : AddChar R ℂ) (c alpha : R) (u h y : Rˣ)
    (hkill : c * (((u⁻¹ : Rˣ) : R) - 1) * (((h⁻¹ : Rˣ) : R) - 1) = 0) :
    twistedRatioKernel ψ c alpha u (h * y) =
      ψ (alpha * (((u : R) - 1) * ((h : R) - 1) * (y : R))) *
        twistedRatioKernel ψ c alpha u y := by
  unfold twistedRatioKernel
  rw [← AddChar.map_add_eq_mul]
  congr 1
  linear_combination alpha * twisted_ratio_phase_shift u h y c hkill
theorem twisted_ratio_residue_zero [Fintype Rˣ] (P : Rˣ → Prop) [DecidablePred P]
    (ψ : AddChar R ℂ) (c alpha shift : R) (u h : Rˣ)
    (hkill : c * (((u⁻¹ : Rˣ) : R) - 1) * (((h⁻¹ : Rˣ) : R) - 1) = 0)
    (hmem : ∀ y, P (h * y) ↔ P y) (hshift : ψ shift ≠ 1)
    (hlead : ∀ y, P y → alpha * (((u : R) - 1) * ((h : R) - 1) * (y : R)) = shift) :
    (∑ y ∈ Finset.univ.filter P, twistedRatioKernel ψ c alpha u y) = 0 := by
  apply multiplicative_residue_sum_cancels _ _ h (ψ shift) hshift hmem
  intro y hy
  rw [twisted_ratio_kernel_shift ψ c alpha u h y hkill, hlead y hy]
end ExplicitRatioCancellation

section StandardDigits
theorem standard_digit_nontrivial (n : ℕ) [NeZero n] (x : ZMod n) (hx : x ≠ 0) :
    (ZMod.stdAddChar : AddChar (ZMod n) ℂ) x ≠ 1 := by
  intro h
  apply hx
  apply ZMod.injective_stdAddChar
  simpa only [AddChar.map_zero_eq_one] using h
theorem standard_digit_unit (n : ℕ) [NeZero n] (u : ZMod n) :
    (ZMod.stdAddChar : AddChar (ZMod n) ℂ) u * star (ZMod.stdAddChar u) = 1 := by
  change ZMod.stdAddChar u * (starRingEnd ℂ) (ZMod.stdAddChar u) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [ZMod.stdAddChar_apply, Circle.norm_coe, one_pow, Complex.ofReal_one]
theorem prime_digit_gauss_normsq (p : ℕ) [Fact p.Prime] [NeZero p]
    (c : ZMod p) (hc : c ≠ 0) (h2 : (2 : ZMod p) ≠ 0) :
    Complex.normSq (∑ x : ZMod p, ZMod.stdAddChar (c * x ^ 2)) = p := by
  have h := quadratic_gauss_normsq (ZMod.stdAddChar : AddChar (ZMod p) ℂ) c
    hc h2 (standard_digit_unit p)
    (fun a ha => ⟨1, by simpa only [mul_one] using standard_digit_nontrivial p a ha⟩)
  rwa [ZMod.card p] at h
end StandardDigits
/-! ### Normalized root mass, including the conductor-p correction -/

section RootMass
instance sameFiber_decidable (p k j : ℕ) (u v : Slot p k) :
    Decidable (SameFiber p k j u v) :=
  inferInstanceAs (Decidable ((u.val : Residue p k).val % p ^ j =
    (v.val : Residue p k).val % p ^ j))
variable (p : ℕ) [Fact p.Prime]
local instance rootPrimePowerNonzero (d : ℕ) : NeZero (p ^ d) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
/-- Phase of an additive parameter obtained by inflation from a lower level. -/
theorem scaled_character (k j : ℕ) (hj : j ≤ k) (b : ℕ) (x : Residue p k) :
    ZMod.stdAddChar (((p ^ (k - j) * b : ℕ) : Residue p k) * x) =
      ZMod.stdAddChar ((b : Residue p j) * reduce p k j hj x) := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [reduce_natCast]
  simp only [← Nat.cast_mul]
  rw [← Int.cast_natCast (R := Residue p k), ← Int.cast_natCast (R := Residue p j),
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  have hpow : p ^ (k - j) * p ^ j = p ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  rw [← hpow]
  push_cast
  congr 1
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  field_simp [hp]
theorem scaled_mul_eq_zero_iff (k j : ℕ) (hj : j ≤ k) (b : ℕ) (x : Residue p k)
    (hb : IsUnit (b : Residue p j)) :
    ((p ^ (k - j) * b : ℕ) : Residue p k) * x = 0 ↔ reduce p k j hj x = 0 := by
  calc
    _ ↔ ZMod.stdAddChar (((p ^ (k - j) * b : ℕ) : Residue p k) * x) = 1 := by
      rw [← (ZMod.stdAddChar (N := p ^ k)).map_zero_eq_one,
        ZMod.injective_stdAddChar.eq_iff]
    _ ↔ (b : Residue p j) * reduce p k j hj x = 0 := by
      rw [scaled_character, ← (ZMod.stdAddChar (N := p ^ j)).map_zero_eq_one,
        ZMod.injective_stdAddChar.eq_iff]
    _ ↔ _ := hb.mul_right_eq_zero
/-- Compression matrix of one root character, in Ramanujan normalization. -/
noncomputable def rootMass (k : ℕ) (c : Residue p k) : Matrix (Slot p k) (Slot p k) ℂ :=
  fun u v ↦ Ramanujan p k (c * ((u : Residue p k) - v)) /
    ((p : ℂ) ^ k * (Nat.totient (p ^ k) : ℂ))
private theorem reduce_comp (k l j : ℕ) (hjk : j ≤ l) (hlk : l ≤ k) (x : Residue p k) :
    reduce p l j hjk (reduce p k l hlk x) = reduce p k j (hjk.trans hlk) x := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [reduce_natCast, reduce_natCast, reduce_natCast]
private theorem rootMass_inflated_entry (k j : ℕ) (hj : j ≤ k) (b : Slot p (j + 1))
    (u v : Slot p (k + 1)) :
    rootMass p (k + 1) ((p ^ (k - j) * (b.val : Residue p (j + 1)).val : ℕ) :
      Residue p (k + 1)) u v =
      ((if SameFiber p (k + 1) (j + 1) u v then (1 : ℂ) else 0) -
       (if SameFiber p (k + 1) j u v then (p : ℂ)⁻¹ else 0)) /
        (Nat.totient (p ^ (k + 1)) : ℂ) := by
  classical
  let n := (b.val : Residue p (j + 1)).val
  let c : Residue p (k + 1) := (p ^ (k - j) * n : ℕ)
  let x : Residue p (k + 1) := (u : Residue p (k + 1)) - v
  have hb : IsUnit (n : Residue p (j + 1)) := by
    simpa only [n, ZMod.natCast_zmod_val] using b.isUnit
  have hbr : IsUnit (n : Residue p j) := by
    have h := hb.map (reduce p (j + 1) j (Nat.le_succ j))
    simpa only [reduce_natCast] using h
  have htop : c * x = 0 ↔ SameFiber p (k + 1) (j + 1) u v := by
    have hc : c = ((p ^ ((k + 1) - (j + 1)) * n : ℕ) : Residue p (k + 1)) := by
      simp [c, Nat.succ_sub_succ_eq_sub]
    rw [hc, scaled_mul_eq_zero_iff p _ _ (Nat.succ_le_succ hj) n x hb]
    dsimp [x]
    rw [map_sub, sub_eq_zero, ← sameFiber_iff_reduce_eq]
  have hlo : reduce p (k + 1) k (Nat.le_succ k) (c*x) = 0 ↔ SameFiber p (k + 1) j u v := by
    rw [map_mul, show reduce p (k + 1) k (Nat.le_succ k) c = (p ^ (k - j) * n : ℕ) from
      reduce_natCast ..]
    rw [scaled_mul_eq_zero_iff p k j hj n _ hbr, reduce_comp]
    dsimp [x]
    rw [map_sub, sub_eq_zero, ← sameFiber_iff_reduce_eq]
  change Ramanujan p (k + 1) (c*x) / _ = _
  rw [ramanujan_eq]
  simp only [htop, hlo, Nat.cast_pow]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hφ : (Nat.totient (p ^ (k + 1)) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos (p ^ (k + 1)))).ne'
  by_cases ht : SameFiber p (k + 1) (j + 1) u v <;>
    by_cases hl : SameFiber p (k + 1) j u v <;>
    simp only [ht, hl, ite_true, ite_false] <;>
    rw [pow_succ (p : ℂ) k] <;> field_simp [hp, hφ] <;> ring
private theorem totient_ratio (k j : ℕ) (hj : j ≤ k) :
    Nat.totient (p ^ (k + 1)) = Nat.totient (p ^ (j + 1)) * p ^ (k - j) := by
  rw [Nat.totient_prime_pow_succ (Fact.out : p.Prime),
      Nat.totient_prime_pow_succ (Fact.out : p.Prime)]
  rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hj]
theorem rootMass_depth (k j : ℕ) (hj : j + 1 ≤ k) (b : Slot p (j + 2)) :
    rootMass p (k + 1) ((p ^ (k - (j + 1)) * (b.val : Residue p (j + 2)).val : ℕ) :
      Residue p (k + 1)) =
      (Nat.totient (p ^ (j + 2)) : ℂ)⁻¹ • Q p (k + 1) (j + 2) := by
  classical
  ext u v
  rw [rootMass_inflated_entry p k (j+1) hj]
  simp only [Q, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  rw [E_entry p (k + 1) (j+2) (by omega) (by omega),
    E_entry p (k + 1) (j+1) (by omega) (by omega), totient_ratio p k (j+1) hj,
    Nat.cast_mul, Nat.cast_pow]
  have hk1 : (k+1) - (j+2) = k-(j+1) := by omega
  have hk2 : (k+1) - (j+1) = k-(j+1)+1 := by omega
  rw [hk1, hk2, pow_succ]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hφ : (Nat.totient (p ^ (j + 2)) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos (p ^ (j + 2)))).ne'
  by_cases ht : SameFiber p (k + 1) (j + 2) u v <;>
    by_cases hl : SameFiber p (k + 1) (j + 1) u v <;>
    simp only [ht, hl, ite_true, ite_false] <;> field_simp [hp, hφ] <;> ring
/-- At conductor p the constant layer survives with mass 1/(p(p-1)). -/
theorem rootMass_conductor_p (k : ℕ) (b : Slot p 1) :
    rootMass p (k + 1) ((p ^ k * (b.val : Residue p 1).val : ℕ) : Residue p (k + 1)) =
      ((p : ℂ) - 1)⁻¹ • Q p (k + 1) 1 +
      ((p : ℂ) * ((p : ℂ) - 1))⁻¹ • E p (k + 1) 0 := by
  classical
  ext u v
  have heq := rootMass_inflated_entry p k 0 (Nat.zero_le k) b u v
  rw [Nat.sub_zero] at heq
  rw [heq]
  simp only [sameFiber_zero, ite_true, Q, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, E_zero_entry, ZMod.card_units_eq_totient]
  rw [E_entry p (k+1) 1 (by omega) (by omega), show (k+1)-1 = k by omega,
    Nat.totient_prime_pow_succ (Fact.out : p.Prime), Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    exact_mod_cast (Fact.out : p.Prime).ne_one
  by_cases h : SameFiber p (k + 1) 1 u v <;>
    simp only [h, ite_true, ite_false] <;> field_simp [hp, hp1] <;> ring
theorem rootMass_trivial (k : ℕ) :
    rootMass p (k + 1) 0 = (1 - (p : ℂ)⁻¹) • E p (k + 1) 0 := by
  ext u v
  simp only [rootMass, Ramanujan, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, ZMod.card_units_eq_totient,
    Matrix.smul_apply, smul_eq_mul, E_zero_entry]
  rw [Nat.totient_prime_pow_succ (Fact.out : p.Prime), Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one, pow_succ]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    exact_mod_cast (Fact.out : p.Prime).ne_one
  field_simp [hp, hp1]
end RootMass
open scoped BigOperators

section ExactRecovery
/-- The polynomial satisfied by the signed high frequency in centered slot coordinates. -/
def collisionPolynomial {R : Type*} [CommRing R] (p r s t : R) : R :=
  4 * (4 * r ^ 2 - p ^ 2) * (r ^ 2 - s * t) + p ^ 2 * (s - t) ^ 2
theorem collisionPolynomial_shift_mod_sq (p u s t j : ℤ) :
    p ^ 2 ∣ collisionPolynomial p (u + p ^ 2 * j) s t -
      16 * u ^ 2 * (u ^ 2 - s * t) := by
  let d := 2 * u * j + p ^ 2 * j ^ 2
  refine ⟨16 * u ^ 2 * d + (16 * d - 4) * (u ^ 2 - s * t + p ^ 2 * d) +
    (s - t) ^ 2, ?_⟩
  dsimp [collisionPolynomial, d]
  ring
theorem collisionPolynomial_shift_mod_four (p u s t j : ℤ) (hst : s * t = u ^ 2) :
    p ^ 4 ∣ collisionPolynomial p (u + p ^ 2 * j) s t -
      p ^ 2 * ((s - t) ^ 2 + 32 * u ^ 3 * j) := by
  let d := 2 * u * j + p ^ 2 * j ^ 2
  refine ⟨16 * u ^ 2 * j ^ 2 + (16 * d - 4) * d, ?_⟩
  unfold collisionPolynomial
  rw [hst]
  dsimp [d]
  ring
private theorem eq_zero_of_short_dvd {n x : ℤ} (hn : 0 < n)
    (hx : |x| < n) (hd : n ∣ x) : x = 0 := by
  obtain ⟨d, rfl⟩ := hd
  by_contra h
  have hd : 1 ≤ |d| := by
    have hdn : d ≠ 0 := by
      intro he
      simp [he] at h
    have hpos : 0 < |d| := abs_pos.mpr hdn
    omega
  rw [abs_mul, abs_of_pos hn] at hx
  nlinarith
theorem short_product_separation {p u s t j : ℤ} (hp : Prime p) (hp0 : 0 < p)
    (h16 : ¬p ∣ 16) (hu : ¬p ∣ u)
    (hwidth : |u ^ 2 - s * t| < p ^ 2)
    (h : p ^ 3 ∣ collisionPolynomial p (u + p ^ 2 * j) s t) : s * t = u ^ 2 := by
  have h0 : p ^ 2 ∣ collisionPolynomial p (u + p ^ 2 * j) s t :=
    (pow_dvd_pow p (by decide : 2 ≤ 3)).trans h
  have hmul := dvd_sub h0 (collisionPolynomial_shift_mod_sq p u s t j)
  rw [sub_sub_cancel] at hmul
  have hunit : ¬p ∣ 16 * u ^ 2 := by
    intro hh
    rcases hp.dvd_or_dvd hh with hbad | hbad
    · exact h16 hbad
    · exact hu (hp.dvd_of_dvd_pow hbad)
  have hz := eq_zero_of_short_dvd (sq_pos_of_pos hp0) hwidth
    (hp.pow_dvd_of_dvd_mul_left 2 hunit hmul)
  exact (sub_eq_zero.mp hz).symm
theorem cube_last_digit_obstruction {p u s t j : ℤ} (hp : Prime p) (hp0 : 0 < p)
    (h16 : ¬p ∣ 16) (hu : ¬p ∣ u)
    (hwidth : |u ^ 2 - s * t| < p ^ 2)
    (h : p ^ 3 ∣ collisionPolynomial p (u + p ^ 2 * j) s t) :
    s * t = u ^ 2 ∧ p ∣ (s - t) ^ 2 + 32 * u ^ 3 * j := by
  have hst := short_product_separation hp hp0 h16 hu hwidth h
  refine ⟨hst, ?_⟩
  have h0 : p ^ 3 ∣ collisionPolynomial p (u + p ^ 2 * j) s t -
      p ^ 2 * ((s - t) ^ 2 + 32 * u ^ 3 * j) :=
    (pow_dvd_pow p (by decide : 3 ≤ 4)).trans
      (collisionPolynomial_shift_mod_four p u s t j hst)
  have hmul := dvd_sub h h0
  rw [sub_sub_cancel, show p ^ 3 = p ^ 2 * p by ring,
    mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)] at hmul
  exact hmul
theorem cube_no_diagonal_collision {p u s t : ℤ} (hp : Prime p) (hp0 : 0 < p)
    (h16 : ¬p ∣ 16) (hu : ¬p ∣ u) (hwidth : |u ^ 2 - s * t| < p ^ 2)
    (hsep : |s - t| < p) (h : p ^ 3 ∣ collisionPolynomial p u s t) :
    s = t := by
  have hv : p ^ 3 ∣ collisionPolynomial p (u + p ^ 2 * 0) s t := by simpa using h
  have hh := (cube_last_digit_obstruction hp hp0 h16 hu hwidth hv).2
  simp at hh
  exact sub_eq_zero.mp (eq_zero_of_short_dvd hp0 hsep (hp.dvd_of_dvd_pow hh))
theorem cube_no_forbidden_dilation {p u s t m : ℤ} (hp : Prime p) (hp0 : 0 < p)
    (h16 : ¬p ∣ 16) (hu : ¬p ∣ u) (hwidth : |u ^ 2 - s * t| < p ^ 2)
    (hns : ∀ v : ℤ, ¬p ∣ v ^ 2 + 32 * m * u ^ 4) :
    ¬p ^ 3 ∣ collisionPolynomial p (u + p ^ 2 * (m * u)) s t := by
  intro h
  have hk := (cube_last_digit_obstruction hp hp0 h16 hu hwidth h).2
  apply hns (s - t)
  convert hk using 1; ring
theorem exists_nonsquare_dilation {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ m : ZMod p, ∀ u : ZMod p, u ≠ 0 → ¬IsSquare (-32 * m * u ^ 4) := by
  have hc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨c, hnc⟩ := FiniteField.exists_nonsquare (F := ZMod p) hc
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro he
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp he
    exact hp ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left (Fact.out : p.Prime).ne_one)
  have h32 : (-32 : ZMod p) ≠ 0 := by
    rw [show (-32 : ZMod p) = -(2 : ZMod p) ^ 5 by ring]
    exact neg_ne_zero.mpr (pow_ne_zero _ h2)
  refine ⟨c / (-32), ?_⟩
  intro u hu hs
  have hmul : (-32 : ZMod p) * (c / (-32)) = c := by
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm (-32 : ZMod p) c, mul_assoc,
      mul_inv_cancel₀ h32, mul_one]
  rw [hmul] at hs
  obtain ⟨v, hv⟩ := hs
  apply hnc
  refine ⟨v / u ^ 2, ?_⟩
  apply (mul_right_cancel₀ (pow_ne_zero 4 hu))
  calc
    c * u ^ 4 = v * v := by simpa [pow_two] using hv
    _ = (v / u ^ 2) * (v / u ^ 2) * u ^ 4 := by field_simp
/-- The two signed roots in a synchronous window depend only on the centered product. -/
theorem synchronous_root_square {R : Type*} [CommRing R] (p r s t : R)
    (hp : p ^ 2 = 0) (h16 : IsUnit (16 : R)) (hr : IsUnit r)
    (h : collisionPolynomial p r s t = 0) : r ^ 2 = s * t := by
  have hc : (16 * r ^ 2) * (r ^ 2 - s * t) = 0 := by
    calc
      (16 * r ^ 2) * (r ^ 2 - s * t) = collisionPolynomial p r s t := by
        simp [collisionPolynomial, hp]
        ring
      _ = 0 := h
  obtain ⟨a, ha⟩ := h16.mul (hr.pow 2)
  rw [← ha] at hc
  have hz : (↑(a⁻¹) : R) * ((a : R) * (r ^ 2 - s * t)) = 0 := by rw [hc, mul_zero]
  rw [← mul_assoc, Units.inv_mul, one_mul] at hz
  exact sub_eq_zero.mp hz
theorem synchronous_shared_entry {R S : Type*} [CommRing R] [AddCommMonoid S]
    [Fintype R] [DecidableEq R] (w : R → S) :
    (∑ x : R, if x ^ 2 = (2 : R) * 2 then w x else 0) =
    (∑ x : R, if x ^ 2 = (1 : R) * 4 then w x else 0) := by
  classical
  have h : (2 : R) * 2 = (1 : R) * 4 := by ring
  rw [h]
theorem synchronous_half_obstruction {z : ℂ} {ε : ℝ}
    (hdiag : ‖1 - z‖ ≤ ε) (hoff : ‖z‖ ≤ ε) : (1 / 2 : ℝ) ≤ ε := by
  have h := norm_add_le (1 - z) z
  rw [sub_add_cancel, norm_one] at h
  linarith
end ExactRecovery

section FourierSynthesis
open scoped BigOperators
variable (n : ℕ) [NeZero n]
/-- Fourier coefficients with counting normalization on the cyclic residue group. -/
noncomputable def cutoffCoefficient (n : ℕ) [NeZero n] (F : ZMod n → ℂ) (b : ZMod n) : ℂ :=
  (ZMod.dft (E := ℂ)).symm F b
theorem cutoffCoefficient_explicit (n : ℕ) [NeZero n] (F : ZMod n → ℂ) (b : ZMod n) :
    cutoffCoefficient n F b = (∑ u : ZMod n, F u * ZMod.stdAddChar (b * u)) / n := by
  rw [cutoffCoefficient, ZMod.invDFT_apply, smul_eq_mul, div_eq_mul_inv,
    mul_comm _ ((n : ℂ)⁻¹)]
  apply congrArg ((n : ℂ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro u _
  rw [smul_eq_mul, mul_comm u b, mul_comm (F u)]
theorem cutoff_fourier_inversion (n : ℕ) [NeZero n] (F : ZMod n → ℂ) (x : ZMod n) :
    (∑ b : ZMod n, cutoffCoefficient n F b * ZMod.stdAddChar (-(b * x))) = F x := by
  have h := congrFun ((ZMod.dft (E := ℂ)).apply_symm_apply F) x
  rw [ZMod.dft_apply] at h
  simpa only [smul_eq_mul, mul_comm (ZMod.stdAddChar _), cutoffCoefficient] using h
/-- Multiplication by a unit as a permutation of all residues, including nonunits. -/
def dilationPerm (d : (ZMod n)ˣ) : ZMod n ≃ ZMod n where
  toFun x := (d : ZMod n) * x
  invFun x := (↑(d⁻¹) : ZMod n) * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
/-- A cutoff minus its dilation has zero mean on each fixed additive frequency. -/
theorem cutoff_dilation_kills (F : ZMod n → ℂ) (d : (ZMod n)ˣ) (b : ZMod n)
    (hb : b * (d : ZMod n) = b) :
    cutoffCoefficient n (fun x => F x - F ((↑(d⁻¹) : ZMod n) * x)) b = 0 := by
  rw [cutoffCoefficient_explicit]
  have hperm := Equiv.sum_comp (dilationPerm n d)
    (fun x : ZMod n => F ((↑(d⁻¹) : ZMod n) * x) * ZMod.stdAddChar (b * x))
  have hsum : (∑ x : ZMod n, F x * ZMod.stdAddChar (b * x)) =
      ∑ x : ZMod n, F ((↑(d⁻¹) : ZMod n) * x) * ZMod.stdAddChar (b * x) := by
    simpa [dilationPerm, ← mul_assoc, hb] using hperm
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, hsum, sub_self, zero_div]
theorem cube_dilation_fixes_nonunit (p : ℕ) [Fact p.Prime] (m b : ZMod (p ^ 3))
    (hb : ¬IsUnit b) : b * (1 + (p : ZMod (p ^ 3)) ^ 2 * m) = b := by
  have hprime : p.Prime := Fact.out
  have hpow : NeZero (p ^ 3) := ⟨pow_ne_zero _ hprime.ne_zero⟩
  letI := hpow
  have hb' : p ∣ b.val := by
    by_contra hp
    apply hb
    have hc : b.val.Coprime (p ^ 3) :=
      ((hprime.coprime_iff_not_dvd.mpr hp).symm).pow_right _
    rw [← ZMod.natCast_zmod_val b]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hc
  obtain ⟨t, ht⟩ := hb'
  have hbcast : b = (p : ZMod (p ^ 3)) * (t : ZMod (p ^ 3)) := by
    rw [← ZMod.natCast_zmod_val b, ht, Nat.cast_mul]
  have hz : (p : ZMod (p ^ 3)) ^ 3 = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self _
  rw [hbcast]
  calc
    _ = (p : ZMod (p ^ 3)) * (t : ZMod (p ^ 3)) +
        (p : ZMod (p ^ 3)) ^ 3 * (t : ZMod (p ^ 3)) * m := by ring
    _ = _ := by rw [hz]; ring
theorem cutoff_two_root_synthesis {ι : Type*} [DecidableEq ι]
    (F : ZMod n → ℂ) (r : ι → ι → ZMod n) (σ : ℂ) (hσ : σ ≠ 0)
    (hpos : ∀ i j, F (r i j) = if i = j then 1 else 0)
    (hneg : ∀ i j, F (-(r i j)) = if i = j then 1 else 0)
    (i j : ι) :
    (∑ b : ZMod n, (n / (2 * σ) * cutoffCoefficient n F b) *
      (σ / n * (ZMod.stdAddChar (-(b * r i j)) +
        ZMod.stdAddChar (b * r i j)))) = if i = j then 1 else 0 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  calc
    _ = (1 / 2 : ℂ) * ∑ b : ZMod n,
        (cutoffCoefficient n F b * ZMod.stdAddChar (-(b * r i j)) +
         cutoffCoefficient n F b * ZMod.stdAddChar (b * r i j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      field_simp
    _ = (1 / 2 : ℂ) * (F (r i j) + F (-(r i j))) := by
      have hx := cutoff_fourier_inversion n F (-(r i j))
      simp only [mul_neg, neg_neg] at hx
      rw [Finset.sum_add_distrib, cutoff_fourier_inversion, hx]
    _ = _ := by
      rw [hpos, hneg]
      split <;> norm_num
theorem recovery_coefficient_mass_lower {ι : Type*} [Fintype ι] {q : ℝ}
    (hq : 0 < q) (c a : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ 2 / q)
    (hs : ∑ i, c i * a i = 1) : q / 2 ≤ ∑ i, ‖c i‖ := by
  have h : (1 : ℝ) ≤ ∑ i, ‖c i * a i‖ := by
    have hsum := norm_sum_le (Finset.univ : Finset ι) (fun i => c i * a i)
    simpa [hs] using hsum
  have hm : (∑ i, ‖c i * a i‖) ≤ (∑ i, ‖c i‖) * (2 / q) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ha i) (norm_nonneg _)
  rw [← mul_div_assoc] at hm
  have hf := (le_div_iff₀ hq).mp (h.trans hm)
  linarith
end FourierSynthesis

section TensorCRT
/-- The canonical CRT isomorphism on the unit groups. -/
def crtUnits {m n : ℕ} (h : m.Coprime n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits
theorem crtUnits_apply_val {m n : ℕ} (h : m.Coprime n) (u : (ZMod (m * n))ˣ) :
    (((crtUnits h u).1 : ZMod m), ((crtUnits h u).2 : ZMod n)) =
      (ZMod.chineseRemainder h) (u : ZMod (m * n)) := rfl
variable {α β γ δ : Type*}
/-- Entries of the tensor in the product counting basis. -/
def tensorEntry {R : Type*} [Mul R]
    (A : Matrix α γ R) (B : Matrix β δ R) :
    Matrix (α × β) (γ × δ) R :=
  fun i j => A i.1 j.1 * B i.2 j.2
theorem tensorEntry_multiply {R : Type*} [CommSemiring R] [Fintype γ] [Fintype δ]
    {ι κ : Type*} (A : Matrix α γ R) (B : Matrix β δ R)
    (C : Matrix γ ι R) (D : Matrix δ κ R) :
    tensorEntry A B * tensorEntry C D = tensorEntry (A * C) (B * D) := by
  ext i j
  simp only [Matrix.mul_apply, tensorEntry, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring
theorem tensorEntry_projector {R : Type*} [CommSemiring R] [Fintype α] [Fintype β]
    (A : Matrix α α R) (B : Matrix β β R) (ha : A * A = A) (hb : B * B = B) :
    tensorEntry A B * tensorEntry A B = tensorEntry A B := by
  rw [tensorEntry_multiply, ha, hb]
theorem tensor_family_synthesis {i j : Type*} [Fintype i] [Fintype j]
    (c : i → ℂ) (d : j → ℂ) (A : i → Matrix α γ ℂ) (B : j → Matrix β δ ℂ) :
    (∑ uv : i × j, (c uv.1 * d uv.2) • tensorEntry (A uv.1) (B uv.2)) =
      tensorEntry (∑ u, c u • A u) (∑ v, d v • B v) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorEntry,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring
theorem tensor_coefficient_mass {i j : Type*} [Fintype i] [Fintype j]
    (c : i → ℂ) (d : j → ℂ) :
    (∑ uv : i × j, ‖c uv.1 * d uv.2‖) = (∑ u, ‖c u‖) * (∑ v, ‖d v‖) := by
  simp_rw [norm_mul]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
theorem tensor_recovery_mass {i j : Type*} [Fintype i] [Fintype j]
    (c : i → ℂ) (d : j → ℂ) (m n : ℕ)
    (hc : ∑ u, ‖c u‖ ≤ (m : ℝ) ^ 2) (hd : ∑ v, ‖d v‖ ≤ (n : ℝ) ^ 2) :
    (∑ uv : i × j, ‖c uv.1 * d uv.2‖) ≤ ((m * n : ℕ) : ℝ) ^ 2 := by
  rw [tensor_coefficient_mass, Nat.cast_mul, mul_pow]
  exact mul_le_mul hc hd (Finset.sum_nonneg fun x _ => norm_nonneg _) (sq_nonneg _)
theorem mixture_transversal_entry {ι : Type*} [Fintype ι] {W : Type*} [DecidableEq W]
    {T : ι → Type*} (res : (i : ι) → W → T i)
    (htrans : Function.Injective (fun x i => res i x))
    (A : (i : ι) → W → W → ℂ) (weights : ι → ℂ)
    (hzero : ∀ i u v, res i u ≠ res i v → A i u v = 0)
    (hdiag : ∀ i u, A i u u = weights i) (u v : W) :
    (∏ i, A i u v) = if u = v then ∏ i, weights i else 0 := by
  classical
  by_cases h : u = v
  · subst v
    simp [hdiag]
  · rw [ite_eq_right h]
    have hex : ∃ i, res i u ≠ res i v := by
      by_contra! hp
      exact h (htrans (funext hp))
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hzero i u v hi)
theorem mixed_recovery_requires_mass {ι : Type*} [Fintype ι]
    (diag off : ι → ℂ) (weight : ι → ℝ) (ε : ℝ)
    (hdiag : ‖1 - ∑ i, diag i‖ ≤ ε) (hoff : ‖∑ i, off i‖ ≤ ε)
    (hweight : ∀ i, ‖diag i - off i‖ ≤ 2 * weight i) :
    (1 - 2 * ε) / 2 ≤ ∑ i, weight i := by
  have hnorm : ‖∑ i, (diag i - off i)‖ ≤ 2 * ∑ i, weight i := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hweight i
  have H : (1 : ℝ) ≤ ‖1 - ∑ i, diag i‖ + ‖∑ i, (diag i - off i)‖ +
      ‖∑ i, off i‖ := by
    have ht := norm_add_le (1 - ∑ i, diag i) (∑ i, (diag i - off i))
    have hs := norm_add_le ((1 - ∑ i, diag i) + (∑ i, (diag i - off i))) (∑ i, off i)
    have hc : (1 - ∑ i, diag i) + (∑ i, (diag i - off i)) + (∑ i, off i) = 1 := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [hc, norm_one] at hs
    linarith
  linarith
end TensorCRT

section PrincipalDepth
variable {R : Type*} [CommRing R]
/-- The fractional-linear coordinate on a row whose first coordinate is a unit. -/
def principalSlope (_a b _c d u i : R) : R := (b + d * u) * i
theorem principal_slope_difference (a b c d u v i j : R)
    (hdet : a * d - b * c = 1)
    (hi : (a + c * u) * i = 1) (hj : (a + c * v) * j = 1) :
    principalSlope a b c d u i - principalSlope a b c d v j = (u - v) * (i * j) := by
  calc
    _ = ((b + d * u) * (a + c * v) - (b + d * v) * (a + c * u)) * (i * j) := by
      unfold principalSlope
      linear_combination (b + d * v) * j * hi - (b + d * u) * i * hj
    _ = (a * d - b * c) * (u - v) * (i * j) := by ring
    _ = _ := by rw [hdet, one_mul]
theorem principal_slope_shift (P a b c d u i : R)
    (hi : ((1 + P * a) + P * c * u) * i = 1) :
    principalSlope (1 + P * a) (P * b) (P * c) (1 + P * d) u i - u =
      P * ((b + d * u - a * u - c * u ^ 2) * i) := by
  unfold principalSlope
  linear_combination u * hi
theorem principal_preserves_shell_phase (P N M a b c d u v i j : R)
    (hdet : (1 + P * a) * (1 + P * d) - (P * b) * (P * c) = 1)
    (hi : ((1 + P * a) + P * c * u) * i = 1)
    (hj : ((1 + P * a) + P * c * v) * j = 1)
    (hN : P * N = 0) (hD : P * (u - v) = 0) :
    N * principalSlope (1 + P * a) (P * b) (P * c) (1 + P * d) v j +
      M * (principalSlope (1 + P * a) (P * b) (P * c) (1 + P * d) u i -
        principalSlope (1 + P * a) (P * b) (P * c) (1 + P * d) v j) =
      N * v + M * (u - v) := by
  have hi' : (u - v) * i = u - v := by
    linear_combination (u - v) * hi - ((a + c * u) * i) * hD
  have hj' : (u - v) * j = u - v := by
    linear_combination (u - v) * hj - ((a + c * v) * j) * hD
  have hshift := principal_slope_shift P a b c d v j hj
  have hsum : N * principalSlope (1 + P * a) (P * b) (P * c) (1 + P * d) v j = N * v := by
    linear_combination N * hshift + ((b + d * v - a * v - c * v ^ 2) * j) * hN
  rw [principal_slope_difference _ _ _ _ _ _ _ _ hdet hi hj, hsum]
  have hdiff : (u - v) * (i * j) = u - v := by rw [← mul_assoc, hi', hj']
  rw [hdiff]
theorem principal_shell_depth {p k j r : ℕ} (h : k ≤ j + r) :
    (p : ZMod (p ^ k)) ^ j * (p : ZMod (p ^ k)) ^ r = 0 := by
  rw [← pow_add, ← Nat.cast_pow]
  apply (ZMod.natCast_eq_zero_iff _ _).mpr
  exact pow_dvd_pow p h
theorem principal_depth_slope_annihilator {p k j : ℕ} (h : j ≤ k)
    (z : ZMod (p ^ k)) :
    (p : ZMod (p ^ k)) ^ j * ((p : ZMod (p ^ k)) ^ (k - j) * z) = 0 := by
  rw [← mul_assoc, principal_shell_depth (by omega : k ≤ j + (k - j)), zero_mul]
variable {G X : Type*} [Group G] [MulAction G X]
/-- Normalized subgroup average in the permutation representation. -/
noncomputable def principalAverage (K : Subgroup G) [Fintype K] (F : X → ℂ) (x : X) : ℂ :=
  (∑ g : K, F ((g : G) • x)) / Fintype.card K
theorem principalAverage_fixed (K : Subgroup G) [Fintype K] (F : X → ℂ)
    (h : ∀ g : K, ∀ x : X, F ((g : G) • x) = F x) :
    principalAverage K F = F := by
  funext x
  unfold principalAverage
  have hc : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [h, nsmul_eq_mul, hc]
theorem principalAverage_eigen_zero (K : Subgroup G) [Fintype K] (F : X → ℂ)
    (t : K) (ω : ℂ) (hw : ω ≠ 1)
    (h : ∀ x, F ((t : G) • x) = ω * F x) :
    principalAverage K F = 0 := by
  funext x
  unfold principalAverage
  have hshift : (∑ g : K, F ((g : G) • x)) = ω * ∑ g : K, F ((g : G) • x) := by
    calc
      _ = ∑ g : K, F (((t * g : K) : G) • x) :=
        (Equiv.sum_comp (Equiv.mulLeft t) (fun g : K => F ((g : G) • x))).symm
      _ = _ := by simp_rw [Subgroup.coe_mul, mul_smul, h, Finset.mul_sum]
  have hz : (ω - 1) * (∑ g : K, F ((g : G) • x)) = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  rw [(mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hw), zero_div]
  rfl
theorem principalAverage_absorb (K D : Subgroup G) [Fintype K] [Fintype D] (hDK : D ≤ K)
    (F : X → ℂ) : principalAverage K (principalAverage D F) = principalAverage K F := by
  funext x
  have hc : (Fintype.card D : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hv (d : D) :
      (∑ a : K, F ((d : G) • (a : G) • x)) = ∑ a : K, F ((a : G) • x) := by
    let kd : K := ⟨d, hDK d.property⟩
    simpa [← mul_smul, kd] using
      Equiv.sum_comp (Equiv.mulLeft kd) (fun g : K => F ((g : G) • x))
  simp only [principalAverage]
  congr 1
  rw [← Finset.sum_div, Finset.sum_comm]
  simp [hv, nsmul_eq_mul, hc]
theorem depth_projection_of_torus (K D : Subgroup G) [Fintype K] [Fintype D] (hDK : D ≤ K)
    (F fE : X → ℂ) (htorus : principalAverage D F = fE)
    (hfixed : ∀ g : K, ∀ x : X, fE ((g : G) • x) = fE x) :
    principalAverage K F = fE := by
  rw [← principalAverage_absorb K D hDK F, htorus, principalAverage_fixed K fE hfixed]
theorem sphericalRightFactor_zero (K : Subgroup G) [Fintype K]
    (F : X → ℂ) (H : (X → ℂ) →ₗ[ℂ] (X → ℂ)) (h : principalAverage K F = 0) :
    H (principalAverage K F) = 0 := by rw [h, map_zero]
end PrincipalDepth

section FiniteConsequences
/-- The integer inequalities used when a centered product is lifted from modulus p². -/
theorem centeredCutoffWidth {p s t u : ℤ} (hp : 0 < p)
    (hs : 2 * |s| < p) (ht : 2 * |t| < p) (hu : 4 * |u| < 3 * p) :
    |u ^ 2 - s * t| < p ^ 2 ∧ |s - t| < p := by
  have habs (x : ℤ) : x ^ 2 = |x| ^ 2 := by
    rw [← sq_abs]
  have hst : 4 * |s * t| < p ^ 2 := by
    rw [abs_mul]
    calc
      4 * (|s| * |t|) = (2 * |s|) * (2 * |t|) := by ring
      _ ≤ p * (2 * |t|) := mul_le_mul_of_nonneg_right hs.le (by positivity)
      _ < p ^ 2 := by
        rw [pow_two]
        exact mul_lt_mul_of_pos_left ht hp
  have hu' : 16 * u ^ 2 < 9 * p ^ 2 := by
    rw [habs u]
    have h1 : (4 * |u|) * (4 * |u|) ≤ (3 * p) * (4 * |u|) :=
      mul_le_mul_of_nonneg_right hu.le (by positivity)
    have h2 : (3 * p) * (4 * |u|) < (3 * p) * (3 * p) :=
      mul_lt_mul_of_pos_left hu (by positivity)
    nlinarith
  constructor
  · have hh := abs_sub (u ^ 2) (s * t)
    rw [abs_of_nonneg (sq_nonneg u)] at hh
    nlinarith
  · have hh := abs_sub s t
    linarith
theorem fixed_cutoff_dilation_support {p : ℕ} [Fact p.Prime]
    (F : ZMod (p^3) → ℂ) (m : ZMod (p^3)) (d : (ZMod (p^3))ˣ)
    (hd : (d : ZMod (p^3)) = 1 + (p : ZMod (p^3)) ^ 2 * m) (b : ZMod (p^3))
    (hb : ¬IsUnit b) :
    cutoffCoefficient (p^3) (fun x => F x - F ((↑(d⁻¹) : ZMod (p^3)) * x)) b = 0 := by
  apply cutoff_dilation_kills
  rw [hd]
  exact cube_dilation_fixes_nonunit p m b hb
theorem cutoff_scaled_mass (n : ℕ) [NeZero n] (F : ZMod n → ℂ) (σ : ℂ) :
    (∑ b : ZMod n, ‖(n / (2 * σ)) * cutoffCoefficient n F b‖) =
      ((n : ℝ) / (2 * ‖σ‖)) * ∑ b : ZMod n, ‖cutoffCoefficient n F b‖ := by
  simp only [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_two, Finset.mul_sum]
/-- The parameterized fourth-moment scaling between numerator and Frobenius denominator. -/
theorem marchenkoPastur_two_normalization {d : ℝ} (hd : d ≠ 0) :
    d * (2 * d ^ 3 - d ^ 2) / (d ^ 2) ^ 2 = 2 - 1 / d := by
  field_simp
/-- A named external divisor estimate. -/
def ClassicalDivisorGrowth : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε
/-- Uniform Fourier ℓ¹ control of a prescribed sampled plateau and its forbidden dilation. -/
def SampledCutoffMassBound
    (sample : (p : ℕ) → ZMod (p^3) → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime],
    ∑ b : ZMod (p^3), ‖cutoffCoefficient (p^3) (sample p) b‖ ≤ C

/-- Kloosterman-product entry of the split Weil compression. -/
noncomputable def splitKloostermanEntry (q : ℕ) [NeZero q] (N b M L : ZMod q) : ℂ :=
  (q : ℂ)⁻¹ ^ 2 *
    (∑ v : (ZMod q)ˣ, ZMod.stdAddChar
      (-b * ((v : ZMod q) + M * L * (↑(v⁻¹) : ZMod q)))) *
    (∑ v : (ZMod q)ˣ, ZMod.stdAddChar
      (-b * ((v : ZMod q) + (N-M) * (N-L) * (↑(v⁻¹) : ZMod q))))

/-- Odd slots indexed by the odd integers below 2p, with p itself given a zero row and column. -/
noncomputable def fixedWeylMatrix (p : ℕ) [Fact p.Prime] : Matrix (Fin p) (Fin p) ℂ :=
  fun i j =>
    if p ∣ 2 * (i : ℕ) + 1 ∨ p ∣ 2 * (j : ℕ) + 1 then 0
    else splitKloostermanEntry (p ^ 3) (2 * (p : ZMod (p ^ 3))) 1
      (((2 * (i : ℕ) + 1 : ℕ)) : ZMod (p ^ 3))
      (((2 * (j : ℕ) + 1 : ℕ)) : ZMod (p ^ 3))

/-- The open pointwise assertion, using the squared counting norm of actual slot vectors. -/
def FixedWeylPowerSaving : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ f : Fin p → ℂ,
      (∑ i : Fin p, ‖(fixedWeylMatrix p).mulVec f i‖ ^ 2) ≤
        (C * (p : ℝ) ^ (-2 - δ)) ^ 2 * ∑ i : Fin p, ‖f i‖ ^ 2
theorem finite_cubic_3 : (4 : ZMod 27) ^ 2 = 16 ∧ (5 : ZMod 27) ^ 2 = -2 := by
  decide
theorem finite_cubic_5 : (1 : ZMod 125) * 4 = (2 : ZMod 125) ^ 2 ∧
    (1 : ZMod 125) + (5 : ZMod 125) ^ 2 ≠ 1 := by
  decide
theorem finite_cubic_7 : (2 : ZMod 343) ^ 2 * 7 ^ 3 = 0 ∧
    (1 : ZMod 343) + (7 : ZMod 343) ^ 2 ≠ 1 := by
  decide
end FiniteConsequences

section FiberIntertwining
variable {α β : Type*} [Fintype α] [Fintype β]
theorem fiber_product (r : α → α → Prop) (s : β → β → Prop) (x : α × β) :
    fiber (fun a b : α × β => r a.1 b.1 ∧ s a.2 b.2) x =
      (fiber r x.1).product (fiber s x.2) := by
  classical
  ext y
  simp [mem_fiber]
theorem fiber_tensor_projector (r : α → α → Prop) (s : β → β → Prop) :
    fiberAverage (fun a b : α × β => r a.1 b.1 ∧ s a.2 b.2) =
      tensorEntry (fiberAverage r) (fiberAverage s) := by
  classical
  ext a b
  unfold tensorEntry
  by_cases h : r a.1 b.1 <;> by_cases h' : s a.2 b.2 <;>
    simp [fiberAverage_entry, fiber_product, Finset.card_product, h, h', Nat.cast_mul, mul_comm]
theorem fiberAverage_column_kernel (r : α → α → Prop) (hr : Equivalence r)
    (T : Matrix α β ℂ) (hT : ∀ a b x, r a b → T a x = T b x) :
    fiberAverage r * T = T := by
  classical
  ext a b
  rw [Matrix.mul_apply]
  calc
    _ = ∑ c : α, fiberAverage r a c * T a b := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases h : r a c
      · rw [hT a c b h]
      · simp [fiberAverage_entry, h]
    _ = _ := by rw [← Finset.sum_mul, fiberAverage_row_sum r hr, one_mul]
theorem fiberAverage_row_kernel (r : α → α → Prop) (hr : Equivalence r)
    (T : Matrix β α ℂ) (hT : ∀ a b x, r a b → T x a = T x b) :
    T * fiberAverage r = T := by
  have h := congrArg Matrix.transpose
    (fiberAverage_column_kernel r hr Tᵀ hT)
  simpa [Matrix.transpose_mul, fiberAverage_transpose r hr] using h
theorem middle_conductor_zero (p k j i : ℕ) [NeZero (p ^ k)] (hji : j ≤ i)
    (T : Matrix (Slot p k) (Slot p k) ℂ)
    (hrows : ∀ u v w, SameFiber p k j u v → T u w = T v w)
    (hcols : ∀ u v w, SameFiber p k j u v → T w u = T w v) :
    (E p k i - E p k j) * T = 0 ∧ T * (E p k i - E p k j) = 0 := by
  have hleft : E p k j * T = T :=
    fiberAverage_column_kernel _ (sameFiber_equivalence p k j) T hrows
  have hright : T * E p k j = T :=
    fiberAverage_row_kernel _ (sameFiber_equivalence p k j) T hcols
  have hl : E p k i * T = T := calc
    _ = E p k i * (E p k j * T) := by rw [hleft]
    _ = (E p k i * E p k j) * T := by rw [mul_assoc]
    _ = T := by rw [E_mul, min_eq_right hji, hleft]
  have hr : T * E p k i = T := calc
    _ = (T * E p k j) * E p k i := by rw [hright]
    _ = T * (E p k j * E p k i) := by rw [mul_assoc]
    _ = T := by rw [E_mul, min_eq_left hji, hright]
  rw [sub_mul, mul_sub, hl, hr, hleft, hright, sub_self]
  exact ⟨rfl, rfl⟩
theorem fiberAverage_transport (e : α ≃ β) (s : β → β → Prop) (x y : α) :
    fiberAverage (fun a b => s (e a) (e b)) x y = fiberAverage s (e x) (e y) := by
  classical
  have hmap : (fiber (fun a b => s (e a) (e b)) x).map e.toEmbedding = fiber s (e x) := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
      exact (mem_fiber s).mpr ((mem_fiber (fun a b => s (e a) (e b))).mp ha)
    · intro hz
      refine Finset.mem_map.mpr ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      apply (mem_fiber _).mpr
      simpa only [Equiv.apply_symm_apply] using (mem_fiber s).mp hz
  have hcard : (fiber (fun a b => s (e a) (e b)) x).card = (fiber s (e x)).card := by
    simpa only [Finset.card_map] using congrArg Finset.card hmap
  rw [fiberAverage_entry, fiberAverage_entry, hcard]
theorem crt_fiber_tensor {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (r : (ZMod m)ˣ → (ZMod m)ˣ → Prop)
    (s : (ZMod n)ˣ → (ZMod n)ˣ → Prop) (u v : (ZMod (m*n))ˣ) :
    fiberAverage (fun x y =>
      r (crtUnits h x).1 (crtUnits h y).1 ∧ s (crtUnits h x).2 (crtUnits h y).2) u v =
      tensorEntry (fiberAverage r) (fiberAverage s) (crtUnits h u) (crtUnits h v) := by
  calc
    _ = fiberAverage (fun a b => r a.1 b.1 ∧ s a.2 b.2) (crtUnits h u) (crtUnits h v) :=
      fiberAverage_transport (crtUnits h).toEquiv (fun a b => r a.1 b.1 ∧ s a.2 b.2) u v
    _ = _ := by rw [fiber_tensor_projector]
end FiberIntertwining

section MixedFinitePhase
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- The slot phase after the partial Fourier transform, written in slope coordinates. -/
def mixedSlopeKernel (ψ : AddChar R ℂ) (M : ι → R) (N : R)
    (f : ι → ℂ) (u v : R) : ℂ :=
  ∑ x, f x * ψ (N * v + M x * (u - v))
theorem mixedSlope_upper_eigen (ψ : AddChar R ℂ) (M : ι → R)
    (N b : R) (f : ι → ℂ) (u v : R) :
    mixedSlopeKernel ψ M N f (u + b) (v + b) =
      ψ (N * b) * mixedSlopeKernel ψ M N f u v := by
  unfold mixedSlopeKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [show N * (v + b) + M x * ((u + b) - (v + b)) =
      N * b + (N * v + M x * (u - v)) by ring, AddChar.map_add_eq_mul]
  ring

/-- Vanishing of a principal-depth frequency condition is preserved by the row action. -/
theorem principal_slope_annihilator_iff (P a b c d u v i j : R)
    (hdet : a * d - b * c = 1)
    (hi : (a + c * u) * i = 1) (hj : (a + c * v) * j = 1) :
    P * (principalSlope a b c d u i - principalSlope a b c d v j) = 0 ↔
      P * (u - v) = 0 := by
  rw [principal_slope_difference _ _ _ _ _ _ _ _ hdet hi hj, ← mul_assoc]
  constructor
  · intro h
    calc
      P * (u - v) = (P * (u - v)) * ((a + c * u) * i) * ((a + c * v) * j) := by
        rw [hi, hj, mul_one, mul_one]
      _ = ((P * (u - v)) * (i * j)) * ((a + c * u) * (a + c * v)) := by ring
      _ = 0 := by rw [h, zero_mul]
  · intro h
    rw [h, zero_mul]
theorem principal_supported_mixed_invariant [DecidableEq R] (ψ : AddChar R ℂ) (M : ι → R)
    (P N a b c d u v i j : R) (f : ι → ℂ)
    (hdet : (1 + P * a) * (1 + P * d) - (P * b) * (P * c) = 1)
    (hi : ((1 + P * a) + P * c * u) * i = 1)
    (hj : ((1 + P * a) + P * c * v) * j = 1) (hN : P * N = 0) :
    let u' := principalSlope (1+P*a) (P*b) (P*c) (1+P*d) u i
    let v' := principalSlope (1+P*a) (P*b) (P*c) (1+P*d) v j
    (if P * (u' - v') = 0 then mixedSlopeKernel ψ M N f u' v' else 0) =
      (if P * (u - v) = 0 then mixedSlopeKernel ψ M N f u v else 0) := by
  classical
  dsimp
  have hiff := principal_slope_annihilator_iff P _ _ _ _ u v i j hdet hi hj
  by_cases h : P * (u - v) = 0
  · rw [if_pos (hiff.mpr h), if_pos h]
    unfold mixedSlopeKernel
    apply Finset.sum_congr rfl
    intro x _
    rw [principal_preserves_shell_phase P N (M x) a b c d u v i j hdet hi hj hN h]
  · rw [ite_eq_right (fun ht => h (hiff.mp ht)), ite_eq_right h]
end MixedFinitePhase

/-! ### Root action on the shell in unit x-coordinates -/

section RootRepresentation
variable (p : ℕ) [Fact p.Prime]
local instance rootRepresentationNonzero (d : ℕ) : NeZero (p ^ d) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- A shell point with both x coordinates invertible is specified by those and M. -/
abbrev RootCell (k : ℕ) := (Slot p k × Slot p k) × Residue p k

/-- The normalized sector embedding from slots to the unit-x shell chart. -/
noncomputable def rootEmbedding (k : ℕ) : Matrix (RootCell p k) (Slot p k) ℂ :=
  fun z u ↦ if z.2 = (u : Residue p k) then (Nat.totient (p ^ k) : ℂ)⁻¹ else 0

/-- Root translation by the parameter r in shell coordinates. -/
def rootShift (k : ℕ) (r : Residue p k) (z : RootCell p k) : RootCell p k :=
  (z.1, z.2 + r * ((z.1.1 * z.1.2 : Slot p k) : Residue p k))

/-- The positive-frequency projector kernel for root translations. -/
noncomputable def rootProjector (k : ℕ) (c : Residue p k) :
    Matrix (RootCell p k) (RootCell p k) ℂ :=
  fun z y ↦ if z.1 = y.1 then
    ZMod.stdAddChar (c * (z.2 - y.2) *
      (((z.1.1 * z.1.2)⁻¹ : Slot p k) : Residue p k)) / (p : ℂ)^k else 0
theorem rootProjector_as_average (k : ℕ) (c : Residue p k) (z y : RootCell p k) :
    rootProjector p k c z y =
      (∑ r : Residue p k, if z = rootShift p k r y then ZMod.stdAddChar (c*r) else 0) /
        (p : ℂ)^k := by
  classical
  by_cases h : z.1 = y.1
  · let g : Slot p k := z.1.1 * z.1.2
    let r₀ := (z.2-y.2) * ((g⁻¹ : Slot p k) : Residue p k)
    have hr : ∀ r, z = rootShift p k r y ↔ r = r₀ := by
      intro r
      simp only [rootShift, Prod.ext_iff, h, true_and]
      have hg : y.1.1 * y.1.2 = g := by simp [g, h]
      rw [hg]
      constructor
      · intro he
        have he' : z.2-y.2 = r * (g : Residue p k) := by rw [he]; ring
        dsimp [r₀]
        rw [he', mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      · intro he
        rw [he]
        dsimp [r₀]
        rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
        ring
    simp only [rootProjector, ite_eq_left h, hr]
    rw [Finset.sum_eq_single r₀]
    · simp only [ite_true, r₀, g, mul_assoc]
    · intro r _ hne
      simp [hne]
    · simp
  · have hn : ∀ r, z ≠ rootShift p k r y :=
      fun r he ↦ h (show z.1 = (rootShift p k r y).1 from congrArg Prod.fst he)
    simp [rootProjector, h, hn]
private theorem rootProjector_mul_embedding (k : ℕ) (c : Residue p k)
    (z : RootCell p k) (v : Slot p k) :
    (rootProjector p k c * rootEmbedding p k) z v =
      ZMod.stdAddChar (c * (z.2 - (v : Residue p k)) *
        (((z.1.1 * z.1.2)⁻¹ : Slot p k) : Residue p k)) /
        (p : ℂ)^k * (Nat.totient (p ^ k) : ℂ)⁻¹ := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (z.1,(v : Residue p k))]
  · simp [rootProjector, rootEmbedding]
  · intro y _ hy
    by_cases hf : z.1 = y.1
    · have hs : y.2 ≠ (v : Residue p k) := fun hh ↦ hy (Prod.ext hf.symm hh)
      simp [rootEmbedding, hs]
    · simp [rootProjector, hf]
  · simp
set_option maxHeartbeats 800000 in
theorem root_compression (k : ℕ) (c : Residue p k) :
    (rootEmbedding p k)ᴴ * (rootProjector p k c * rootEmbedding p k) = rootMass p k c := by
  classical
  ext u v
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, rootEmbedding, rootProjector_mul_embedding]
  have htail : ∀ a : Slot p k × Slot p k,
      (∑ x : Residue p k, star (if x = (u : Residue p k) then
        (Nat.totient (p ^ k) : ℂ)⁻¹ else 0) *
        (ZMod.stdAddChar (c * (x - (v : Residue p k)) *
          (((a.1 * a.2)⁻¹ : Slot p k) : Residue p k)) /
          (p : ℂ)^k * (Nat.totient (p ^ k) : ℂ)⁻¹)) =
        (Nat.totient (p ^ k) : ℂ)⁻¹ *
        (ZMod.stdAddChar (c * ((u : Residue p k) - (v : Residue p k)) *
          (((a.1 * a.2)⁻¹ : Slot p k) : Residue p k)) /
          (p : ℂ)^k * (Nat.totient (p ^ k) : ℂ)⁻¹) := by
    intro a
    rw [Finset.sum_eq_single (u : Residue p k)]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  simp_rw [htail, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div, Fintype.sum_prod_type]
  have hsum : ∀ a : Slot p k,
      (∑ b : Slot p k, ZMod.stdAddChar (c * ((u : Residue p k) - (v : Residue p k)) *
        (((a * b)⁻¹ : Slot p k) : Residue p k))) =
        Ramanujan p k (c * ((u : Residue p k) - (v : Residue p k))) := by
    intro a
    let e : Slot p k ≃ Slot p k := (Equiv.mulLeft a).trans (Equiv.inv _)
    unfold Ramanujan
    apply Fintype.sum_equiv e
    intro b
    rfl
  simp only [hsum, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
  unfold rootMass
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hφ : (Nat.totient (p ^ k) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos (p ^ k))).ne'
  field_simp [hp, hφ]
theorem root_compression_depth (k j : ℕ) (hj : j + 1 ≤ k) (b : Slot p (j+2)) :
    (rootEmbedding p (k+1))ᴴ *
        (rootProjector p (k+1) ((p ^ (k - (j + 1)) * (b.val : Residue p (j + 2)).val : ℕ) :
          Residue p (k + 1)) * rootEmbedding p (k+1)) =
      (Nat.totient (p ^ (j+2)) : ℂ)⁻¹ • Q p (k+1) (j+2) :=
  (root_compression p _ _).trans (rootMass_depth p k j hj b)
end RootRepresentation

section FourierDepthCutoff
variable (p : ℕ) [Fact p.Prime]
local instance fourierDepthNonZero (k : ℕ) : NeZero (p ^ k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
private theorem finEquiv_val_cast (n : ℕ) [NeZero n] (a : Fin n) :
    (ZMod.finEquiv n) a = (a.val : ZMod n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    apply ZMod.val_injective (n + 1)
    change a.val = ((a.val : ℕ) : ZMod (n + 1)).val
    rw [ZMod.val_natCast_of_lt a.isLt]
theorem fiberCharacter_sum (k j : ℕ) (hj : 0 < j) (hjk : j ≤ k) (t : Residue p k)
    (u : Slot p k) :
    (∑ v ∈ fiber (SameFiber p k j) u, ZMod.stdAddChar (t * (v : Residue p k))) =
      if (p : Residue p k)^j * t = 0 then
        (p : ℂ)^(k-j) * ZMod.stdAddChar (t * (u : Residue p k)) else 0 := by
  classical
  let base := (u.val : Residue p k).val % p^j
  have hLift (a : Fin (p^(k-j))) :
      (fiberUnit p k j hj hjk u a : Residue p k) =
        (base : Residue p k) + (p : Residue p k)^j * (a.val : Residue p k) := by
    simpa only [fiberRep, base, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      ZMod.natCast_zmod_val] using
        congrArg (fun n : ℕ ↦ (n : Residue p k)) (fiberUnit_value p k j hj hjk u a)
  have hParam := Fintype.sum_equiv (fiberEquiv p k j hj hjk u)
    (fun a : Fin (p^(k-j)) ↦ ZMod.stdAddChar
      (t * ((base : Residue p k) + (p : Residue p k)^j * (a.val : Residue p k))))
    (fun v : {v : Slot p k // v ∈ fiber (SameFiber p k j) u} ↦
      ZMod.stdAddChar (t * (v.1 : Residue p k))) (fun a ↦ by
        change _ = ZMod.stdAddChar (t * (fiberUnit p k j hj hjk u a : Residue p k))
        rw [hLift])
  have hFactor (a : Fin (p^(k-j))) :
      ZMod.stdAddChar (t * ((base : Residue p k) + (p : Residue p k)^j * (a.val : Residue p k))) =
        ZMod.stdAddChar (t * (base : Residue p k)) *
        ZMod.stdAddChar ((a.val : Residue p (k-j)) * reduce p k (k-j) (Nat.sub_le _ _) t) := by
    rw [mul_add, AddChar.map_add_eq_mul]
    congr 1
    have hn : k - (k-j) = j := by omega
    rw [mul_comm t]
    simpa only [hn, Nat.cast_mul, Nat.cast_pow] using
      scaled_character p k (k-j) (Nat.sub_le _ _) a.val t
  have hRange := Fintype.sum_equiv (ZMod.finEquiv (p^(k-j))).toEquiv
    (fun a : Fin (p^(k-j)) ↦ ZMod.stdAddChar
      ((a.val : Residue p (k-j)) * reduce p k (k-j) (Nat.sub_le _ _) t))
    (fun a : Residue p (k-j) ↦ ZMod.stdAddChar
      (a * reduce p k (k-j) (Nat.sub_le _ _) t)) (fun a ↦ by
      change _ = ZMod.stdAddChar ((ZMod.finEquiv (p^(k-j))) a * reduce p k (k-j) (Nat.sub_le _ _) t)
      rw [finEquiv_val_cast])
  have hZero : (p : Residue p k)^j*t = 0 ↔
      reduce p k (k-j) (Nat.sub_le _ _) t = 0 := by
    have hn : k - (k-j) = j := by omega
    simpa only [hn, mul_one, Nat.cast_pow] using
      scaled_mul_eq_zero_iff p k (k-j) (Nat.sub_le _ _) 1 t (by simp)
  have hBase (ht : (p : Residue p k)^j*t = 0) :
      t * (base : Residue p k) = t * (u : Residue p k) := by
    have ha : (u : Residue p k) = (base : Residue p k) +
        (p : Residue p k)^j * (((u.val : Residue p k).val / p^j : ℕ) : Residue p k) := by
      simpa only [base, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] using
        congrArg (fun n : ℕ ↦ (n : Residue p k)) (Nat.mod_add_div
          (u.val : Residue p k).val (p^j)).symm
    have hz : t*(p : Residue p k)^j = 0 := by rw [mul_comm, ht]
    rw [ha, mul_add, ← mul_assoc, hz, zero_mul, add_zero]
  rw [← Finset.sum_coe_sort, ← hParam]
  simp_rw [hFactor, ← Finset.mul_sum, hRange, mul_comm _ (reduce p k (k-j) _ t),
    additive_orthogonality]
  by_cases ht : (p : Residue p k)^j*t = 0
  · rw [ite_eq_left ht, ite_eq_left (hZero.mp ht), hBase ht, Nat.cast_pow, mul_comm]
  · rw [ite_eq_right ht, ite_eq_right (fun h ↦ ht (hZero.mpr h)), mul_zero]
theorem E_slopePhase_cutoff (k j : ℕ) (hj : 0 < j) (hjk : j ≤ k) (t : Residue p k)
    (u : Slot p k) :
    (E p k j).mulVec (fun v : Slot p k ↦ ZMod.stdAddChar (t * (v : Residue p k))) u =
      if (p : Residue p k)^j * t = 0 then ZMod.stdAddChar (t * (u : Residue p k)) else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, E_entry p k j hj hjk, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hset : Finset.univ.filter (SameFiber p k j u) = fiber (SameFiber p k j) u := by
    ext x
    simp [mem_fiber]
  rw [hset, ← Finset.mul_sum, fiberCharacter_sum p k j hj hjk]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  by_cases h : (p : Residue p k)^j * t = 0
  · simp [h, hp]
  · simp [h]
theorem mixedSlope_E_cutoff (k j : ℕ) (hj : 0 < j) (hjk : j ≤ k)
    (N u v : Residue p k) (f : Slot p k → ℂ) :
    mixedSlopeKernel ZMod.stdAddChar (fun x : Slot p k ↦ (x : Residue p k)) N
        ((E p k j).mulVec f) u v =
      if (p : Residue p k)^j * (u-v) = 0 then
        mixedSlopeKernel ZMod.stdAddChar (fun x : Slot p k ↦ (x : Residue p k)) N f u v
      else 0 := by
  let g : Slot p k → ℂ := fun x ↦ ZMod.stdAddChar ((u-v) * (x : Residue p k))
  have hFactor (h : Slot p k → ℂ) :
      mixedSlopeKernel ZMod.stdAddChar (fun x : Slot p k ↦ (x : Residue p k)) N h u v =
        ZMod.stdAddChar (N*v) * dotProduct h g := by
    unfold mixedSlopeKernel dotProduct
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [AddChar.map_add_eq_mul]
    have hz : ZMod.stdAddChar ((z : Residue p k) * (u-v)) = g z := by
      unfold g
      rw [mul_comm]
    rw [hz]
    ring
  have hSym : (E p k j)ᵀ = E p k j :=
    fiberAverage_transpose _ (sameFiber_equivalence p k j)
  have hPair : dotProduct ((E p k j).mulVec f) g = dotProduct f ((E p k j).mulVec g) := by
    rw [dotProduct_comm ((E p k j).mulVec f) g]
    simpa only [hSym] using (Matrix.dotProduct_transpose_mulVec (E p k j) f g).symm
  rw [hFactor, hPair]
  have hCut (x : Slot p k) := E_slopePhase_cutoff p k j hj hjk (u-v) x
  by_cases h : (p : Residue p k)^j * (u-v) = 0
  · have he : (E p k j).mulVec g = g := by
      funext x
      simpa only [g, h, ite_true] using hCut x
    rw [he, ite_eq_left h, hFactor]
  · have he : (E p k j).mulVec g = 0 := by
      funext x
      simpa only [g, h, ite_false, Pi.zero_apply] using hCut x
    rw [he, ite_eq_right h]
    simp [dotProduct]
theorem principal_mixedSlope_E_invariant (k j : ℕ) (hj : 0 < j) (hjk : j ≤ k)
    (N a b c d u v i l : Residue p k)
    (f : Slot p k → ℂ)
    (P : Residue p k) (hP : P = (p : Residue p k) ^ j)
    (hdet : (1+P*a)*(1+P*d) - (P*b)*(P*c) = 1)
    (hi : ((1+P*a)+P*c*u)*i = 1) (hl : ((1+P*a)+P*c*v)*l = 1)
    (hN : P*N = 0) :
    mixedSlopeKernel ZMod.stdAddChar (fun x : Slot p k => (x : Residue p k)) N
      ((E p k j).mulVec f)
      (principalSlope (1+P*a) (P*b) (P*c) (1+P*d) u i)
      (principalSlope (1+P*a) (P*b) (P*c) (1+P*d) v l) =
    mixedSlopeKernel ZMod.stdAddChar (fun x : Slot p k => (x : Residue p k)) N
      ((E p k j).mulVec f) u v := by
  subst P
  simp only [mixedSlope_E_cutoff p k j hj hjk]
  exact principal_supported_mixed_invariant ZMod.stdAddChar _
    _ _ a b c d u v i l f hdet hi hl hN
end FourierDepthCutoff

section DivisorPairReduction
def squareDifference (x : ℤ × ℤ) : ℤ := x.1 ^ 2 - x.2 ^ 2
theorem nonzero_square_difference_fiber (S : Finset ℤ) (u : ℤ) (hu : u ≠ 0) :
    ((S.product S).filter (fun x => squareDifference x = u)).card ≤
      2 * u.natAbs.divisors.card := by
  let T := (S.product S).filter (fun x => squareDifference x = u)
  have hm (x : ℤ × ℤ) (h : x ∈ T) : (x.1 - x.2) ∈ u.divisors := by
    apply Int.mem_divisors.mpr
    refine ⟨⟨x.1 + x.2, ?_⟩, hu⟩
    have he := (Finset.mem_filter.mp h).2
    dsimp [squareDifference] at he
    linear_combination -he
  have hi : Set.InjOn (fun x : ℤ × ℤ => x.1 - x.2) (↑T : Set (ℤ × ℤ)) := by
    intro x hx y hy he
    change x.1 - x.2 = y.1 - y.2 at he
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    dsimp [squareDifference] at hx' hy'
    have hn : x.1 - x.2 ≠ 0 := by
      intro hz
      have hd := Int.dvd_of_mem_divisors (hm x hx)
      rw [hz, zero_dvd_iff] at hd
      exact hu hd
    have hs : x.1 + x.2 = y.1 + y.2 := by
      apply mul_left_cancel₀ hn
      conv_rhs => rw [he]
      linear_combination hx' - hy'
    exact Prod.ext (by omega) (by omega)
  have hcard := Finset.card_le_card_of_injOn (fun x : ℤ × ℤ => x.1 - x.2) hm hi
  have hd : u.divisors.card = 2 * u.natAbs.divisors.card := by
    unfold Int.divisors
    simp only [Finset.card_disjUnion, Finset.card_map, two_mul]
  change T.card ≤ _
  exact hd ▸ hcard
theorem zero_square_difference_fiber (S : Finset ℤ) :
    ((S.product S).filter (fun x => squareDifference x = 0)).card ≤ 2 * S.card := by
  let T := (S.product S).filter (fun x => squareDifference x = 0)
  let f : ℤ × ℤ → ℤ × Bool := fun x => (x.1, decide (x.2 = x.1))
  have hm (x : ℤ × ℤ) (h : x ∈ T) : f x ∈ S.product Finset.univ := by
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp h).1).1,
      Finset.mem_univ _⟩
  have hx (x : ℤ × ℤ) (h : x ∈ T) : x.2 = x.1 ∨ x.2 = -x.1 := by
    have hsq := (Finset.mem_filter.mp h).2
    have hmul : (x.1 - x.2) * (x.1 + x.2) = 0 := by
      dsimp [squareDifference] at hsq
      linear_combination hsq
    exact (mul_eq_zero.mp hmul).imp (by omega) (by omega)
  have hi : Set.InjOn f (↑T : Set (ℤ × ℤ)) := by
    intro x h y hy he
    have hf : x.1 = y.1 := congrArg (fun z : ℤ × Bool => z.1) he
    have hd : decide (x.2 = x.1) = decide (y.2 = y.1) := congrArg (fun z : ℤ × Bool => z.2) he
    apply Prod.ext hf
    by_cases hs : x.2 = x.1
    · have ht : y.2 = y.1 := of_decide_eq_true (by simpa [hs] using hd.symm)
      omega
    · have ht : y.2 ≠ y.1 := by
        intro hc
        simp [hs, hc] at hd
      have hx' := (hx x h).resolve_left hs
      have hy' := (hx y hy).resolve_left ht
      omega
  change T.card ≤ _
  have hbound := Finset.card_le_card_of_injOn f hm hi
  change T.card ≤ (S ×ˢ (Finset.univ : Finset Bool)).card at hbound
  simpa [Nat.mul_comm] using hbound
theorem square_difference_divisor_budget (S U : Finset ℤ)
    (hU : ∀ x ∈ S.product S, squareDifference x ∈ U) :
    S.card ^ 2 ≤ 2 * S.card + ∑ u ∈ U.erase 0, 2 * u.natAbs.divisors.card := by
  have hpart := Finset.card_eq_sum_card_fiberwise hU
  change (S ×ˢ S).card = _ at hpart
  rw [Finset.card_product, ← pow_two] at hpart
  rw [hpart]
  by_cases hz : 0 ∈ U
  · rw [← Finset.sum_erase_add _ _ hz, add_comm]
    exact Nat.add_le_add (zero_square_difference_fiber S)
      (Finset.sum_le_sum fun u hu => nonzero_square_difference_fiber S u (Finset.mem_erase.mp hu).1)
  · rw [Finset.erase_eq_of_notMem hz]
    exact (Finset.sum_le_sum fun u hu =>
      nonzero_square_difference_fiber S u (fun he => hz (he ▸ hu))).trans (Nat.le_add_left _ _)
theorem balancedCompressionExponent : (1 / 2 : ℚ) + (1 / 2) * (1 / 2) * (1 / 4) = 9 / 16 := by
  norm_num
end DivisorPairReduction

section CubeRootLift
variable {p : ℕ}
local notation "R₃" => ZMod (p ^ 3)
theorem cube_root_polynomial_dvd (s t u : ℤ) (x y i4 : R₃)
    (h4 : 4 * i4 = 1)
    (hx : x ^ 2 = ((p : R₃) + 2 * (s : R₃)) * ((p : R₃) + 2 * (t : R₃)))
    (hy : y ^ 2 = ((p : R₃) - 2 * (s : R₃)) * ((p : R₃) - 2 * (t : R₃)))
    (hu : x + y = 4 * (u : R₃)) :
    (p : ℤ) ^ 3 ∣ collisionPolynomial (p : ℤ) u s t := by
  have hroot := centered_top_congruence (p : R₃) (s : R₃) (t : R₃)
    x y (u : R₃) i4 h4 hx hy hu
  have hcast : ((collisionPolynomial (p : ℤ) u s t : ℤ) : R₃) = 0 := by
    push_cast [collisionPolynomial]
    exact hroot
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 3)).mp hcast
  simpa only [Int.natCast_pow] using h
theorem cube_root_short_window_separation
    (hp : Prime (p : ℤ)) (hp2 : 2 < p) (s t u : ℤ) (x y i4 : R₃)
    (h4 : 4 * i4 = 1)
    (hs : 2 * |s| < (p : ℤ)) (ht : 2 * |t| < (p : ℤ))
    (hu : 4 * |u| < 3 * (p : ℤ)) (hpu : ¬(p : ℤ) ∣ u)
    (hx : x ^ 2 = ((p : R₃) + 2 * (s : R₃)) * ((p : R₃) + 2 * (t : R₃)))
    (hy : y ^ 2 = ((p : R₃) - 2 * (s : R₃)) * ((p : R₃) - 2 * (t : R₃))) :
    ((x + y = 4 * (u : R₃)) → s = t) ∧
      ∀ m : ℤ, (∀ v : ℤ, ¬(p : ℤ) ∣ v ^ 2 + 32 * m * u ^ 4) →
        x + y ≠ 4 * ((u + (p : ℤ) ^ 2 * (m * u) : ℤ) : R₃) := by
  have hp0 : 0 < (p : ℤ) := by exact_mod_cast (show 0 < p by omega)
  have h16 : ¬ (p : ℤ) ∣ 16 := by
    intro h
    have hpower : (p : ℤ) ∣ (2 : ℤ) ^ 4 := by norm_num; exact h
    have htwo : (p : ℤ) ∣ 2 := hp.dvd_of_dvd_pow hpower
    have hnat : p ∣ 2 := by exact_mod_cast htwo
    have := Nat.le_of_dvd (by decide : 0 < 2) hnat
    omega
  obtain ⟨hwidth, hsep⟩ := centeredCutoffWidth hp0 hs ht hu
  constructor
  · intro hz
    exact cube_no_diagonal_collision hp hp0 h16 hpu hwidth hsep
      (cube_root_polynomial_dvd s t u x y i4 h4 hx hy hz)
  · intro m hns hz
    exact cube_no_forbidden_dilation hp hp0 h16 hpu hwidth hns
      (cube_root_polynomial_dvd s t (u + (p : ℤ) ^ 2 * (m * u)) x y i4 h4 hx hy hz)
end CubeRootLift
end FareyGoldbach.PrimePowerWeilCompressions
