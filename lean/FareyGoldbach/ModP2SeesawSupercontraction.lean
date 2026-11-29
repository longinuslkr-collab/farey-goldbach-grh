module

public import Mathlib

@[expose] public section

/-!
# Paper 15 finite ring certificate

The module uses the finite split model at depth two. The short-box estimate and
the twisted Kloosterman bound are explicit proposition-valued inputs. The
finite scalar identities and the exponent transfer do not depend on an
automorphic spectral expansion.
-/

open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section
namespace FareyGoldbach.ModP2SeesawSupercontraction.Core

/-- Residues modulo the square of the fixed prime. -/
abbrev ModP2 (p : ℕ) := ZMod (p ^ 2)
abbrev UnitP2 (p : ℕ) := (ModP2 p)ˣ
abbrev LowUnit (p : ℕ) := (ZMod p)ˣ
abbrev L2 (ι : Type*) [Fintype ι] := EuclideanSpace ℂ ι

/- The following digit and stationary-phase infrastructure is reproduced locally
   from the finite Paper 14 development to keep this module independent. -/


section Geometry

variable (p : ℕ) [Fact p.Prime]

local notation "G" => ZMod (p ^ 2)
local notation "k" => ZMod p

/-- Reduction of a class modulo `p²` to its low digit modulo `p`. -/
def geomReduce : G →+* k :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) k

/-- The canonical lift of a residue, using its representative in `[0,p)`. -/
def geomLift (a : k) : G := a.val

/-- The additive embedding of a high digit into `ZMod (p²)`. -/
def geomDigit (u : k) : G := (p : G) * geomLift p u

theorem geom_reduce_lift (a : k) : geomReduce p (geomLift p a) = a := by
  simp [geomLift, geomReduce]

theorem geom_reduce_digit (a : k) : geomReduce p (geomDigit p a) = 0 := by
  simp [geomDigit]

omit [Fact p.Prime] in
theorem geom_square_p : (p : G) ^ 2 = 0 := by
  exact_mod_cast ZMod.natCast_self (p ^ 2)

theorem geom_val_digits (a u : k) :
    (geomLift p a + geomDigit p u).val = a.val + p * u.val := by
  have ha : a.val < p := a.val_lt
  have hu : u.val < p := u.val_lt
  have hupper : a.val + p * u.val < p ^ 2 := by
    calc
      a.val + p * u.val < p + p * u.val := Nat.add_lt_add_right ha _
      _ = p * (u.val + 1) := by ring
      _ ≤ p * p := Nat.mul_le_mul_left _ (by omega)
      _ = p ^ 2 := by ring
  simpa only [geomLift, geomDigit, ← Nat.cast_mul, ← Nat.cast_add] using
    (ZMod.val_natCast_of_lt hupper)

/-- Coordinates separating the low residue from its high digit. -/
def geomDigits : k × k ≃ G where
  toFun a := geomLift p a.1 + geomDigit p a.2
  invFun x := (geomReduce p x, (x.val / p : ℕ))
  left_inv a := by
    rcases a with ⟨a,u⟩
    apply Prod.ext
    · change geomReduce p (geomLift p a + geomDigit p u) = a
      rw [map_add, geom_reduce_lift, geom_reduce_digit, add_zero]
    · change (((geomLift p a + geomDigit p u).val / p : ℕ) : k) = u
      rw [geom_val_digits]
      have hpos : 0 < p := (Fact.out : p.Prime).pos
      rw [Nat.add_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt a.val_lt, add_zero]
      exact ZMod.natCast_zmod_val u
  right_inv x := by
    apply (ZMod.val_injective (p ^ 2))
    rw [geom_val_digits, ZMod.val_natCast_of_lt]
    · have hx : (geomReduce p x).val = x.val % p := by
        simpa only [geomReduce, ZMod.castHom_apply, ← ZMod.natCast_val] using
          (ZMod.val_natCast p x.val)
      rw [hx]
      exact Nat.mod_add_div _ _
    · apply (Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).2
      simpa [pow_two] using x.val_lt

theorem geom_digit_injective : Function.Injective (geomDigit p) := by
  intro a b hab
  have h : geomDigits p (0, a) = geomDigits p (0, b) := by
    change geomLift p 0 + geomDigit p a = geomLift p 0 + geomDigit p b
    rw [hab]
  exact congrArg Prod.snd ((geomDigits p).injective h)

theorem geom_isUnit_iff_reduce_ne_zero (x : G) :
    IsUnit x ↔ geomReduce p x ≠ 0 := by
  constructor
  · intro hx
    exact (hx.map (geomReduce p).toMonoidHom).ne_zero
  · intro hx
    have heq : (x.val : G) = x := ZMod.natCast_zmod_val x
    have hr : geomReduce p x = (x.val : k) := by
      calc
        geomReduce p x = geomReduce p (x.val : G) := congrArg (geomReduce p) heq.symm
        _ = (x.val : k) := map_natCast _ _
    rw [← heq, ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by decide : 0 < 2)]
    intro hd
    exact hx (hr.trans (ZMod.natCast_eq_zero_iff _ _ |>.mpr hd))

theorem geom_digit_natCast (a : ℕ) : geomDigit p (a : k) = (p : G) * (a : G) := by
  have h : (a : G) = ((a % p : ℕ) : G) + (p : G) * ((a / p : ℕ) : G) := by
    have hnat := congrArg (fun n : ℕ => (n : G)) (Nat.mod_add_div a p).symm
    simpa only [Nat.cast_add, Nat.cast_mul] using hnat
  conv_rhs => rw [h]
  rw [mul_add, ← mul_assoc, ← pow_two, geom_square_p, zero_mul, add_zero]
  simp [geomDigit, geomLift, ZMod.val_natCast]

theorem geom_digit_zero : geomDigit p (0 : k) = 0 := by
  simpa only [Nat.cast_zero, mul_zero] using geom_digit_natCast p 0

theorem geom_digit_add (u v : k) :
    geomDigit p (u + v) = geomDigit p u + geomDigit p v := by
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective u
  obtain ⟨b, rfl⟩ := ZMod.natCast_zmod_surjective v
  rw [← Nat.cast_add, geom_digit_natCast, Nat.cast_add, mul_add]
  simp only [geom_digit_natCast]

theorem geom_digit_mul (x : G) (u : k) :
    x * geomDigit p u = geomDigit p (geomReduce p x * u) := by
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
  obtain ⟨b, rfl⟩ := ZMod.natCast_zmod_surjective u
  rw [map_natCast, geom_digit_natCast]
  conv_rhs => rw [← Nat.cast_mul]
  rw [geom_digit_natCast, Nat.cast_mul]
  ring

omit [Fact p.Prime] in
theorem geom_digit_sq (u : k) : (geomDigit p u) ^ 2 = 0 := by
  rw [geomDigit, mul_pow, geom_square_p, zero_mul]

theorem geom_square_digit (x : G) (u : k) :
    (x + geomDigit p u) ^ 2 =
    x ^ 2 + geomDigit p (2 * geomReduce p x * u) := by
  rw [show 2 * geomReduce p x = geomReduce p (2 * x) by
        simpa only [map_mul, Nat.cast_ofNat] using
          (congrArg (fun y : k => y * geomReduce p x)
            (map_natCast (geomReduce p) 2).symm),
      ← geom_digit_mul]
  linear_combination geom_digit_sq p u

theorem geom_residue_zero (x : G) :
    geomReduce p x = 0 ↔ ∃! u : k, geomDigit p u = x := by
  constructor
  · intro h
    obtain ⟨⟨a,u⟩, hxu⟩ := (geomDigits p).surjective x
    change geomLift p a + geomDigit p u = x at hxu
    have ha : a = 0 := by
      have := congrArg (geomReduce p) hxu
      simpa only [map_add, geom_reduce_lift, geom_reduce_digit, add_zero, h] using this
    subst a
    have hu : geomDigit p u = x := by simpa [geomLift] using hxu
    exact ⟨u, hu, fun v hv => (geom_digit_injective p) (hv.trans hu.symm)⟩
  · rintro ⟨u, hu, -⟩
    rw [← hu, geom_reduce_digit]

theorem geom_square_root_unique_digit (x D : G)
    (hcritical : (geomReduce p x) ^ 2 = geomReduce p D)
    (hderivative : (2 : k) * geomReduce p x ≠ 0) :
    ∃! u : k, (x + geomDigit p u) ^ 2 = D := by
  have hr : geomReduce p (D - x ^ 2) = 0 := by
    simp [hcritical]
  obtain ⟨d, hd, -⟩ := (geom_residue_zero p (D - x ^ 2)).mp hr
  refine ⟨d / (2 * geomReduce p x), ?_, ?_⟩
  · change (x + geomDigit p (d / (2 * geomReduce p x))) ^ 2 = D
    rw [geom_square_digit, mul_comm (2 * geomReduce p x), div_mul_cancel₀ _ hderivative,
        hd]
    ring
  · intro u hu
    have hu' : geomDigit p (2 * geomReduce p x * u) = geomDigit p d := by
      rw [hd]
      rw [geom_square_digit] at hu
      exact eq_sub_of_add_eq' hu
    have hu'' := (geom_digit_injective p) hu'
    exact (eq_div_iff hderivative).mpr (by simpa [mul_comm] using hu'')

/-- The high digit, considered as an additive map. -/
def geomDigitHom : k →+ G where
  toFun := geomDigit p
  map_zero' := geom_digit_zero p
  map_add' := geom_digit_add p

theorem geom_digit_char_sum (d : k) :
    (∑ u : k, (ZMod.stdAddChar : AddChar G ℂ) (geomDigit p (u * d))) =
    if d = 0 then (p : ℂ) else 0 := by
  let χ : AddChar k ℂ := (ZMod.stdAddChar : AddChar G ℂ).compAddMonoidHom (geomDigitHom p)
  have hχ : χ.IsPrimitive := by
    refine AddChar.zmod_char_primitive_of_eq_one_only_at_zero _ _ ?_
    intro a ha
    apply geom_digit_injective p
    apply (ZMod.injective_stdAddChar : Function.Injective (ZMod.stdAddChar : AddChar G ℂ))
    rw [geom_digit_zero, AddChar.map_zero_eq_one]
    exact ha
  have hs := AddChar.sum_mulShift d hχ
  by_cases hd : d = 0
  · simp [geom_digit_zero, hd]
  · simpa [χ, geomDigitHom, hd] using hs

omit [Fact p.Prime] in
theorem geom_inverse_with_square_zero {R : Type*} [CommRing R] (x t : Rˣ) (d : R)
    (ht : (t : R) = (x : R) + d) (hd : d ^ 2 = 0) :
    ((t⁻¹ : Rˣ) : R) = ((x⁻¹ : Rˣ) : R) - d * ((x⁻¹ : Rˣ) : R) ^ 2 := by
  have hx : (x : R) * ((x⁻¹ : Rˣ) : R) = 1 := x.mul_inv
  have hi : (t : R) * (((x⁻¹ : Rˣ) : R) - d * ((x⁻¹ : Rˣ) : R) ^ 2) = 1 := by
    rw [ht]
    linear_combination (1 - d * ((x⁻¹ : Rˣ) : R)) * hx -
      ((x⁻¹ : Rˣ) : R) ^ 2 * hd
  exact (Units.mul_eq_one_iff_inv_eq.mp hi)

omit [Fact p.Prime] in
theorem geom_square_root_shift {R : Type*} [CommRing R] (x : Rˣ)
    (N M M' half : R) (hh : 2 * half = 1) (hN : N ^ 2 = 0)
    (hx : (x : R) ^ 2 = M * M') :
    ((x : R) - N * (M + M') * half * ((x⁻¹ : Rˣ) : R)) ^ 2 =
      (N - M) * (N - M') := by
  have hxinv : (x : R) * ((x⁻¹ : Rˣ) : R) = 1 := x.mul_inv
  linear_combination hx - N * (M + M') * half * 2 * hxinv -
    N * (M + M') * hh + ((M + M') ^ 2 * half ^ 2 * ((x⁻¹ : Rˣ) : R) ^ 2 - 1) * hN

/-- The unit class with a prescribed nonzero low digit and arbitrary high digit. -/
noncomputable def geomUnitLiftDigit (a : kˣ) (u : k) : Gˣ :=
  ((geom_isUnit_iff_reduce_ne_zero p (geomLift p (a : k) + geomDigit p u)).mpr
    (by simpa only [map_add, geom_reduce_lift, geom_reduce_digit, add_zero] using a.ne_zero)).unit

@[simp] theorem geom_unit_lift_val (a : kˣ) (u : k) :
    (geomUnitLiftDigit p a u : G) = geomLift p (a : k) + geomDigit p u := by
  unfold geomUnitLiftDigit
  exact IsUnit.unit_spec _

theorem geom_reduce_unit_lift (a : kˣ) (u : k) :
    geomReduce p (geomUnitLiftDigit p a u : G) = (a : k) := by
  rw [geom_unit_lift_val, map_add, geom_reduce_lift, geom_reduce_digit, add_zero]

/-- Unit coordinates at depth two are a unit low digit and an arbitrary high digit. -/
noncomputable def geomUnitDigits : kˣ × k ≃ Gˣ where
  toFun x := geomUnitLiftDigit p x.1 x.2
  invFun x := (Units.map (geomReduce p).toMonoidHom x, ((x : G).val / p : ℕ))
  left_inv x := by
    apply Prod.ext
    · apply Units.ext
      change geomReduce p (geomUnitLiftDigit p x.1 x.2 : G) = (x.1 : k)
      exact geom_reduce_unit_lift p _ _
    · have h := congrArg Prod.snd ((geomDigits p).left_inv ((x.1 : k), x.2))
      simpa only [geomDigits, geom_unit_lift_val] using h
  right_inv x := by
    apply Units.ext
    change (geomUnitLiftDigit p (Units.map (geomReduce p).toMonoidHom x)
      ((x : G).val / p : ℕ) : G) = (x : G)
    rw [geom_unit_lift_val]
    exact (geomDigits p).right_inv (x : G)

/-- The phase in the special Kloosterman sum (K(-1,-D;p^2)). -/
def geomInvPhase (D : G) (t : Gˣ) : G :=
  -(t : G) - D * ((t⁻¹ : Gˣ) : G)

theorem geom_stationary_phase_expand (D : G) (a : kˣ) (u : k) :
    geomInvPhase p D (geomUnitLiftDigit p a u) =
      geomInvPhase p D (geomUnitLiftDigit p a 0) +
      geomDigit p (u * geomReduce p (-1 + D * (((geomUnitLiftDigit p a 0)⁻¹ : Gˣ) : G) ^ 2)) := by
  have ht : (geomUnitLiftDigit p a u : G) =
      (geomUnitLiftDigit p a 0 : G) + geomDigit p u := by simp [geom_digit_zero]
  have hinv := geom_inverse_with_square_zero (geomUnitLiftDigit p a 0)
     (geomUnitLiftDigit p a u) (geomDigit p u) ht (geom_digit_sq p u)
  unfold geomInvPhase
  rw [hinv, ht, mul_comm u, ← geom_digit_mul]
  ring

theorem geom_stationary_critical_iff (D : G) (a : kˣ) :
    geomReduce p (-1 + D * (((geomUnitLiftDigit p a 0)⁻¹ : Gˣ) : G) ^ 2) = 0 ↔
      geomReduce p D = (a : k) ^ 2 := by
  let t := geomUnitLiftDigit p a 0
  have ht : geomReduce p (t : G) = (a : k) := geom_reduce_unit_lift p a 0
  have hinv : geomReduce p ((t⁻¹ : Gˣ) : G) * (a : k) = 1 := by
    rw [← ht, ← map_mul, t.inv_mul, map_one]
  have hsq : (geomReduce p ((t⁻¹ : Gˣ) : G)) ^ 2 * (a : k) ^ 2 = 1 := by
    rw [← mul_pow, hinv, one_pow]
  change geomReduce p (-1 + D * ((t⁻¹ : Gˣ) : G) ^ 2) = 0 ↔ _
  rw [map_add, map_neg, map_one, map_mul, map_pow]
  constructor
  · intro h
    linear_combination (a : k) ^ 2 * h - geomReduce p D * hsq
  · intro h
    rw [h, mul_comm ((a : k) ^ 2), hsq, neg_add_cancel]

theorem geom_stationary_fibre (D : G) (a : kˣ) :
    (∑ u : k, (ZMod.stdAddChar : AddChar G ℂ) (geomInvPhase p D (geomUnitLiftDigit p a u))) =
       if geomReduce p D = (a : k) ^ 2 then
         (p : ℂ) * ZMod.stdAddChar (geomInvPhase p D (geomUnitLiftDigit p a 0))
       else 0 := by
  let q : k := geomReduce p (-1 + D * (((geomUnitLiftDigit p a 0)⁻¹ : Gˣ) : G) ^ 2)
  let e : AddChar G ℂ := ZMod.stdAddChar
  let θ : G := geomInvPhase p D (geomUnitLiftDigit p a 0)
  calc
   _ = e θ * ∑ u : k, e (geomDigit p (u * q)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [geom_stationary_phase_expand, AddChar.map_add_eq_mul]
   _ = _ := by
      rw [geom_digit_char_sum]
      have hiff : q = 0 ↔ geomReduce p D = (a : k) ^ 2 :=
        geom_stationary_critical_iff p D a
      by_cases h : geomReduce p D = (a : k) ^ 2
      · simp only [h, hiff.mpr h, ite_true]
        exact mul_comm _ _
      · simp only [h, hiff.not.mpr h, ite_false, mul_zero]

omit [Fact p.Prime] in
theorem geom_inv_phase_at_root (D : G) (t : Gˣ) (h : (t : G) ^ 2 = D) :
    geomInvPhase p D t = -2 * (t : G) := by
  unfold geomInvPhase
  rw [← h]
  have hi : (t : G) * ((t⁻¹ : Gˣ) : G) = 1 := t.mul_inv
  linear_combination -(t : G) * hi

theorem geom_two_ne_zero (hp2 : p ≠ 2) : (2 : k) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
  exact ((Nat.dvd_prime Nat.prime_two).mp hd).elim
    (Fact.out : p.Prime).ne_one hp2

theorem geom_stationary_fibre_roots (hp2 : p ≠ 2) (D : G) (a : kˣ) :
    (∑ u : k, (ZMod.stdAddChar : AddChar G ℂ) (geomInvPhase p D (geomUnitLiftDigit p a u))) =
      (p : ℂ) * ∑ u : k,
        if (geomUnitLiftDigit p a u : G) ^ 2 = D then
          ZMod.stdAddChar (-2 * (geomUnitLiftDigit p a u : G)) else 0 := by
  rw [geom_stationary_fibre]
  by_cases hc : geomReduce p D = (a : k) ^ 2
  · rw [ite_eq_left hc]
    obtain ⟨u, hu, huunique⟩ := geom_square_root_unique_digit p (geomLift p (a : k)) D
      (by rw [geom_reduce_lift, hc])
      (by rw [geom_reduce_lift]; exact mul_ne_zero (geom_two_ne_zero p hp2) a.ne_zero)
    have hu' : (geomUnitLiftDigit p a u : G) ^ 2 = D := by
      simpa only [geom_unit_lift_val] using hu
    have hconst : geomInvPhase p D (geomUnitLiftDigit p a u) =
        geomInvPhase p D (geomUnitLiftDigit p a 0) := by
      rw [geom_stationary_phase_expand, (geom_stationary_critical_iff p D a).mpr hc,
        mul_zero, geom_digit_zero, add_zero]
    congr 1
    rw [Finset.sum_eq_single u]
    · rw [ite_eq_left hu', ← geom_inv_phase_at_root p D _ hu', hconst]
    · intro v _ hne
      refine ite_eq_right fun hv => hne (huunique v ?_)
      simpa only [geom_unit_lift_val] using hv
    · simp
  · rw [ite_eq_right hc]
    symm
    rw [mul_eq_zero]
    right
    apply Finset.sum_eq_zero
    intro u _
    refine ite_eq_right fun hu => hc ?_
    rw [← hu, map_pow, geom_reduce_unit_lift]

noncomputable def geomKloosterman (a b : G) : ℂ :=
  ∑ t : Gˣ, (ZMod.stdAddChar : AddChar G ℂ)
    (a * (t : G) + b * ((t⁻¹ : Gˣ) : G))

/-- The complete depth-two stationary-phase formula, with the root sum written over units. -/
theorem geom_kloosterman_stationary (hp2 : p ≠ 2) (D : G) :
    geomKloosterman p (-1) (-D) = (p : ℂ) * ∑ t : Gˣ,
      if (t : G) ^ 2 = D then (ZMod.stdAddChar : AddChar G ℂ) (-2 * (t : G)) else 0 := by
  let e : AddChar G ℂ := ZMod.stdAddChar
  let f (t : Gˣ) := e (geomInvPhase p D t)
  let g (t : Gˣ) := if (t : G) ^ 2 = D then e (-2 * (t : G)) else 0
  calc
    _ = ∑ t : Gˣ, f t := by
      simp [geomKloosterman, f, e, geomInvPhase, sub_eq_add_neg]
    _ = ∑ a : kˣ, ∑ u : k, f (geomUnitLiftDigit p a u) := by
      rw [← (geomUnitDigits p).sum_comp f, Fintype.sum_prod_type]
      rfl
    _ = ∑ a : kˣ, (p : ℂ) * ∑ u : k, g (geomUnitLiftDigit p a u) := by
      apply Finset.sum_congr rfl
      intro a _
      exact geom_stationary_fibre_roots p hp2 D a
    _ = (p : ℂ) * ∑ t : Gˣ, g t := by
      rw [← Finset.mul_sum, ← (geomUnitDigits p).sum_comp g, Fintype.sum_prod_type]
      rfl
    _ = _ := rfl

/-- The polar form on one hyperbolic-plane slot, parametrized by its first coordinates. -/
def geomPlanePair (a b x y : Gˣ) : G :=
  ((x * (b * y⁻¹) : Gˣ) : G) + ((y * a * x⁻¹ : Gˣ) : G)

theorem geom_plane_pair_sum (a b y : Gˣ) :
    (∑ x : Gˣ, (ZMod.stdAddChar : AddChar G ℂ) (-geomPlanePair p a b x y)) =
      geomKloosterman p (-1) (-((a : G) * (b : G))) := by
  unfold geomKloosterman
  refine Fintype.sum_equiv (Equiv.mulRight (b * y⁻¹)) _ _ ?_
  intro x
  have hg : a * b * (x * (b * y⁻¹))⁻¹ = y * a * x⁻¹ := by
    rw [mul_inv_rev, mul_inv_rev, inv_inv]
    calc
      _ = (b * b⁻¹) * (y * a * x⁻¹) := by ac_rfl
      _ = _ := by simp
  have hg' : (a : G) * (b : G) * (((x * (b * y⁻¹))⁻¹ : Gˣ) : G) =
      ((y * a * x⁻¹ : Gˣ) : G) := by
    exact_mod_cast congrArg (fun u : Gˣ => (u : G)) hg
  apply congrArg (ZMod.stdAddChar : G → ℂ)
  change -geomPlanePair p a b x y =
    (-1 : G) * ((x * (b * y⁻¹) : Gˣ) : G) +
      (-((a : G) * (b : G))) * (((x * (b * y⁻¹))⁻¹ : Gˣ) : G)
  simp only [geomPlanePair, neg_mul, one_mul, hg']
  ring

theorem geom_plane_pair_double_sum (a b : Gˣ) :
    (∑ y : Gˣ, ∑ x : Gˣ, (ZMod.stdAddChar : AddChar G ℂ) (-geomPlanePair p a b x y)) =
      (p * (p - 1) : ℕ) * geomKloosterman p (-1) (-((a : G) * (b : G))) := by
  simp_rw [geom_plane_pair_sum]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow (Fact.out : p.Prime) (by decide : 0 < 2)]
  simp [nsmul_eq_mul]

/-- The normalized two-plane kernel in the unit slot basis, i.e. Paper 14 equation (2). -/
theorem geom_two_plane_kernel (a b c d : Gˣ) :
    ((p : ℂ) ^ 4)⁻¹ * (((p * (p - 1) : ℕ) : ℂ) ^ 2)⁻¹ *
      (∑ y : Gˣ, ∑ x : Gˣ, ∑ w : Gˣ, ∑ z : Gˣ, (ZMod.stdAddChar : AddChar G ℂ)
        (-geomPlanePair p a b x y + -geomPlanePair p c d z w)) =
    ((p : ℂ) ^ 4)⁻¹ * geomKloosterman p (-1) (-((a : G) * (b : G))) *
      geomKloosterman p (-1) (-((c : G) * (d : G))) := by
  let e : AddChar G ℂ := ZMod.stdAddChar
  have hsplit :
      (∑ y : Gˣ, ∑ x : Gˣ, ∑ w : Gˣ, ∑ z : Gˣ,
        e (-geomPlanePair p a b x y + -geomPlanePair p c d z w)) =
      (∑ y : Gˣ, ∑ x : Gˣ, e (-geomPlanePair p a b x y)) *
      (∑ w : Gˣ, ∑ z : Gˣ, e (-geomPlanePair p c d z w)) := by
    simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_sum]
    simp_rw [Finset.sum_mul]
  rw [hsplit, geom_plane_pair_double_sum p a b, geom_plane_pair_double_sum p c d]
  have hphi : ((p * (p - 1) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (Fact.out : p.Prime).ne_zero
      (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)
  field_simp

/-- The standard character of a pure high digit is the standard character modulo `p`. -/
theorem geom_digit_stdChar (u : k) :
    (ZMod.stdAddChar : AddChar G ℂ) (geomDigit p u) =
      (ZMod.stdAddChar : AddChar k ℂ) u := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective u
  rw [geom_digit_natCast, ← Nat.cast_mul]
  have hA : (ZMod.stdAddChar : AddChar G ℂ) ((p * n : ℕ) : G) =
      Complex.exp (2 * Real.pi * Complex.I * ((p * n : ℕ) : ℂ) / ((p ^ 2 : ℕ) : ℂ)) := by
    simpa only [Int.cast_natCast] using (ZMod.stdAddChar_coe (N := p ^ 2) ((p * n : ℕ) : ℤ))
  have hB : (ZMod.stdAddChar : AddChar k ℂ) (n : k) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (p : ℂ)) := by
    simpa only [Int.cast_natCast] using (ZMod.stdAddChar_coe (N := p) (n : ℤ))
  rw [hA, hB]
  apply congrArg Complex.exp
  push_cast
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  field_simp

theorem geom_mul_digit_coordinates (a c u v : k) :
    (geomLift p a + geomDigit p u) * (geomLift p c + geomDigit p v) =
      geomLift p a * geomLift p c + geomDigit p (c * u + a * v) := by
  calc
    _ = geomLift p a * geomLift p c +
        (geomLift p c * geomDigit p u + geomLift p a * geomDigit p v) +
        geomDigit p u * geomDigit p v := by ring
    _ = _ := by
      rw [geom_digit_mul p (geomLift p c), geom_digit_mul p (geomLift p a),
        geom_digit_mul p (geomDigit p u), geom_reduce_lift, geom_reduce_lift,
        geom_reduce_digit, zero_mul, geom_digit_zero, add_zero, geom_digit_add]

/-- The perturbed square root used for the high-frequency phase in (4). -/
theorem geom_perturbed_root (hp2 : p ≠ 2) (a c u v : k) (x : Gˣ)
    (hx : (x : G) ^ 2 = geomLift p a * geomLift p c) :
    ((x : G) + geomDigit p ((c * u + a * v) / (2 * geomReduce p (x : G)))) ^ 2 =
      (geomLift p a + geomDigit p u) * (geomLift p c + geomDigit p v) := by
  have htwo : 2 * geomReduce p (x : G) ≠ 0 := mul_ne_zero (geom_two_ne_zero p hp2)
    ((geom_isUnit_iff_reduce_ne_zero p _).mp x.isUnit)
  rw [geom_square_digit, geom_mul_digit_coordinates, hx,
    mul_comm (2 * geomReduce p (x : G)), div_mul_cancel₀ _ htwo]

/-- The actual depth-two shift of a root in the second hyperbolic plane. -/
theorem geom_shifted_depth_two_root (N M M' half : G) (x : Gˣ)
    (hhalf : 2 * half = 1) (hN : geomReduce p N = 0)
    (hx : (x : G) ^ 2 = M * M') :
    let y := (x : G) - N * (M + M') * half * ((x⁻¹ : Gˣ) : G)
    y ^ 2 = (N - M) * (N - M') ∧
      geomReduce p y = geomReduce p (x : G) ∧ IsUnit y := by
  dsimp
  have hN2 : N ^ 2 = 0 := by
    obtain ⟨u, hu, -⟩ := (geom_residue_zero p N).mp hN
    rw [← hu, geom_digit_sq]
  have hy := geom_square_root_shift x N M M' half hhalf hN2 hx
  have hyred : geomReduce p ((x : G) - N * (M + M') * half * ((x⁻¹ : Gˣ) : G)) =
      geomReduce p (x : G) := by
    simp [hN]
  refine ⟨hy, hyred, (geom_isUnit_iff_reduce_ne_zero p _).mpr ?_⟩
  rw [hyred]
  exact (geom_isUnit_iff_reduce_ne_zero p _).mp x.isUnit

end Geometry

section GeometryPhase

variable (p : ℕ) [Fact p.Prime]

local notation "G" => ZMod (p ^ 2)
local notation "k" => ZMod p

theorem geom_reduce_unit_inv (x : Gˣ) :
    geomReduce p ((x⁻¹ : Gˣ) : G) = (geomReduce p (x : G))⁻¹ := by
  have hx : geomReduce p (x : G) ≠ 0 := (geom_isUnit_iff_reduce_ne_zero p _).mp x.isUnit
  have hi : geomReduce p ((x⁻¹ : Gˣ) : G) * geomReduce p (x : G) = 1 := by
    rw [← map_mul, x.inv_mul, map_one]
  calc
    _ = geomReduce p ((x⁻¹ : Gˣ) : G) *
      (geomReduce p (x : G) * (geomReduce p (x : G))⁻¹) := by
      rw [mul_inv_cancel₀ hx, mul_one]
    _ = _ := by rw [← mul_assoc, hi, one_mul]

/-- The same-sign and opposite-sign phases before high-digit Fourier conjugation. -/
theorem geom_shifted_root_phases (M M' half : G) (x : Gˣ) (ν : k)
    (hhalf : 2 * half = 1) :
    let y := (x : G) - geomDigit p ν * (M + M') * half * ((x⁻¹ : Gˣ) : G);
    let d := ν * (geomReduce p M + geomReduce p M') / geomReduce p (x : G);
    -2 * ((x : G) + y) = -4 * (x : G) + geomDigit p d ∧
      -2 * ((x : G) - y) = geomDigit p (-d) := by
  dsimp
  have hd : geomDigit p ν * (M + M') * ((x⁻¹ : Gˣ) : G) =
      geomDigit p (ν * (geomReduce p M + geomReduce p M') / geomReduce p (x : G)) := by
    calc
      _ = ((M + M') * ((x⁻¹ : Gˣ) : G)) * geomDigit p ν := by ring
      _ = _ := by
        rw [geom_digit_mul, map_mul, map_add, geom_reduce_unit_inv]
        congr 1
        rw [div_eq_mul_inv]
        ring
  have hneg (u : k) : geomDigit p (-u) = -geomDigit p u := (geomDigitHom p).map_neg u
  rw [hneg, ← hd]
  constructor
  · linear_combination (geomDigit p ν * (M + M') * ((x⁻¹ : Gˣ) : G)) * hhalf
  · linear_combination -(geomDigit p ν * (M + M') * ((x⁻¹ : Gˣ) : G)) * hhalf

theorem geom_digit_neg_mul_four (u : k) :
    (-4 : G) * geomDigit p u = geomDigit p (-4 * u) := by
  rw [geom_digit_mul]
  have hfour : geomReduce p (4 : G) = (4 : k) := map_natCast (geomReduce p) 4
  rw [map_neg, hfour]

theorem geom_expand_same_sign_digits (hp2 : p ≠ 2) (a c u v ν x0 : k) (xstar : G) (hx0 : x0 ≠ 0) :
    let x := xstar + geomDigit p ((c * u + a * v) / (2 * x0));
    -4 * x + geomDigit p (ν * (a + c) / x0) =
    -4 * xstar + geomDigit p (ν * (a + c) / x0 + (-2 * c / x0) * u +
      (-2 * a / x0) * v) := by
  have htwo : (2 : k) ≠ 0 := geom_two_ne_zero p hp2
  dsimp
  rw [mul_add, geom_digit_neg_mul_four, add_assoc, ← geom_digit_add]
  congr 2
  field_simp
  ring

end GeometryPhase

section GeometryBranch

variable (p : ℕ) [Fact p.Prime]

local notation "G" => ZMod (p ^ 2)
local notation "k" => ZMod p

/-- Unit square roots lifting the same low root coincide. -/
theorem geom_roots_eq_of_reduce_eq (hp2 : p ≠ 2) (x y : G)
    (hy : IsUnit y) (hroot : x ^ 2 = y ^ 2)
    (hred : geomReduce p x = geomReduce p y) :
    x = y := by
  have hsum : IsUnit (x + y) := by
    apply (geom_isUnit_iff_reduce_ne_zero p _).mpr
    rw [map_add, hred, ← two_mul]
    exact mul_ne_zero (geom_two_ne_zero p hp2) ((geom_isUnit_iff_reduce_ne_zero p _).mp hy)
  apply sub_eq_zero.mp
  apply hsum.mul_right_cancel (c := 0)
  rw [zero_mul]
  linear_combination hroot

theorem geom_unit_square_roots_eq_or_eq_neg (hp2 : p ≠ 2) (x y : G)
    (hy : IsUnit y) (hroot : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  have hred : (geomReduce p x) ^ 2 = (geomReduce p y) ^ 2 := by
    rw [← map_pow, ← map_pow, hroot]
  have hsplit : (geomReduce p x - geomReduce p y) *
      (geomReduce p x + geomReduce p y) = 0 := by
    linear_combination hred
  rcases mul_eq_zero.mp hsplit with hs | hs
  · exact Or.inl (geom_roots_eq_of_reduce_eq p hp2 x y hy hroot (sub_eq_zero.mp hs))
  · apply Or.inr
    apply geom_roots_eq_of_reduce_eq p hp2 x (-y) hy.neg
    · simpa only [neg_sq] using hroot
    · rw [map_neg]
      linear_combination hs

theorem geom_unit_ne_neg (hp2 : p ≠ 2) (y : G) (hy : IsUnit y) : y ≠ -y := by
  intro h
  have hr : geomReduce p y = -geomReduce p y := by simpa only [map_neg] using congrArg (geomReduce p) h
  have hz : (2 : k) * geomReduce p y = 0 := by linear_combination hr
  exact (mul_ne_zero (geom_two_ne_zero p hp2)
    ((geom_isUnit_iff_reduce_ne_zero p _).mp hy)) hz

/-- If a unit square root is given, the stationary root sum is exactly its two sign branches. -/
theorem geom_kloosterman_stationary_at_square (hp2 : p ≠ 2) (y : Gˣ) :
    geomKloosterman p (-1) (-((y : G) ^ 2)) =
      (p : ℂ) * ((ZMod.stdAddChar : AddChar G ℂ) (-2 * (y : G)) +
        ZMod.stdAddChar (2 * (y : G))) := by
  classical
  let yneg : Gˣ := y.isUnit.neg.unit
  have hyneg : (yneg : G) = -(y : G) := IsUnit.unit_spec _
  have hne : y ≠ yneg := by
    intro h
    exact geom_unit_ne_neg p hp2 (y : G) y.isUnit
      ((congrArg (fun u : Gˣ => (u : G)) h).trans hyneg)
  have hcond (z : Gˣ) : (z : G) ^ 2 = (y : G) ^ 2 ↔ z = y ∨ z = yneg := by
    constructor
    · intro h
      rcases geom_unit_square_roots_eq_or_eq_neg p hp2 (z : G) (y : G) y.isUnit h with h | h
      · exact Or.inl (Units.ext h)
      · exact Or.inr (Units.ext (h.trans hyneg.symm))
    · rintro (rfl | rfl)
      · rfl
      · rw [hyneg, neg_sq]
  rw [geom_kloosterman_stationary p hp2]
  congr 1
  simp_rw [hcond]
  have hfilter : (Finset.univ : Finset Gˣ).filter (fun z => z = y ∨ z = yneg) =
      ({y, yneg} : Finset Gˣ) := by
    ext z
    simp
  rw [← Finset.sum_filter, hfilter, Finset.sum_pair hne, hyneg]
  rw [show (-2 : G) * -(y : G) = 2 * (y : G) by ring]

/-- Shift the root of the first unit square to the same low digit in the second factor. -/
def geomShiftedRoot (N M M' half : G) (x : Gˣ) : G :=
  (x : G) - N * (M + M') * half * ((x⁻¹ : Gˣ) : G)

/-- The exact product of the two Kloosterman sums in the two-plane kernel after stationary phase. -/
theorem geom_two_plane_stationary_product (hp2 : p ≠ 2) (N M M' half : G)
    (hN : geomReduce p N = 0) (hhalf : 2 * half = 1) :
    geomKloosterman p (-1) (-(M * M')) *
      geomKloosterman p (-1) (-((N - M) * (N - M'))) =
    (p : ℂ) ^ 2 * ∑ x : Gˣ, if (x : G) ^ 2 = M * M' then
      (ZMod.stdAddChar : AddChar G ℂ) (-2 * ((x : G) + geomShiftedRoot p N M M' half x)) +
        ZMod.stdAddChar (-2 * ((x : G) - geomShiftedRoot p N M M' half x)) else 0 := by
  let e : AddChar G ℂ := ZMod.stdAddChar
  let K₂ := geomKloosterman p (-1) (-((N - M) * (N - M')))
  rw [geom_kloosterman_stationary p hp2 (M * M')]
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : (x : G) ^ 2 = M * M'
  · simp only [hx, ite_true]
    obtain ⟨hsq, _, hunit⟩ := geom_shifted_depth_two_root p N M M' half x hhalf hN hx
    let y : Gˣ := hunit.unit
    have hy : (y : G) = geomShiftedRoot p N M M' half x := IsUnit.unit_spec _
    have hy₂ : (y : G) ^ 2 = (N - M) * (N - M') := by
      rw [hy]
      exact hsq
    rw [← hy₂, geom_kloosterman_stationary_at_square p hp2]
    rw [← hy, show (-2 : G) * ((x : G) + (y : G)) = -2 * (x : G) + -2 * (y : G) by ring,
      show (-2 : G) * ((x : G) - (y : G)) = -2 * (x : G) + 2 * (y : G) by ring]
    simp only [AddChar.map_add_eq_mul]
    ring
  · simp only [hx, ite_false, zero_mul, mul_zero]

end GeometryBranch
def p2UnitInverse {p : ℕ} (u : UnitP2 p) : ModP2 p := ↑(u⁻¹)

theorem p2_mul_unitInverse {p : ℕ} (u : UnitP2 p) :
    (u : ModP2 p) * p2UnitInverse u = 1 := u.val_inv

section SlotVectors
variable (p : ℕ) [Fact p.Prime]

/-- The four coordinates of the finite cell, in `(x,y)` order. -/
abbrev SeesawCell := (ModP2 p × ModP2 p) × (ModP2 p × ModP2 p)

def slotEmbedding (N : ModP2 p) (M : UnitP2 p) :
    UnitP2 p × UnitP2 p ↪ SeesawCell p where
  toFun u := ((u.1, u.2), ((M : ModP2 p) * p2UnitInverse u.1,
    (N - (M : ModP2 p)) * p2UnitInverse u.2))
  inj' := by
    intro u v h
    apply Prod.ext
    · apply Units.ext
      exact congrArg (fun z : SeesawCell p => z.1.1) h
    · apply Units.ext
      exact congrArg (fun z : SeesawCell p => z.1.2) h

/-- The unit slot indexed by its first-plane product. -/
def unitSlotSupport (N : ModP2 p) (M : UnitP2 p) : Finset (SeesawCell p) :=
  Finset.univ.map (slotEmbedding p N M)

theorem unitSlotSupport_card (N : ModP2 p) (M : UnitP2 p) :
    (unitSlotSupport p N M).card = (p * (p-1)) ^ 2 := by
  unfold unitSlotSupport
  rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow (Fact.out : p.Prime) (by decide : 0 < 2)]
  simp [pow_two]

private theorem unitSlot_first (N : ModP2 p) (M : UnitP2 p) (z : SeesawCell p)
    (hz : z ∈ unitSlotSupport p N M) : z.1.1 * z.2.1 = M := by
  obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hz
  change (u.1 : ModP2 p) * ((M : ModP2 p) * p2UnitInverse u.1) = M
  rw [mul_left_comm, p2_mul_unitInverse, mul_one]

/-- The coefficient function of the counting-measure unit slot vector. -/
def unitSlotVector (N : ModP2 p) (M : UnitP2 p) (z : SeesawCell p) : ℂ :=
  if z ∈ unitSlotSupport p N M then ((p * (p-1) : ℕ) : ℂ)⁻¹ else 0

/-- Equation (1)'s normalized unit slots are orthonormal on the full four-coordinate cell. -/
theorem unitSlot_orthonormal (N : ModP2 p) (M M' : UnitP2 p) :
    (∑ z : SeesawCell p, star (unitSlotVector p N M z) * unitSlotVector p N M' z) =
      if M = M' then 1 else 0 := by
  classical
  let φ := ((p * (p-1) : ℕ) : ℂ)
  have hφ : φ ≠ 0 := by
    dsimp [φ]
    exact_mod_cast Nat.mul_ne_zero (Fact.out : p.Prime).ne_zero
      (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)
  have hs (z : SeesawCell p) :
      star (unitSlotVector p N M z) = unitSlotVector p N M z := by
    unfold unitSlotVector
    split_ifs <;> simp
  simp_rw [hs]
  by_cases h : M = M'
  · subst M'
    rw [ite_eq_left rfl]
    have hterm (z : SeesawCell p) :
        unitSlotVector p N M z * unitSlotVector p N M z =
          if z ∈ unitSlotSupport p N M then φ⁻¹ * φ⁻¹ else 0 := by
      simp only [unitSlotVector, φ]
      split_ifs <;> simp
    simp_rw [hterm]
    rw [Finset.sum_ite_mem]
    simp only [Finset.univ_inter, Finset.sum_const, unitSlotSupport_card, nsmul_eq_mul, Nat.cast_pow]
    change φ ^ 2 * (φ⁻¹ * φ⁻¹) = _
    field_simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro z _
    have hz : ¬(z ∈ unitSlotSupport p N M ∧ z ∈ unitSlotSupport p N M') := by
      intro hh
      exact h (Units.ext ((unitSlot_first p N M z hh.1).symm.trans
        (unitSlot_first p N M' z hh.2)))
    by_cases hM : z ∈ unitSlotSupport p N M
    · have hM' : z ∉ unitSlotSupport p N M' := fun h' => hz ⟨hM,h'⟩
      simp [unitSlotVector, hM']
    · simp [unitSlotVector, hM]

end SlotVectors

def slotEmbed (p : ℕ) [Fact p.Prime] (N : ModP2 p) :
    L2 (UnitP2 p) →L[ℂ] L2 (SeesawCell p) :=
  (Matrix.toEuclideanLin (fun z M => unitSlotVector p N M z)).toContinuousLinearMap

/-- The finite Weyl transform with the polar form of the two hyperbolic planes. -/
def fourierP2 (p : ℕ) [Fact p.Prime] :
    L2 (SeesawCell p) →L[ℂ] L2 (SeesawCell p) :=
  (Matrix.toEuclideanLin (fun z z' : SeesawCell p =>
    ((p : ℂ)^4)⁻¹ * ZMod.stdAddChar
      (-(z.1.1 * z'.2.1 + z.1.2 * z'.2.2 + z'.1.1 * z.2.1 + z'.1.2 * z.2.2)))).toContinuousLinearMap

/-- The concrete slot compression of the normalized finite Weyl transform. -/
def T (p : ℕ) [Fact p.Prime] (ν : LowUnit p) :
    L2 (UnitP2 p) →L[ℂ] L2 (UnitP2 p) :=
  let C := slotEmbed p (geomDigit p (ν : ZMod p))
  C.adjoint.comp ((fourierP2 p).comp C)

section ConcreteKernel

set_option maxHeartbeats 800000

variable (p : ℕ) [Fact p.Prime]

def concreteSlotPolar (z z' : SeesawCell p) : ModP2 p :=
  z.1.1 * z'.2.1 + z.1.2 * z'.2.2 + z'.1.1 * z.2.1 + z'.1.2 * z.2.2

theorem slotEmbed_single_value (N : ModP2 p) (M : UnitP2 p) (z : SeesawCell p) :
    slotEmbed p N (EuclideanSpace.single M (1 : ℂ)) z = unitSlotVector p N M z := by
  classical
  let A : Matrix (SeesawCell p) (UnitP2 p) ℂ := fun z M => unitSlotVector p N M z
  change (Matrix.toEuclideanLin A (EuclideanSpace.single M (1 : ℂ))).ofLp z = _
  rw [Matrix.ofLp_toLpLin]
  change Matrix.mulVec A (Pi.single M (1 : ℂ)) z = A z M
  exact congrFun (Matrix.mulVec_single_one A M) z

private theorem fourierP2_value (f : L2 (SeesawCell p)) (z : SeesawCell p) :
    fourierP2 p f z = ∑ z' : SeesawCell p,
      ((p : ℂ) ^ 4)⁻¹ * ZMod.stdAddChar (-concreteSlotPolar p z z') * f z' := by
  classical
  let A : Matrix (SeesawCell p) (SeesawCell p) ℂ := fun z z' =>
    ((p : ℂ)^4)⁻¹ * ZMod.stdAddChar (-concreteSlotPolar p z z')
  change (Matrix.toEuclideanLin A f).ofLp z = _
  rw [Matrix.ofLp_toLpLin]
  rfl

private theorem concreteT_entry_finite_sum (ν : LowUnit p) (a b : UnitP2 p) :
    let N := geomDigit p (ν : ZMod p)
    (T p ν (EuclideanSpace.single b (1 : ℂ))) a =
      ∑ z : SeesawCell p, star (unitSlotVector p N a z) *
        ∑ z' : SeesawCell p,
          ((p : ℂ) ^ 4)⁻¹ * ZMod.stdAddChar (-concreteSlotPolar p z z') *
            unitSlotVector p N b z' := by
  classical
  let N := geomDigit p (ν : ZMod p)
  let va := EuclideanSpace.single a (1 : ℂ)
  let vb := EuclideanSpace.single b (1 : ℂ)
  have hsa (z : SeesawCell p) : slotEmbed p N va z = unitSlotVector p N a z :=
    slotEmbed_single_value p N a z
  have hsb (z : SeesawCell p) : slotEmbed p N vb z = unitSlotVector p N b z :=
    slotEmbed_single_value p N b z
  change (T p ν vb) a = _
  calc
    _ = ⟪va, T p ν vb⟫_ℂ := by simp [va, EuclideanSpace.inner_single_left]
    _ = ⟪slotEmbed p N va, fourierP2 p (slotEmbed p N vb)⟫_ℂ := by
      simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, N]
    _ = _ := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro z _
      rw [RCLike.inner_apply']
      change star ((slotEmbed p N va) z) * ((fourierP2 p (slotEmbed p N vb)) z) = _
      rw [hsa, fourierP2_value]
      simp_rw [hsb]
      rfl

theorem unitSlotVector_star_eq (N : ModP2 p) (a : UnitP2 p) (z : SeesawCell p) :
    star (unitSlotVector p N a z) = unitSlotVector p N a z := by
  unfold unitSlotVector
  split_ifs <;> simp

theorem slotIndicator_bilinear {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (I : Finset ι) (J : Finset κ) (φ c : ℂ) (f : ι → κ → ℂ) :
    (∑ x : ι, (if x ∈ I then φ⁻¹ else 0) *
      ∑ y : κ, c * f x y * (if y ∈ J then φ⁻¹ else 0)) =
      c * (φ ^ 2)⁻¹ * ∑ x ∈ I, ∑ y ∈ J, f x y := by
  classical
  simp only [ite_mul, mul_ite, zero_mul, mul_zero]
  simp_rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [pow_two, mul_inv_rev]
  ring

omit [Fact p.Prime] in
theorem slotEmbedding_polar (N : ModP2 p) (a b c d : UnitP2 p)
    (hc : (c : ModP2 p) = N - (a : ModP2 p))
    (hd : (d : ModP2 p) = N - (b : ModP2 p))
    (x z y w : UnitP2 p) :
    concreteSlotPolar p (slotEmbedding p N a (x,z)) (slotEmbedding p N b (y,w)) =
      geomPlanePair p a b x y + geomPlanePair p c d z w := by
  have hx : slotEmbedding p N a (x,z) = (((x : ModP2 p), (z : ModP2 p)),
    ((a : ModP2 p) * p2UnitInverse x, (N - (a : ModP2 p)) * p2UnitInverse z)) := rfl
  have hy : slotEmbedding p N b (y,w) = (((y : ModP2 p), (w : ModP2 p)),
    ((b : ModP2 p) * p2UnitInverse y, (N - (b : ModP2 p)) * p2UnitInverse w)) := rfl
  rw [hx, hy]
  simp only [concreteSlotPolar, geomPlanePair, p2UnitInverse, Units.val_mul, hc, hd]
  ring

theorem slotPairSum_reindex {κ : Type*} [Fintype κ] (h : κ → κ → κ → κ → ℂ) :
    (∑ x : κ, ∑ z : κ, ∑ y : κ, ∑ w : κ, h x z y w) =
      ∑ y : κ, ∑ x : κ, ∑ w : κ, ∑ z : κ, h x z y w := by
  calc
    _ = ∑ x : κ, ∑ y : κ, ∑ z : κ, ∑ w : κ, h x z y w := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = ∑ y : κ, ∑ x : κ, ∑ z : κ, ∑ w : κ, h x z y w := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm

private theorem concrete_slot_support_sum (N : ModP2 p) (a b c d : UnitP2 p)
    (hc : (c : ModP2 p) = N - (a : ModP2 p))
    (hd : (d : ModP2 p) = N - (b : ModP2 p)) :
    (∑ z ∈ unitSlotSupport p N a, ∑ z' ∈ unitSlotSupport p N b,
       (ZMod.stdAddChar : AddChar (ModP2 p) ℂ) (-concreteSlotPolar p z z')) =
      ∑ y : UnitP2 p, ∑ x : UnitP2 p, ∑ w : UnitP2 p, ∑ z : UnitP2 p,
        ZMod.stdAddChar (-geomPlanePair p a b x y + -geomPlanePair p c d z w) := by
  classical
  let h (x z y w : UnitP2 p) :=
    (ZMod.stdAddChar : AddChar (ModP2 p) ℂ)
      (-geomPlanePair p a b x y + -geomPlanePair p c d z w)
  have harg (x z y w : UnitP2 p) :
      (ZMod.stdAddChar : AddChar (ModP2 p) ℂ)
        (-concreteSlotPolar p (slotEmbedding p N a (x,z)) (slotEmbedding p N b (y,w))) =
      h x z y w := by
    dsimp only [h]
    rw [slotEmbedding_polar p N a b c d hc hd]
    congr 1
    ring
  calc
    _ = ∑ x : UnitP2 p, ∑ z : UnitP2 p, ∑ y : UnitP2 p, ∑ w : UnitP2 p, h x z y w := by
      simp only [unitSlotSupport, Finset.sum_map, Fintype.sum_prod_type]
      simp_rw [harg]
    _ = _ := slotPairSum_reindex h

/-- Equation (2) for the concrete compression, with its actual adjoint and Fourier maps. -/
theorem concreteT_entry_kloosterman (ν : LowUnit p) (a b : UnitP2 p) :
    let N := geomDigit p (ν : ZMod p)
    (T p ν (EuclideanSpace.single b (1 : ℂ))) a =
      ((p : ℂ) ^ 4)⁻¹ * geomKloosterman p (-1) (-((a : ModP2 p) * (b : ModP2 p))) *
        geomKloosterman p (-1) (-((N - (a : ModP2 p)) * (N - (b : ModP2 p)))) := by
  classical
  let N := geomDigit p (ν : ZMod p)
  let cW := ((p : ℂ) ^ 4)⁻¹
  have hunit (a : UnitP2 p) : IsUnit (N - (a : ModP2 p)) := by
    apply (geom_isUnit_iff_reduce_ne_zero p _).mpr
    rw [map_sub, geom_reduce_digit, zero_sub, neg_ne_zero]
    exact (geom_isUnit_iff_reduce_ne_zero p _).mp a.isUnit
  let c : UnitP2 p := (hunit a).unit
  let d : UnitP2 p := (hunit b).unit
  have hc : (c : ModP2 p) = N - (a : ModP2 p) := IsUnit.unit_spec _
  have hd : (d : ModP2 p) = N - (b : ModP2 p) := IsUnit.unit_spec _
  change (T p ν (EuclideanSpace.single b (1 : ℂ))) a =
    cW * geomKloosterman p (-1) (-((a : ModP2 p) * (b : ModP2 p))) *
      geomKloosterman p (-1) (-((N - (a : ModP2 p)) * (N - (b : ModP2 p))))
  rw [← hc, ← hd]
  rw [concreteT_entry_finite_sum]
  simp_rw [unitSlotVector_star_eq]
  unfold unitSlotVector
  rw [slotIndicator_bilinear]
  rw [concrete_slot_support_sum p N a b c d hc hd]
  exact geom_two_plane_kernel p a b c d

end ConcreteKernel

end FareyGoldbach.ModP2SeesawSupercontraction.Core

open scoped BigOperators
noncomputable section
namespace FareyGoldbach.ModP2SeesawSupercontraction.Core

section EvenModel

variable (J : Type*) [Fintype J]

/-- Even functions in the coordinates consisting of a slot and a sign. -/
def pairedEvenSpace : Submodule ℂ (EuclideanSpace ℂ (J × Bool)) where
  carrier := {f | ∀ j, f (j, true) = f (j, false)}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg j
    change f (j, true) + g (j, true) = f (j, false) + g (j, false)
    rw [hf j, hg j]
  smul_mem' := by
    intro a f hf j
    change a * f (j, true) = a * f (j, false)
    rw [hf j]

def pairWeight : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private theorem pairWeight_ne_zero : pairWeight ≠ 0 := by
  unfold pairWeight
  exact inv_ne_zero (by exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ) < 2)))

private theorem norm_pairWeight_sq : ‖pairWeight‖ ^ 2 = 1 / 2 := by
  rw [pairWeight, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

/-- Duplicating each slot with weight \(2^{-1/2}\) is unitary onto its even subspace. -/
def pairedEvenIsometry : EuclideanSpace ℂ J ≃ₗᵢ[ℂ] pairedEvenSpace J where
  toFun f := ⟨WithLp.toLp 2 (fun i => pairWeight * f i.1), fun _ => rfl⟩
  invFun f := WithLp.toLp 2 (fun j => pairWeight⁻¹ * f.val (j, false))
  left_inv f := by
    apply WithLp.ofLp_injective 2
    funext j
    change pairWeight⁻¹ * (pairWeight * f j) = f j
    rw [← mul_assoc, inv_mul_cancel₀ pairWeight_ne_zero, one_mul]
  right_inv f := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    funext i
    change pairWeight * (pairWeight⁻¹ * f.val (i.1, false)) = f.val i
    rw [← mul_assoc, mul_inv_cancel₀ pairWeight_ne_zero, one_mul]
    rcases i with ⟨j,b⟩
    cases b
    · rfl
    · exact (f.property j).symm
  map_add' f g := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    funext i
    exact mul_add _ _ _
  map_smul' a f := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    funext i
    change pairWeight * (a * f i.1) = a * (pairWeight * f i.1)
    ring
  norm_map' f := by
    change ‖(WithLp.toLp 2 (fun i : J × Bool => pairWeight * f i.1) :
      EuclideanSpace ℂ (J × Bool))‖ = ‖f‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    change ∑ j : J, (∑ _ : Bool, ‖pairWeight * f j‖ ^ 2) = _
    apply Finset.sum_congr rfl
    intro j _
    simp only [Fintype.sum_bool, norm_mul, mul_pow, norm_pairWeight_sq]
    ring

@[simp] theorem pairedEvenIsometry_apply (f : EuclideanSpace ℂ J) (i : J × Bool) :
    (pairedEvenIsometry J f).val i = pairWeight * f i.1 := rfl

variable {J}

/-- On the slot space, a paired kernel is the sum of the two input signs in the positive row. -/
def pairedKernel (B : Matrix (J × Bool) (J × Bool) ℂ) : Matrix J J ℂ :=
  fun i j => B (i, false) (j, false) + B (i, false) (j, true)

/-- The entrywise intertwining for a kernel invariant under simultaneous sign flip. -/
theorem pairedEven_intertwines [DecidableEq J] (B : Matrix (J × Bool) (J × Bool) ℂ)
    (hB : ∀ i j b c, B (i, !b) (j, !c) = B (i, b) (j, c))
    (scale : ℂ) (f : EuclideanSpace ℂ J) (i : J × Bool) :
    (pairedEvenIsometry J (Matrix.toEuclideanLin (scale • pairedKernel B) f)).val i =
      scale * (Matrix.toEuclideanLin B ((pairedEvenIsometry J f).val)) i := by
  classical
  rw [pairedEvenIsometry_apply]
  change pairWeight * (Matrix.toEuclideanLin (scale • pairedKernel B) f).ofLp i.1 =
    scale * (Matrix.toEuclideanLin B ((pairedEvenIsometry J f).val)).ofLp i
  simp only [Matrix.ofLp_toLpLin]
  change pairWeight * (∑ j, (scale * pairedKernel B i.1 j) * f j) =
    scale * ∑ j : J × Bool, B i j * (pairWeight * f j.1)
  rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_bool, pairedKernel]
  rcases i with ⟨i,b⟩
  cases b
  · dsimp
    ring
  · have h1 : B (i, true) (j, false) = B (i, false) (j, true) := hB i j false true
    have h2 : B (i, true) (j, true) = B (i, false) (j, false) := hB i j false false
    dsimp
    rw [h1, h2]
    ring

end EvenModel
end FareyGoldbach.ModP2SeesawSupercontraction.Core

open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace FareyGoldbach.ModP2SeesawSupercontraction.Core

section BalancedRoots
variable (p : ℕ) [Fact p.Prime]

local notation "R" => ZMod (p ^ 2)
local notation "k" => ZMod p

/-- Minimal-absolute-value representative of the residue, cast into the depth-two ring. -/
def balancedLift (a : k) : R := (a.valMinAbs : R)

@[simp] theorem reduce_balancedLift (a : k) : geomReduce p (balancedLift p a) = a := by
  simpa only [balancedLift, map_intCast] using a.coe_valMinAbs

def lowUnit (u : Rˣ) : kˣ := Units.map (geomReduce p).toMonoidHom u

@[simp] theorem coe_lowUnit (u : Rˣ) : (lowUnit p u : k) = geomReduce p (u : R) :=
  rfl

/-- Each specified nonzero low root lifts uniquely when its square agrees in the residue field. -/
theorem henselUnitRoot (hp2 : p ≠ 2) (a : kˣ) (D : R)
    (ha : (a : k)^2 = geomReduce p D) :
    ∃! t : Rˣ, lowUnit p t = a ∧ (t : R)^2 = D := by
  obtain ⟨u, hu, _⟩ := geom_square_root_unique_digit p (geomLift p (a : k)) D
    (by rwa [geom_reduce_lift])
    (by rw [geom_reduce_lift]; exact mul_ne_zero (geom_two_ne_zero p hp2) a.ne_zero)
  let t := geomUnitLiftDigit p a u
  have ht : (t : R)^2 = D := by
    simpa only [t, geom_unit_lift_val] using hu
  have htred : lowUnit p t = a := by
    apply Units.ext
    exact geom_reduce_unit_lift p a u
  refine ⟨t, ⟨htred, ht⟩, ?_⟩
  rintro z ⟨hzred,hz⟩
  apply Units.ext
  exact geom_roots_eq_of_reduce_eq p hp2 (z : R) (t : R) t.isUnit (hz.trans ht.symm)
    (congrArg (fun u : kˣ => (u : k)) (hzred.trans htred.symm))

/-- The actual lifts of square roots over the balanced interval, for a unit multiplier. -/
def BalancedRoots (κ : Rˣ) :=
  {s : Rˣ // (κ : R) * (s : R)^2 =
    balancedLift p (geomReduce p ((κ : R) * (s : R)^2))}

instance (κ : Rˣ) : Fintype (BalancedRoots p κ) :=
  inferInstanceAs (Fintype {s : Rˣ // (κ : R) * (s : R)^2 =
    balancedLift p (geomReduce p ((κ : R) * (s : R)^2))})

/-- Reduction of the balanced root set is bijective onto the nonzero low residues. -/
def balancedRootEquiv (hp2 : p ≠ 2) (κ : Rˣ) : BalancedRoots p κ ≃ kˣ := by
  classical
  refine Equiv.ofBijective (fun s : BalancedRoots p κ => lowUnit p s.val) ⟨?_, ?_⟩
  · intro s t h
    have hr := congrArg (fun u : kˣ => (u : k)) h
    change geomReduce p (s.val : R) = geomReduce p (t.val : R) at hr
    have hs : (s.val : R)^2 = (t.val : R)^2 := by
      apply κ.isUnit.mul_left_cancel
      rw [s.property, t.property]
      simp only [map_mul, map_pow, hr]
    exact Subtype.ext (Units.ext
      (geom_roots_eq_of_reduce_eq p hp2 _ _ t.val.isUnit hs hr))
  · intro a
    let L := balancedLift p (geomReduce p (κ : R) * (a : k)^2)
    let D := ((κ⁻¹ : Rˣ) : R) * L
    have ha : (a : k)^2 = geomReduce p D := by
      dsimp [D, L]
      rw [map_mul, reduce_balancedLift, ← mul_assoc, ← map_mul,
        κ.inv_mul, map_one, one_mul]
    obtain ⟨s, ⟨hsred,hs⟩, _⟩ := henselUnitRoot p hp2 a D ha
    refine ⟨⟨s, ?_⟩, hsred⟩
    have hr : geomReduce p (s : R) = (a : k) :=
      congrArg (fun u : kˣ => (u : k)) hsred
    change (κ : R) * (s : R)^2 =
      balancedLift p (geomReduce p ((κ : R) * (s : R)^2))
    rw [map_mul, map_pow, hr, hs]
    dsimp [D, L]
    rw [← mul_assoc, κ.mul_inv, one_mul]

theorem balancedRootsCard (hp2 : p ≠ 2) (κ : Rˣ) :
    Fintype.card (BalancedRoots p κ) = p - 1 := by
  rw [Fintype.card_congr (balancedRootEquiv p hp2 κ), ZMod.card_units_eq_totient,
    Nat.totient_prime Fact.out]

omit [Fact p.Prime] in
theorem shiftedRootSquare (N M M' half : R) (x : Rˣ)
    (hhalf : 2 * half = 1) (hN : N^2 = 0) (hx : (x : R)^2 = M * M') :
    let y := (x : R) - N * (M + M') * half * ((x⁻¹ : Rˣ) : R)
    ((x : R) + y)^2 = (2*M-N)*(2*M'-N) := by
  let d := N * (M + M') * half * ((x⁻¹ : Rˣ) : R)
  have hd : 2 * (x : R) * d = N * (M + M') := by
    calc
      _ = N * (M + M') * (2 * half) * ((x : R) * ((x⁻¹ : Rˣ) : R)) := by dsimp [d]; ring
      _ = _ := by rw [hhalf, x.mul_inv, mul_one, mul_one]
  have hd₂ : d^2 = 0 := by simp [d, mul_pow, hN]
  change ((x : R) + ((x : R) - d))^2 = _
  linear_combination 4 * hx - 2 * hd + hd₂ - hN

omit [Fact p.Prime] in
theorem shiftedRootSquare_balanced (M M' half r r' : R) (x : Rˣ)
    (hhalf : 2 * half = 1) (hx : (x : R)^2 = M * M')
    (hM : M = (p : R) + 2*r) (hM' : M' = (p : R) + 2*r') :
    let y := (x : R) - (2*(p : R)) * (M + M') * half * ((x⁻¹ : Rˣ) : R)
    ((x : R) + y)^2 = 16*r*r' := by
  have hN : (2*(p : R))^2 = 0 := by rw [mul_pow, geom_square_p, mul_zero]
  have h := shiftedRootSquare p (2*(p : R)) M M' half x hhalf hN hx
  dsimp at h ⊢
  rw [h, hM, hM']
  ring

def rootValue (κ : Rˣ) (s : BalancedRoots p κ) : R :=
  (κ : R) * (s.val : R)^2

def rootRep (κ : Rˣ) (s : BalancedRoots p κ) : ℤ :=
  (geomReduce p (rootValue p κ s)).valMinAbs

theorem rootRep_cast (κ : Rˣ) (s : BalancedRoots p κ) : (rootRep p κ s : R) = rootValue p κ s :=
  s.property.symm

def ClassSlot (κ : Rˣ) := {r : R // r ∈ Set.range (rootValue p κ)}

instance (κ : Rˣ) : Fintype (ClassSlot p κ) := by
  classical
  unfold ClassSlot
  infer_instance

def negBalancedRoot (κ : Rˣ) (s : BalancedRoots p κ) : BalancedRoots p κ :=
  ⟨(-1) * s.val, by
    change (κ : R) * ((↑(-1 : Rˣ) : R) * (s.val : R))^2 =
      balancedLift p (geomReduce p ((κ : R) * ((↑(-1 : Rˣ) : R) * (s.val : R))^2))
    simpa using s.property⟩

@[simp] theorem negBalancedRoot_value (κ : Rˣ) (s : BalancedRoots p κ) :
    ((negBalancedRoot p κ s).val : R) = -(s.val : R) := by
  simp [negBalancedRoot]

theorem rootValue_neg (κ : Rˣ) (s : BalancedRoots p κ) :
    rootValue p κ (negBalancedRoot p κ s) = rootValue p κ s := by
  simp [rootValue]

theorem root_ne_neg (hp2 : p ≠ 2) (κ : Rˣ) (s : BalancedRoots p κ) :
    s ≠ negBalancedRoot p κ s := by
  intro h
  have h' := congrArg (fun s : BalancedRoots p κ => (s.val : R)) h
  rw [negBalancedRoot_value] at h'
  exact geom_unit_ne_neg p hp2 (s.val : R) s.val.isUnit h'

theorem rootValue_fibre (hp2 : p ≠ 2) (κ : Rˣ) (s t : BalancedRoots p κ)
    (h : rootValue p κ s = rootValue p κ t) :
    s = t ∨ s = negBalancedRoot p κ t := by
  have hsq : (s.val : R)^2 = (t.val : R)^2 := κ.isUnit.mul_left_cancel h
  rcases geom_unit_square_roots_eq_or_eq_neg p hp2 _ _ t.val.isUnit hsq with h | h
  · exact Or.inl (Subtype.ext (Units.ext h))
  · right
    exact Subtype.ext (Units.ext (h.trans (negBalancedRoot_value p κ t).symm))

def rootChoice (κ : Rˣ) (j : ClassSlot p κ) : BalancedRoots p κ :=
  Classical.choose j.property

theorem rootChoice_value (κ : Rˣ) (j : ClassSlot p κ) :
    rootValue p κ (rootChoice p κ j) = j.val := Classical.choose_spec j.property

def signedRoot (κ : Rˣ) (j : ClassSlot p κ × Bool) : BalancedRoots p κ :=
  if j.2 then negBalancedRoot p κ (rootChoice p κ j.1) else rootChoice p κ j.1

theorem signedRoot_value (κ : Rˣ) (j : ClassSlot p κ × Bool) :
    rootValue p κ (signedRoot p κ j) = j.1.val := by
  rcases j with ⟨j, b⟩
  cases b <;> simp [signedRoot, rootValue_neg, rootChoice_value]

/-- Each balanced short slot in the class has its two distinct signed lifts. -/
def classRootPairs (hp2 : p ≠ 2) (κ : Rˣ) : ClassSlot p κ × Bool ≃ BalancedRoots p κ := by
  refine Equiv.ofBijective (signedRoot p κ) ⟨?_, ?_⟩
  · rintro ⟨j, b⟩ ⟨l, c⟩ h
    have hj : j = l := Subtype.ext
      ((signedRoot_value p κ (j,b)).symm.trans
        ((congrArg (rootValue p κ) h).trans (signedRoot_value p κ (l,c))))
    subst l
    cases b <;> cases c
    · rfl
    · exact (root_ne_neg p hp2 κ (rootChoice p κ j)
        (by simpa [signedRoot] using h)).elim
    · exact (root_ne_neg p hp2 κ (rootChoice p κ j)
        (by simpa [signedRoot] using h.symm)).elim
    · rfl
  · intro s
    let j : ClassSlot p κ := ⟨rootValue p κ s, ⟨s, rfl⟩⟩
    have hj : rootValue p κ s = rootValue p κ (rootChoice p κ j) :=
      (rootChoice_value p κ j).symm
    rcases rootValue_fibre p hp2 κ s (rootChoice p κ j) hj with h | h
    · exact ⟨(j, false), by simpa [signedRoot] using h.symm⟩
    · exact ⟨(j, true), by simpa [signedRoot] using h.symm⟩

theorem rootRep_bounds (κ : Rˣ) (s : BalancedRoots p κ) :
    -(p : ℤ) ≤ 2 * rootRep p κ s ∧ 2 * rootRep p κ s ≤ (p : ℤ) := by
  have h := (geomReduce p (rootValue p κ s)).valMinAbs_mem_Ioc
  change -(p : ℤ) < rootRep p κ s * 2 ∧ rootRep p κ s * 2 ≤ (p : ℤ) at h
  exact ⟨by omega, by omega⟩

/-- The two coordinates of a pair of balanced roots at difference \(d\) lie in the short box. -/
theorem shortBoxDifference (κ : Rˣ) (s t : BalancedRoots p κ) (d : R)
    (hd : (t.val : R) = (s.val : R) + d) :
    let X := rootRep p κ t - rootRep p κ s
    let Y := 2 * (rootRep p κ s + rootRep p κ t)
    let lam := (κ : R) * d^2
    |X| ≤ 2*(p : ℤ) ∧ |Y| ≤ 2*(p : ℤ) ∧
    (X : R)^2 + lam^2 = lam*(Y : R) := by
  dsimp
  obtain ⟨hs1, hs2⟩ := rootRep_bounds p κ s
  obtain ⟨ht1, ht2⟩ := rootRep_bounds p κ t
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  push_cast
  rw [rootRep_cast, rootRep_cast]
  dsimp [rootValue]
  rw [hd]
  ring

/-- The difference of representatives determines the root when the difference is a unit. -/
theorem shortBoxDifference_injective (hp2 : p ≠ 2) (κ d : Rˣ)
    (s t s' t' : BalancedRoots p κ)
    (h : (t.val : R) = (s.val : R) + (d : R))
    (h' : (t'.val : R) = (s'.val : R) + (d : R))
    (hX : rootRep p κ t - rootRep p κ s = rootRep p κ t' - rootRep p κ s') :
    s = s' := by
  have h2 : IsUnit (2 : R) := (geom_isUnit_iff_reduce_ne_zero p _).2
    (by simpa only [map_ofNat] using geom_two_ne_zero p hp2)
  have hu : IsUnit (2*(κ : R)*(d : R)) := (h2.mul κ.isUnit).mul d.isUnit
  have hR := congrArg (fun z : ℤ => (z : R)) hX
  push_cast at hR
  rw [rootRep_cast, rootRep_cast, rootRep_cast, rootRep_cast] at hR
  dsimp [rootValue] at hR
  rw [h, h'] at hR
  have hr : (2*(κ : R)*(d : R)) * (s.val : R) =
      (2*(κ : R)*(d : R)) * (s'.val : R) := by linear_combination hR
  exact Subtype.ext (Units.ext (hu.mul_left_cancel hr))

end BalancedRoots
end FareyGoldbach.ModP2SeesawSupercontraction.Core

open scoped BigOperators
noncomputable section
namespace FareyGoldbach.ModP2SeesawSupercontraction.Core

section ClassKernel
variable (p : ℕ) [Fact p.Prime]

local notation "R" => ZMod (p ^ 2)
local notation "k" => ZMod p
local notation "eR" => (ZMod.stdAddChar : AddChar R ℂ)

private theorem reduce_p : geomReduce p (p : R) = 0 := by
  rw [map_natCast, ZMod.natCast_self]

theorem classSlotValue_isUnit (hp2 : p ≠ 2) (κ : Rˣ) (j : ClassSlot p κ) :
    IsUnit ((p : R) + 2*j.val) := by
  apply (geom_isUnit_iff_reduce_ne_zero p _).2
  have hj : IsUnit j.val := by
    rw [← rootChoice_value p κ j]
    exact κ.isUnit.mul ((rootChoice p κ j).val.isUnit.pow 2)
  rw [map_add, reduce_p, zero_add, map_mul, map_ofNat]
  exact mul_ne_zero (geom_two_ne_zero p hp2) ((geom_isUnit_iff_reduce_ne_zero p _).1 hj)

def classSlotUnit (hp2 : p ≠ 2) (κ : Rˣ) (j : ClassSlot p κ) : Rˣ :=
  (classSlotValue_isUnit p hp2 κ j).unit

@[simp] theorem classSlotUnit_value (hp2 : p ≠ 2) (κ : Rˣ) (j : ClassSlot p κ) :
    (classSlotUnit p hp2 κ j : R) = (p : R) + 2*j.val :=
  IsUnit.unit_spec (classSlotValue_isUnit p hp2 κ j)

/-- Each unit-square root sum collects the pair of opposite roots. -/
theorem sum_unitRoots (hp2 : p ≠ 2) (D : R) (x : Rˣ) (hx : (x : R)^2 = D)
    (f : Rˣ → ℂ) :
    (∑ z : Rˣ, if (z : R)^2 = D then f z else 0) = f x + f ((-1)*x) := by
  classical
  let y : Rˣ := (-1)*x
  have hy : (y : R) = -(x : R) := by simp [y]
  have hxy : x ≠ y := by
    intro h
    exact geom_unit_ne_neg p hp2 (x : R) x.isUnit
      ((congrArg (fun u : Rˣ => (u : R)) h).trans hy)
  have hcond (z : Rˣ) : (z : R)^2 = D ↔ z = x ∨ z = y := by
    rw [← hx]
    constructor
    · intro hz
      rcases geom_unit_square_roots_eq_or_eq_neg p hp2 _ _ x.isUnit hz with hz | hz
      · exact Or.inl (Units.ext hz)
      · exact Or.inr (Units.ext (hz.trans hy.symm))
    · rintro (rfl | rfl)
      · rfl
      · rw [hy, neg_sq]
  simp_rw [hcond]
  have hfilter : (Finset.univ : Finset Rˣ).filter (fun z => z = x ∨ z = y) =
      ({x, y} : Finset Rˣ) := by
    ext z
    simp
  rw [← Finset.sum_filter, hfilter, Finset.sum_pair hxy]

omit [Fact p.Prime] in
theorem geomShiftedRoot_neg (N M L half : R) (x : Rˣ) :
    geomShiftedRoot p N M L half ((-1)*x) = -(geomShiftedRoot p N M L half x) := by
  simp [geomShiftedRoot]
  ring

/-- The same-sign stationary kernel before conjugating to signed square-root coordinates. -/
def sameSignKernel (N half : R) (c M L : Rˣ) : ℂ :=
  ((p : ℂ)^2)⁻¹ * ∑ x : Rˣ, if (x : R)^2 = (M : R)*(L : R) then
    eR ((c : R) * (-2 * ((x : R) + geomShiftedRoot p N (M : R) (L : R) half x))) else 0

theorem classRootPhase (hp2 : p ≠ 2) (κ : Rˣ) (i j : ClassSlot p κ)
    (half : R) (hhalf : 2*half = 1) :
    ∃ x : Rˣ, let M := (classSlotUnit p hp2 κ i : R)
      let L := (classSlotUnit p hp2 κ j : R)
      let s := ((rootChoice p κ i).val : R)
      let t := ((rootChoice p κ j).val : R)
      (x : R)^2 = M*L ∧
      (x : R) + geomShiftedRoot p (2*(p : R)) M L half x = 4*(κ : R)*s*t := by
  let M := classSlotUnit p hp2 κ i
  let L := classSlotUnit p hp2 κ j
  let s := (rootChoice p κ i).val
  let t := (rootChoice p κ j).val
  let a0 : k := 2 * geomReduce p (κ : R) * geomReduce p (s : R) * geomReduce p (t : R)
  have hnz (z : Rˣ) : geomReduce p (z : R) ≠ 0 :=
    (geom_isUnit_iff_reduce_ne_zero p _).1 z.isUnit
  have ha0 : a0 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (geom_two_ne_zero p hp2)
    (hnz κ)) (hnz s)) (hnz t)
  let a : kˣ := Units.mk0 a0 ha0
  have hM : (M : R) = (p : R) + 2*((κ : R)*(s : R)^2) := by
    calc
      _ = (p : R) + 2*i.val := classSlotUnit_value p hp2 κ i
      _ = _ := congrArg (fun r : R => (p : R) + 2*r) (rootChoice_value p κ i).symm
  have hL : (L : R) = (p : R) + 2*((κ : R)*(t : R)^2) := by
    calc
      _ = (p : R) + 2*j.val := classSlotUnit_value p hp2 κ j
      _ = _ := congrArg (fun r : R => (p : R) + 2*r) (rootChoice_value p κ j).symm
  have ha : (a : k)^2 = geomReduce p ((M : R)*(L : R)) := by
    rw [hM, hL]
    simp only [map_mul, map_add, reduce_p, zero_add, map_ofNat, map_pow]
    change a0^2 = _
    dsimp [a0]
    ring
  obtain ⟨x, ⟨hxred,hx⟩, _⟩ := henselUnitRoot p hp2 a _ ha
  refine ⟨x, hx, ?_⟩
  change (x : R) + geomShiftedRoot p _ (M : R) (L : R) half x = _
  have h4 : IsUnit (4 : R) := (geom_isUnit_iff_reduce_ne_zero p _).2 (by
    rw [map_ofNat, show (4 : k) = 2*2 by ring]
    exact mul_ne_zero (geom_two_ne_zero p hp2) (geom_two_ne_zero p hp2))
  apply geom_roots_eq_of_reduce_eq p hp2 _ _ (((h4.mul κ.isUnit).mul s.isUnit).mul t.isUnit)
  · have hs := shiftedRootSquare_balanced p (M : R) (L : R) half
        ((κ : R)*(s : R)^2) ((κ : R)*(t : R)^2) x hhalf hx hM hL
    change ((x : R) + geomShiftedRoot p _ (M : R) (L : R) half x)^2 = _ at hs
    rw [hs]
    ring
  · have hr : geomReduce p (x : R) = a0 :=
      congrArg (fun a : kˣ => (a : k)) hxred
    simp only [geomShiftedRoot, map_add, map_sub, map_mul, map_ofNat, reduce_p, mul_zero,
      zero_mul, sub_zero, hr]
    dsimp [a0]
    ring

theorem classHighEntry (hp2 : p ≠ 2) (κ : Rˣ) (i j : ClassSlot p κ)
    (half : R) (hhalf : 2*half = 1) (c : Rˣ) :
    let s := ((rootChoice p κ i).val : R)
    let t := ((rootChoice p κ j).val : R)
    sameSignKernel p (2*(p : R)) half c (classSlotUnit p hp2 κ i) (classSlotUnit p hp2 κ j) =
      ((p : ℂ)^2)⁻¹ *
        (eR (-8*(c : R)*(κ : R)*s*t) + eR (8*(c : R)*(κ : R)*s*t)) := by
  obtain ⟨x, hx, hphase⟩ := classRootPhase p hp2 κ i j half hhalf
  dsimp only at hx hphase ⊢
  unfold sameSignKernel
  rw [sum_unitRoots p hp2 _ x hx]
  have hxneg : (((-1)*x : Rˣ) : R) = -(x : R) := by simp
  rw [geomShiftedRoot_neg, hxneg, ← neg_add, hphase]
  congr 2 <;> ring_nf

def classFourier (κ c : Rˣ) : Matrix (ClassSlot p κ × Bool) (ClassSlot p κ × Bool) ℂ :=
  fun i j => (p : ℂ)⁻¹ * eR (-8*(c : R)*(κ : R)*
    ((signedRoot p κ i).val : R)*((signedRoot p κ j).val : R))

private theorem signedRoot_flip (κ : Rˣ) (j : ClassSlot p κ) (b : Bool) :
    ((signedRoot p κ (j, !b)).val : R) = -((signedRoot p κ (j,b)).val : R) := by
  cases b <;> simp [signedRoot]

theorem classFourier_flip (κ c : Rˣ) (i j : ClassSlot p κ) (b d : Bool) :
    classFourier p κ c (i, !b) (j, !d) = classFourier p κ c (i,b) (j,d) := by
  simp only [classFourier, signedRoot_flip]
  congr 2
  ring

def highClassMatrix (hp2 : p ≠ 2) (κ c : Rˣ) (half : R) :
    Matrix (ClassSlot p κ) (ClassSlot p κ) ℂ :=
  fun i j => sameSignKernel p (2*(p : R)) half c
    (classSlotUnit p hp2 κ i) (classSlotUnit p hp2 κ j)

theorem highClassMatrix_pair (hp2 : p ≠ 2) (κ c : Rˣ) (half : R) (hhalf : 2*half = 1) :
    highClassMatrix p hp2 κ c half = (p : ℂ)⁻¹ • pairedKernel (classFourier p κ c) := by
  ext i j
  rw [highClassMatrix, classHighEntry p hp2 κ i j half hhalf]
  simp only [pairedKernel, Matrix.smul_apply, smul_eq_mul, classFourier, signedRoot,
    Bool.false_eq_true, ↓reduceIte, negBalancedRoot_value]
  rw [show -8 * (c : R) * (κ : R) * ((rootChoice p κ i).val : R) *
      (-((rootChoice p κ j).val : R)) =
      8 * (c : R) * (κ : R) * ((rootChoice p κ i).val : R) *
      ((rootChoice p κ j).val : R) by ring, ← inv_pow]
  ring

/-- On each short square class the same-sign kernel is unitarily equivalent
to the normalized Fourier matrix on its signed roots, restricted to even vectors. -/
theorem shortHighClassModel (hp2 : p ≠ 2) (κ c : Rˣ) (half : R) (hhalf : 2*half = 1)
    [DecidableEq (ClassSlot p κ)] :
    ∃ U : L2 (ClassSlot p κ) ≃ₗᵢ[ℂ] pairedEvenSpace (ClassSlot p κ),
      ∀ f i, (U (Matrix.toEuclideanLin (highClassMatrix p hp2 κ c half) f)).val i =
        (p : ℂ)⁻¹ * Matrix.toEuclideanLin (classFourier p κ c) (U f).val i := by
  refine ⟨pairedEvenIsometry _, fun f i => ?_⟩
  rw [highClassMatrix_pair p hp2 κ c half hhalf]
  exact pairedEven_intertwines _ (classFourier_flip p κ c) _ f i

end ClassKernel
end FareyGoldbach.ModP2SeesawSupercontraction.Core

open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
namespace FareyGoldbach.ModP2SeesawSupercontraction.Core

section MatrixTransfer
variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]

/-- Simultaneous row and column reindexing preserves the Euclidean operator bound. -/
theorem reindex_operatorNorm_le (B : Matrix τ τ ℂ) (e : ι ≃ τ) :
    ‖B.submatrix e e‖ ≤ ‖B‖ := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  let A := (Matrix.toEuclideanLin (B.submatrix e e)).toContinuousLinearMap
  let C := (Matrix.toEuclideanLin B).toContinuousLinearMap
  have h (f : EuclideanSpace ℂ ι) : U (A f) = C (U f) := by
    apply WithLp.ofLp_injective 2
    funext j
    change (Matrix.toEuclideanLin (B.submatrix e e) f).ofLp (e.symm j) =
      (Matrix.toEuclideanLin B (U f)).ofLp j
    simp only [Matrix.ofLp_toLpLin]
    change (∑ i : ι, B (e (e.symm j)) (e i) * f i) =
      ∑ v : τ, B j v * f (e.symm v)
    rw [e.apply_symm_apply, ← e.sum_comp (fun v => B j v * f (e.symm v))]
    simp
  change ‖A‖ ≤ ‖C‖
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  rw [← U.norm_map (A f), h, ← U.norm_map f]
  exact C.le_opNorm (U f)

end MatrixTransfer

section Roots
variable (p : ℕ) [Fact p.Prime]

local notation "R" => ZMod (p ^ 2)

def rootFinset (κ : Rˣ) : Finset R :=
  Finset.univ.image (fun s : BalancedRoots p κ => (s.val : R))

def rootFinsetEquiv (κ : Rˣ) : BalancedRoots p κ ≃ ↑(rootFinset p κ) := by
  let f (s : BalancedRoots p κ) : ↑(rootFinset p κ) :=
    ⟨(s.val : R), Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro s t h
    apply Subtype.ext
    exact Units.ext (congrArg Subtype.val h)
  · intro v
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp v.property
    exact ⟨s, Subtype.ext hs⟩

@[simp] theorem rootFinsetEquiv_val (κ : Rˣ) (s : BalancedRoots p κ) :
    ((rootFinsetEquiv p κ s).val : R) = (s.val : R) := rfl

theorem rootFinset_card (hp2 : p ≠ 2) (κ : Rˣ) : (rootFinset p κ).card = p-1 := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (rootFinsetEquiv p κ),
    balancedRootsCard p hp2 κ]

theorem rootFinset_singleLift (hp2 : p ≠ 2) (κ : Rˣ) :
    Function.Injective (fun t : ↑(rootFinset p κ) => geomReduce p t.val) := by
  intro s t h
  let f := rootFinsetEquiv p κ
  have h' : lowUnit p (f.symm s).val = lowUnit p (f.symm t).val := by
    apply Units.ext
    change geomReduce p ((f.symm s).val : R) = geomReduce p ((f.symm t).val : R)
    have hs : ((f.symm s).val : R) = s.val :=
      congrArg Subtype.val (f.apply_symm_apply s)
    have ht : ((f.symm t).val : R) = t.val :=
      congrArg Subtype.val (f.apply_symm_apply t)
    rw [hs,ht]
    exact h
  apply f.symm.injective
  exact (balancedRootEquiv p hp2 κ).injective h'

theorem rootFinset_represented (κ : Rˣ) (t : ↑(rootFinset p κ)) :
    ∃ r : ℤ, -(p : ℤ) ≤ r ∧ r ≤ p ∧ (r : R) = (κ : R) * t.val^2 := by
  let f := rootFinsetEquiv p κ
  let s := f.symm t
  have ht : (s.val : R) = t.val := congrArg Subtype.val (f.apply_symm_apply t)
  have hr := rootRep_bounds p κ s
  exact ⟨rootRep p κ s, by omega, by omega, by rw [rootRep_cast, rootValue, ht]⟩

set_option maxHeartbeats 800000 in
/-- Restricting the root Fourier operator to the even subspace does not increase its norm. -/
theorem highClass_operatorNorm_le (hp2 : p ≠ 2) (κ c : Rˣ) (half : R) (hhalf : 2*half = 1)
    [DecidableEq (ClassSlot p κ)] :
    ‖highClassMatrix p hp2 κ c half‖ ≤ ‖(p : ℂ)⁻¹ • classFourier p κ c‖ := by
  obtain ⟨U,hU⟩ := shortHighClassModel p hp2 κ c half hhalf
  let A := (Matrix.toEuclideanLin (highClassMatrix p hp2 κ c half)).toContinuousLinearMap
  let B := (Matrix.toEuclideanLin (classFourier p κ c)).toContinuousLinearMap
  have h (f : L2 (ClassSlot p κ)) : (U (A f)).val = (p : ℂ)⁻¹ • B (U f).val := by
    apply WithLp.ofLp_injective 2
    funext i
    exact hU f i
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def, map_smul]
  change ‖A‖ ≤ ‖(p : ℂ)⁻¹ • B‖
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  rw [← U.norm_map (A f)]
  change ‖(U (A f)).val‖ ≤ _
  rw [h]
  change ‖((p : ℂ)⁻¹ • B) (U f).val‖ ≤ _
  simpa only [Submodule.norm_coe, U.norm_map] using
    (((p : ℂ)⁻¹ • B)).le_opNorm (U f).val

end Roots
end FareyGoldbach.ModP2SeesawSupercontraction.Core

open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
namespace FareyGoldbach.ModP2SeesawSupercontraction.Core

section FullHigh
variable (p : ℕ) [Fact p.Prime]

local notation "R" => ZMod (p ^ 2)
local notation "k" => ZMod p
local notation "G" => (ZMod p)ˣ

def shortSlot (hp2 : p ≠ 2) (a : G) : Rˣ :=
  ((geom_isUnit_iff_reduce_ne_zero p ((p : R)+2*balancedLift p (a : k))).2 (by
    simp only [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_add, map_ofNat,
      reduce_balancedLift]
    exact mul_ne_zero (geom_two_ne_zero p hp2) a.ne_zero)).unit

@[simp] theorem shortSlot_value (hp2 : p ≠ 2) (a : G) :
    (shortSlot p hp2 a : R) = (p : R)+2*balancedLift p (a : k) := IsUnit.unit_spec _

private theorem shortSlot_reduce (hp2 : p ≠ 2) (a : G) :
    geomReduce p (shortSlot p hp2 a : R) = 2*(a : k) := by
  rw [shortSlot_value]
  simp only [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_add,
    map_ofNat, reduce_balancedLift]

theorem classSlot_balanced (κ : Rˣ) (j : ClassSlot p κ) :
    j.val = balancedLift p (geomReduce p j.val) := by
  rw [← rootChoice_value p κ j]
  exact (rootChoice p κ j).property

theorem classSlot_value_isUnit (κ : Rˣ) (j : ClassSlot p κ) : IsUnit j.val := by
  rw [← rootChoice_value p κ j]
  exact κ.isUnit.mul ((rootChoice p κ j).val.isUnit.pow 2)

def classIndex (κ : Rˣ) (j : ClassSlot p κ) : G :=
  lowUnit p (classSlot_value_isUnit p κ j).unit

@[simp] theorem classIndex_coe (κ : Rˣ) (j : ClassSlot p κ) :
    (classIndex p κ j : k) = geomReduce p j.val := by
  rw [classIndex, coe_lowUnit, IsUnit.unit_spec]

def classIndexEmbedding (κ : Rˣ) : ClassSlot p κ ↪ G where
  toFun := classIndex p κ
  inj' := by
    intro j l h
    have h' := congrArg (fun a : G => (a : k)) h
    simp only [classIndex_coe] at h'
    apply Subtype.ext
    calc
      _ = balancedLift p (geomReduce p j.val) := classSlot_balanced p κ j
      _ = balancedLift p (geomReduce p l.val) := congrArg (balancedLift p) h'
      _ = _ := (classSlot_balanced p κ l).symm

theorem classIndex_exists (hp2 : p ≠ 2) (κ : Rˣ) (a b : G)
    (ha : (a : k) = geomReduce p (κ : R) * (b : k)^2) :
    ∃ j : ClassSlot p κ, classIndex p κ j = a := by
  let s := (balancedRootEquiv p hp2 κ).symm b
  let j : ClassSlot p κ := ⟨rootValue p κ s, ⟨s, rfl⟩⟩
  have hs : geomReduce p (s.val : R) = (b : k) := by
    exact congrArg (fun u : G => (u : k)) ((balancedRootEquiv p hp2 κ).apply_symm_apply b)
  refine ⟨j, Units.ext ?_⟩
  rw [classIndex_coe, ha]
  change geomReduce p (rootValue p κ s) = _
  rw [rootValue, map_mul, map_pow, hs]

theorem classShortSlot (hp2 : p ≠ 2) (κ : Rˣ) (j : ClassSlot p κ) :
    shortSlot p hp2 (classIndex p κ j) = classSlotUnit p hp2 κ j := by
  apply Units.ext
  rw [shortSlot_value, classSlotUnit_value, classIndex_coe, ← classSlot_balanced]

def shortHighMatrix (hp2 : p ≠ 2) (c : Rˣ) (half : R) : Matrix G G ℂ :=
  fun a b => sameSignKernel p (2*(p : R)) half c (shortSlot p hp2 a) (shortSlot p hp2 b)

/-- An off-class entry is zero, since a depth-two root would give a low root in the class. -/
theorem shortHigh_offClass (hp2 : p ≠ 2) (κ c : Rˣ) (half : R)
    (j : ClassSlot p κ) (a : G) (ha : ¬ ∃ l : ClassSlot p κ, classIndex p κ l = a) :
    shortHighMatrix p hp2 c half (classIndex p κ j) a = 0 := by
  classical
  unfold shortHighMatrix sameSignKernel
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro x _
  apply ite_eq_right
  intro hx
  let s := (rootChoice p κ j).val
  let zz : k := 2*geomReduce p (κ : R)*geomReduce p (s : R)
  have hUnit (q : Rˣ) : geomReduce p (q : R) ≠ 0 :=
    (geom_isUnit_iff_reduce_ne_zero p _).1 q.isUnit
  have hzz : zz ≠ 0 := mul_ne_zero
    (mul_ne_zero (geom_two_ne_zero p hp2) (hUnit κ)) (hUnit s)
  let b : G := Units.mk0 (geomReduce p (x : R) / zz) (div_ne_zero (hUnit x) hzz)
  have hx0 := congrArg (geomReduce p) hx
  rw [map_pow, map_mul, shortSlot_reduce, shortSlot_reduce, classIndex_coe,
    ← rootChoice_value p κ j, rootValue, map_mul, map_pow] at hx0
  apply ha (classIndex_exists p hp2 κ a b ?_)
  change (a : k) = geomReduce p (κ : R)*(geomReduce p (x : R) / zz)^2
  rw [div_pow, ← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero 2 hzz)).2
  dsimp [zz]
  linear_combination -geomReduce p (κ : R)*hx0

def classPull (κ : Rˣ) (f : L2 G) : L2 (ClassSlot p κ) :=
  WithLp.toLp 2 (fun j => f (classIndex p κ j))

@[simp] theorem classPull_apply (κ : Rˣ) (f : L2 G) (j : ClassSlot p κ) :
    classPull p κ f j = f (classIndex p κ j) := rfl

/-- Restriction to a square class intertwines the full short high matrix with its class model. -/
theorem highClass_intertwines (hp2 : p ≠ 2) (κ c : Rˣ) (half : R)
    [DecidableEq (ClassSlot p κ)] (f : L2 G) :
    classPull p κ (Matrix.toEuclideanLin (shortHighMatrix p hp2 c half) f) =
      Matrix.toEuclideanLin (highClassMatrix p hp2 κ c half) (classPull p κ f) := by
  classical
  apply WithLp.ofLp_injective 2
  funext j
  change (Matrix.toEuclideanLin (shortHighMatrix p hp2 c half) f).ofLp (classIndex p κ j) =
    (Matrix.toEuclideanLin (highClassMatrix p hp2 κ c half) (classPull p κ f)).ofLp j
  simp only [Matrix.ofLp_toLpLin]
  change (∑ a : G, shortHighMatrix p hp2 c half (classIndex p κ j) a * f a) =
    ∑ l : ClassSlot p κ, highClassMatrix p hp2 κ c half j l * classPull p κ f l
  let S : Finset G := Finset.univ.map (classIndexEmbedding p κ)
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro l _
    change shortHighMatrix p hp2 c half (classIndex p κ j) (classIndex p κ l) *
        f (classIndex p κ l) = _
    simp only [shortHighMatrix, classShortSlot, classPull_apply, highClassMatrix]
  · intro a _ ha
    have hna : ¬ ∃ l : ClassSlot p κ, classIndex p κ l = a := by
      rintro ⟨l,hl⟩
      exact ha (Finset.mem_map.mpr ⟨l,Finset.mem_univ _,hl⟩)
    rw [shortHigh_offClass p hp2 κ c half j a hna, zero_mul]

/-- Pulling back the class restriction to signed roots duplicates its squared norm. -/
theorem classPull_root_norm_sq (hp2 : p ≠ 2) (κ : Rˣ) (f : L2 G) :
    2 * ‖classPull p κ f‖ ^ 2 =
      ∑ a : G, ‖f (lowUnit p κ * a^2)‖ ^ 2 := by
  let F (s : BalancedRoots p κ) := ‖f (lowUnit p κ * (lowUnit p s.val)^2)‖^2
  have hindex (j : ClassSlot p κ × Bool) :
      lowUnit p κ * (lowUnit p (signedRoot p κ j).val)^2 = classIndex p κ j.1 := by
    apply Units.ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, coe_lowUnit, classIndex_coe]
    rw [← signedRoot_value p κ j, rootValue, map_mul, map_pow]
  calc
    _ = ∑ j : ClassSlot p κ × Bool, ‖f (classIndex p κ j.1)‖^2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fintype.sum_bool, classPull_apply]
      ring
    _ = ∑ s : BalancedRoots p κ, F s := by
      rw [← (classRootPairs p hp2 κ).sum_comp F]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ‖f (classIndex p κ j.1)‖^2 =
        ‖f (lowUnit p κ * (lowUnit p (signedRoot p κ j).val)^2)‖^2
      rw [hindex]
    _ = _ := (balancedRootEquiv p hp2 κ).sum_comp
      (fun a : G => ‖f (lowUnit p κ * a^2)‖^2)

def classRep (a : G) : Rˣ := geomUnitLiftDigit p a 0

@[simp] theorem lowUnit_classRep (a : G) : lowUnit p (classRep p a) = a :=
  Units.ext (geom_reduce_unit_lift p a 0)

/-- Summing the squared norms of the class restrictions counts every short slot equally. -/
theorem classPull_average (hp2 : p ≠ 2) (f : L2 G) :
    2 * (∑ a : G, ‖classPull p (classRep p a) f‖ ^ 2) =
      (Fintype.card G : ℝ) * ‖f‖ ^ 2 := by
  rw [Finset.mul_sum]
  simp_rw [classPull_root_norm_sq p hp2, lowUnit_classRep]
  rw [Finset.sum_comm]
  have h (s : G) : (∑ a : G, ‖f (a*s^2)‖^2) = ‖f‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp (Equiv.mulRight (s^2)) (fun a : G => ‖f a‖^2)
  simp_rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- An identical bound on all short square classes controls the whole short high operator. -/
theorem shortHighMatrix_norm_le (hp2 : p ≠ 2) (c : Rˣ) (half : R) (D : ℝ)
    (hD : 0 ≤ D) (hClass : ∀ (κ : Rˣ) [DecidableEq (ClassSlot p κ)],
      ‖highClassMatrix p hp2 κ c half‖ ≤ D) :
    ‖shortHighMatrix p hp2 c half‖ ≤ D := by
  classical
  let A := (Matrix.toEuclideanLin (shortHighMatrix p hp2 c half)).toContinuousLinearMap
  change ‖A‖ ≤ D
  apply ContinuousLinearMap.opNorm_le_bound _ hD
  intro f
  have ht (a : G) :
      ‖classPull p (classRep p a) (A f)‖ ^ 2 ≤ D^2 * ‖classPull p (classRep p a) f‖ ^ 2 := by
    let κ := classRep p a
    let B := (Matrix.toEuclideanLin (highClassMatrix p hp2 κ c half)).toContinuousLinearMap
    change ‖classPull p κ (A f)‖^2 ≤ _
    rw [show classPull p κ (A f) = B (classPull p κ f) from highClass_intertwines p hp2 κ c half f]
    have hb : ‖B‖ ≤ D := hClass κ
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((B.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) _
  have hs :
      (Fintype.card G : ℝ) * ‖A f‖^2 ≤
      (Fintype.card G : ℝ) * (D * ‖f‖)^2 := by
    calc
      _ = 2 * (∑ a : G, ‖classPull p (classRep p a) (A f)‖^2) :=
        (classPull_average p hp2 (A f)).symm
      _ ≤ 2 * (∑ a : G, D^2 * ‖classPull p (classRep p a) f‖^2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ht a) (by norm_num)
      _ = D^2 * (2 * (∑ a : G, ‖classPull p (classRep p a) f‖^2)) := by
        rw [← Finset.mul_sum]
        ring
      _ = _ := by rw [classPull_average p hp2]; ring
  have hc : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD (norm_nonneg _))).mp
    ((mul_le_mul_iff_of_pos_left hc).mp hs)

end FullHigh
end FareyGoldbach.ModP2SeesawSupercontraction.Core

open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section

namespace FareyGoldbach.ModP2SeesawSupercontraction.Core

section GlobalModel
variable (p : ℕ) [Fact p.Prime]

local notation "R" => ZMod (p ^ 2)
local notation "k" => ZMod p
local notation "G" => (ZMod p)ˣ

/-- The square class and the class of a specified nonsquare low unit. -/
def classPair (u : G) : Bool → Rˣ
  | false => 1
  | true => classRep p u

abbrev GlobalClassSlots (u : G) := Σ b : Bool, ClassSlot p (classPair p u b)

abbrev GlobalEvenRoots (u : G) :=
  PiLp 2 fun b : Bool => pairedEvenSpace (ClassSlot p (classPair p u b))

private theorem classIndex_character (κ : Rˣ) (j : ClassSlot p κ) :
    quadraticChar k (classIndex p κ j : k) = quadraticChar k (geomReduce p (κ : R)) := by
  have hnonzero : geomReduce p ((rootChoice p κ j).val : R) ≠ 0 :=
    (geom_isUnit_iff_reduce_ne_zero p _).1 (rootChoice p κ j).val.isUnit
  rw [classIndex_coe, ← rootChoice_value p κ j, rootValue, map_mul, map_pow,
    map_mul, quadraticChar_sq_one' hnonzero, mul_one]

private theorem classPair_character (u : G) (hu : quadraticChar k (u : k) = -1) (b : Bool) :
    quadraticChar k (geomReduce p (classPair p u b : R)) = if b then -1 else 1 := by
  cases b
  · simp [classPair]
  · change quadraticChar k (lowUnit p (classRep p u) : k) = -1
    rwa [lowUnit_classRep]

def globalClassIndex (u : G) (j : GlobalClassSlots p u) : G :=
  classIndex p (classPair p u j.1) j.2

theorem globalClassIndex_bijective (hp2 : p ≠ 2) (u : G)
    (hu : quadraticChar k (u : k) = -1) : Function.Bijective (globalClassIndex p u) := by
  constructor
  · rintro ⟨b,j⟩ ⟨d,l⟩ hjl
    have h := congrArg (fun z : G => quadraticChar k (z : k)) hjl
    change quadraticChar k (classIndex p (classPair p u b) j : k) =
      quadraticChar k (classIndex p (classPair p u d) l : k) at h
    rw [classIndex_character, classIndex_character,
      classPair_character p u hu b, classPair_character p u hu d] at h
    have hbd : b = d := by
      cases b <;> cases d <;> first | rfl | norm_num at h
    subst d
    have h' : j = l := (classIndexEmbedding p (classPair p u b)).injective hjl
    subst l
    rfl
  · intro a
    obtain ha | ha := quadraticChar_dichotomy a.ne_zero
    · obtain ⟨r, hr⟩ := (quadraticChar_one_iff_isSquare a.ne_zero).1 ha
      have hr0 : r ≠ 0 := by
        intro h
        simp [h] at hr
      let s : G := Units.mk0 r hr0
      have hs : (a : k) = geomReduce p (classPair p u false : R) * (s : k)^2 := by
        change (a : k) = geomReduce p (1 : R) * r^2
        rwa [map_one, one_mul, pow_two]
      obtain ⟨j, hj⟩ := classIndex_exists p hp2 (classPair p u false) a s hs
      exact ⟨⟨false, j⟩, hj⟩
    · have hχ : quadraticChar k ((u : k) * (a : k)) = 1 := by
        rw [map_mul, hu, ha]
        norm_num
      obtain ⟨r, hr⟩ := (quadraticChar_one_iff_isSquare (mul_ne_zero u.ne_zero a.ne_zero)).1 hχ
      have hr0 : r ≠ 0 := by
        intro h
        simp [h] at hr
      let s : G := Units.mk0 (r / (u : k)) (div_ne_zero hr0 u.ne_zero)
      have hs : (a : k) = geomReduce p (classPair p u true : R) * (s : k)^2 := by
        change (a : k) = (lowUnit p (classRep p u) : k) * (r / (u : k))^2
        rw [lowUnit_classRep, div_pow, ← mul_div_assoc]
        apply (eq_div_iff (pow_ne_zero 2 u.ne_zero)).2
        linear_combination (u : k) * hr
      obtain ⟨j, hj⟩ := classIndex_exists p hp2 (classPair p u true) a s hs
      exact ⟨⟨true, j⟩, hj⟩

/-- Short low units split into the two square classes. -/
def globalClassEquiv (hp2 : p ≠ 2) (u : G) (hu : quadraticChar k (u : k) = -1) :
    GlobalClassSlots p u ≃ G :=
  Equiv.ofBijective _ (globalClassIndex_bijective p hp2 u hu)

/-- Direct sum, with the counting-measure norm, of the two even root spaces. -/
def globalHighUnitary (hp2 : p ≠ 2) (u : G) (hu : quadraticChar k (u : k) = -1) :
    L2 G ≃ₗᵢ[ℂ] GlobalEvenRoots p u :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (globalClassEquiv p hp2 u hu).symm).trans
    ((LinearIsometryEquiv.piLpCurry ℂ 2 (fun (b : Bool) (_ : ClassSlot p (classPair p u b)) => ℂ)).trans
      (LinearIsometryEquiv.piLpCongrRight 2 (fun b => pairedEvenIsometry (ClassSlot p (classPair p u b)))))

@[simp] theorem globalHighUnitary_apply (hp2 : p ≠ 2) (u : G)
    (hu : quadraticChar k (u : k) = -1) (f : L2 G) (b : Bool) :
    globalHighUnitary p hp2 u hu f b =
      pairedEvenIsometry (ClassSlot p (classPair p u b)) (classPull p (classPair p u b) f) := by
  rfl

local instance globalClassDecidableEq (κ : Rˣ) : DecidableEq (ClassSlot p κ) :=
  Classical.decEq _

/-- The full short high block is unitarily equivalent to the direct sum of the two
normalized Fourier restrictions on the even root spaces. -/
theorem shortHighModel (hp2 : p ≠ 2) (c : Rˣ) (half : R) (hhalf : 2 * half = 1) :
    ∃ u : G, ∃ U : L2 G ≃ₗᵢ[ℂ] GlobalEvenRoots p u,
      ∀ f (b : Bool) (i : ClassSlot p (classPair p u b) × Bool),
        (U (Matrix.toEuclideanLin (shortHighMatrix p hp2 c half) f) b).val i =
          (p : ℂ)⁻¹ * Matrix.toEuclideanLin (classFourier p (classPair p u b) c) (U f b).val i := by
  classical
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' (F := k) (by rwa [ZMod.ringChar_zmod_n])
  refine ⟨u, globalHighUnitary p hp2 u hu, ?_⟩
  intro f b i
  simp only [globalHighUnitary_apply, highClass_intertwines]
  rw [highClassMatrix_pair p hp2 (classPair p u b) c half hhalf]
  exact pairedEven_intertwines _ (classFourier_flip p (classPair p u b) c) _ _ i

end GlobalModel
end FareyGoldbach.ModP2SeesawSupercontraction.Core

open scoped BigOperators
noncomputable section

namespace FareyGoldbach.ModP2SeesawSupercontraction.Arithmetic

/-- The odd unit slots of the short interval for \(N=2p\). -/
abbrev ShortSlot (p : ℕ) := {M : Fin (2 * p) // Odd M.val ∧ M.val ≠ p}

def slotValue {p : ℕ} (M : ShortSlot p) : ℕ := M.val.val

theorem slotValue_odd {p : ℕ} (M : ShortSlot p) : Odd (slotValue M) := M.property.1

theorem slotValue_lt {p : ℕ} (M : ShortSlot p) : slotValue M < 2 * p := M.val.isLt

theorem slotValue_pos {p : ℕ} (M : ShortSlot p) : 0 < slotValue M := by
  obtain ⟨k, hk⟩ := slotValue_odd M
  omega

theorem slotValue_ne {p : ℕ} (M : ShortSlot p) : slotValue M ≠ p := M.property.2

theorem slotValue_injective (p : ℕ) : Function.Injective (@slotValue p) :=
  fun _ _ h => Subtype.ext (Fin.ext h)

private theorem eq_of_dvd_in_first_interval {d n : ℕ}
    (hn : 0 < n) (hlt : n < 2 * d) (hdiv : d ∣ n) : n = d := by
  obtain ⟨k, hk⟩ := hdiv
  have hk0 : k ≠ 0 := by
    intro h
    simp [h] at hk
    omega
  have hlt2 : k < 2 := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left d h
    omega
  have hk1 : k = 1 := by omega
  simpa [hk1] using hk

theorem slotValue_not_dvd {p : ℕ} (M : ShortSlot p) : ¬ p ∣ slotValue M :=
  fun hd => slotValue_ne M (eq_of_dvd_in_first_interval (slotValue_pos M) (slotValue_lt M) hd)

theorem slotValue_cast_ne_zero {p : ℕ} (M : ShortSlot p) :
    (slotValue M : ZMod p) ≠ 0 := by
  intro hz
  exact slotValue_not_dvd M ((ZMod.natCast_eq_zero_iff _ _).mp hz)

/-- The centered slot coordinate appearing in the same-sign Fourier kernel. -/
def balancedRep {p : ℕ} (M : ShortSlot p) : ℤ := ((slotValue M : ℤ) - p) / 2

theorem two_mul_balancedRep {p : ℕ} (hodd : Odd p) (M : ShortSlot p) :
    2 * balancedRep M = (slotValue M : ℤ) - p := by
  have hm := Nat.odd_iff.mp (slotValue_odd M)
  have hp := Nat.odd_iff.mp hodd
  unfold balancedRep
  omega

/-- Balanced nonzero integer representatives of the nonzero residues modulo \(p\). -/
abbrev Balanced (p : ℕ) := {r : ℤ // -(p : ℤ) < 2 * r ∧ 2 * r < (p : ℤ) ∧ r ≠ 0}

def shortBalancedEquiv {p : ℕ} (hodd : Odd p) : ShortSlot p ≃ Balanced p where
  toFun M := ⟨balancedRep M, by
    have he := two_mul_balancedRep hodd M
    have hpos := slotValue_pos M
    have hlt := slotValue_lt M
    have hne := slotValue_ne M
    omega⟩
  invFun r := by
    let n : ℤ := p + 2 * r.val
    have hlo : 0 < n := by dsimp [n]; linarith [r.property.1]
    have hhi : n < (2 * p : ℕ) := by
      push_cast
      dsimp [n]
      linarith [r.property.2.1]
    have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hlo.le
    have hodd' : Odd n.toNat := by
      rw [Nat.odd_iff] at hodd ⊢
      dsimp [n] at hcast
      omega
    have hne : n.toNat ≠ p := by
      have hr := r.property.2.2
      dsimp [n] at hcast
      omega
    exact ⟨⟨n.toNat, by omega⟩, hodd', hne⟩
  left_inv M := by
    apply Subtype.ext
    apply Fin.ext
    change ((p : ℤ) + 2 * balancedRep M).toNat = slotValue M
    rw [two_mul_balancedRep hodd M]
    omega
  right_inv r := by
    apply Subtype.ext
    change ((((p : ℤ) + 2 * r.val).toNat : ℤ) - (p : ℤ)) / 2 = r.val
    have hlo := r.property.1
    rw [Int.toNat_of_nonneg (by omega)]
    omega

theorem shortBalancedEquiv_apply_val {p : ℕ} (hodd : Odd p) (M : ShortSlot p) :
    (shortBalancedEquiv hodd M).val = balancedRep M := rfl

def balancedUnitsEquiv {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    Balanced p ≃ (ZMod p)ˣ where
  toFun r := Units.mk0 (r.val : ZMod p) (by
    intro hz
    have hmin : (0 : ZMod p).valMinAbs = r.val :=
      (ZMod.valMinAbs_spec 0 _).2 ⟨hz.symm, by
        refine ⟨?_, ?_⟩ <;> linarith [r.property.1, r.property.2.1]⟩
    rw [ZMod.valMinAbs_zero] at hmin
    exact r.property.2.2 hmin.symm)
  invFun u := ⟨(u : ZMod p).valMinAbs, by
    have h := ZMod.valMinAbs_mem_Ioc (u : ZMod p)
    have hl := h.1
    have hu := h.2
    rw [Nat.odd_iff] at hodd
    refine ⟨by omega, by omega, ?_⟩
    exact fun hz => Units.ne_zero u ((ZMod.valMinAbs_eq_zero _).1 hz)⟩
  left_inv r := by
    apply Subtype.ext
    change (r.val : ZMod p).valMinAbs = r.val
    exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by
      refine ⟨?_, ?_⟩ <;> linarith [r.property.1, r.property.2.1]⟩
  right_inv u := by
    apply Units.ext
    exact ZMod.coe_valMinAbs (u : ZMod p)

theorem balancedUnitsEquiv_apply_val {p : ℕ} [Fact p.Prime] (hodd : Odd p) (r : Balanced p) :
    ((balancedUnitsEquiv hodd r : (ZMod p)ˣ) : ZMod p) = (r.val : ZMod p) := rfl

theorem balancedUnitsEquiv_symm_val {p : ℕ} [Fact p.Prime] (hodd : Odd p)
    (u : (ZMod p)ˣ) : ((balancedUnitsEquiv hodd).symm u).val =
      (u : ZMod p).valMinAbs := rfl

theorem balancedRep_valMinAbs {p : ℕ} [Fact p.Prime] (hodd : Odd p) (M : ShortSlot p) :
    (balancedRep M : ZMod p).valMinAbs = balancedRep M :=
  congrArg Subtype.val ((balancedUnitsEquiv hodd).left_inv (shortBalancedEquiv hodd M))

theorem two_ne_zero_mod_prime {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hp := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hp' := (Fact.out : p.Prime).two_le
  rw [Nat.odd_iff] at hodd
  omega

/-- Reduction modulo \(p\) is a bijection on the odd short support. -/
def shortResidueEquiv {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    ShortSlot p ≃ (ZMod p)ˣ :=
  ((shortBalancedEquiv hodd).trans (balancedUnitsEquiv hodd)).trans
    (Equiv.mulLeft (Units.mk0 2 (two_ne_zero_mod_prime hodd)))

theorem shortResidueEquiv_val {p : ℕ} [Fact p.Prime] (hodd : Odd p) (M : ShortSlot p) :
    ((shortResidueEquiv hodd M : (ZMod p)ˣ) : ZMod p) = (slotValue M : ZMod p) := by
  change (2 : ZMod p) * (balancedRep M : ZMod p) = (slotValue M : ZMod p)
  have hcast := congrArg (fun z : ℤ => (z : ZMod p)) (two_mul_balancedRep hodd M)
  push_cast at hcast
  simpa only [ZMod.natCast_self, sub_zero] using hcast

theorem card_shortSlot {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    Fintype.card (ShortSlot p) = p - 1 := by
  rw [Fintype.card_congr (shortResidueEquiv hodd), ZMod.card_units_eq_totient,
    Nat.totient_prime (Fact.out : p.Prime)]

theorem sameSignSquare {R : Type*} [CommRing R] (N M L x y u : R)
    (hN : N ^ 2 = 0) (hx : x ^ 2 = M * L) (hu : 2 * x * u = 1)
    (hy : y = x - N * (M + L) * u) :
    (x + y)^2 = (2 * M - N) * (2 * L - N) := by
  rw [hy]
  calc
    _ = 4 * x ^ 2 - (2 * N * (M+L)) * (2 * x * u) + N ^ 2 * ((M+L)*u)^2 := by ring
    _ = 4 * (M*L) - 2 * N * (M+L) + N^2 := by rw [hx, hu, hN]; ring
    _ = _ := by ring

theorem shortShiftedProduct {p : ℕ} (hodd : Odd p) (M L : ShortSlot p) :
    (2 * (slotValue M : ZMod (p^2)) - 2 * (p : ZMod (p^2))) *
      (2 * (slotValue L : ZMod (p^2)) - 2 * (p : ZMod (p^2))) =
    16 * (balancedRep M : ZMod (p^2)) * (balancedRep L : ZMod (p^2)) := by
  have hshift (S : ShortSlot p) :
      2 * (slotValue S : ZMod (p^2)) - 2 * (p : ZMod (p^2)) =
        4 * (balancedRep S : ZMod (p^2)) := by
    have hcast := congrArg (fun z : ℤ => (z : ZMod (p^2))) (two_mul_balancedRep hodd S)
    push_cast at hcast
    linear_combination -2 * hcast
  rw [hshift M, hshift L]
  ring

theorem shortSameSignSquare {p : ℕ} (hodd : Odd p) (M L : ShortSlot p)
    (x y u : ZMod (p^2))
    (hx : x^2 = (slotValue M : ZMod (p^2)) * (slotValue L : ZMod (p^2)))
    (hu : 2*x*u = 1)
    (hy : y = x - (2*(p : ZMod (p^2))) *
      ((slotValue M : ZMod (p^2)) + (slotValue L : ZMod (p^2))) * u) :
    (x+y)^2 = 16 * (balancedRep M : ZMod (p^2)) * (balancedRep L : ZMod (p^2)) := by
  have hpzero : (p : ZMod (p^2)) ^ 2 = 0 := by
    exact_mod_cast ZMod.natCast_self (p^2)
  have hN : (2 * (p : ZMod (p^2))) ^ 2 = 0 := by
    rw [mul_pow, hpzero, mul_zero]
  exact (sameSignSquare _ _ _ _ _ _ hN hx hu hy).trans (shortShiftedProduct hodd M L)

/-- On this odd support the congruence modulo \(p\) selects the one integral antidiagonal. -/
theorem shortSlot_sum_mod_p_iff {p : ℕ} (hodd : Odd p) (M L : ShortSlot p) :
    (slotValue M : ZMod p) + (slotValue L : ZMod p) = 0 ↔ slotValue M + slotValue L = 2 * p := by
  rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  constructor
  · intro hpdiv
    have h2div : 2 ∣ slotValue M + slotValue L := even_iff_two_dvd.mp
      ((slotValue_odd M).add_odd (slotValue_odd L))
    have hdiv := hodd.coprime_two_right.symm.mul_dvd_of_dvd_of_dvd h2div hpdiv
    apply eq_of_dvd_in_first_interval _ _ hdiv
    · have h := slotValue_pos M
      omega
    · have hM := slotValue_lt M
      have hL := slotValue_lt L
      omega
  · intro h
    rw [h]
    exact dvd_mul_left p 2

theorem shortSlot_sum_mod_p2_iff {p : ℕ} (hp : 2 ≤ p) (M L : ShortSlot p) :
    (slotValue M : ZMod (p^2)) + (slotValue L : ZMod (p^2)) = (2 * p : ℕ) ↔
      slotValue M + slotValue L = 2 * p := by
  rw [← Nat.cast_add, ← sub_eq_zero]
  have hcast :
      ((slotValue M + slotValue L : ℕ) : ZMod (p^2)) - (2 * p : ℕ) =
        (((slotValue M : ℤ) + slotValue L - 2 * p : ℤ) : ZMod (p^2)) := by push_cast; ring
  rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro h
    have hp2 : (2 : ℤ) * p ≤ (p : ℤ)^2 := by
      have ht : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
      simpa only [pow_two] using mul_le_mul_of_nonneg_right ht (Int.natCast_nonneg p)
    have hz := Int.eq_zero_of_abs_lt_dvd h (by
      rw [abs_lt]
      have hM : (slotValue M : ℤ) < 2 * (p : ℤ) := by exact_mod_cast slotValue_lt M
      have hL : (slotValue L : ℤ) < 2 * (p : ℤ) := by exact_mod_cast slotValue_lt L
      have hM₀ : (0 : ℤ) < slotValue M := by exact_mod_cast slotValue_pos M
      push_cast
      omega)
    omega
  · intro h
    have hz : (slotValue M : ℤ) + slotValue L - 2 * p = 0 := by omega
    rw [hz]
    exact dvd_zero _

def diagonalSum (p : ℕ) (a b : ShortSlot p → ℂ) : ℂ :=
  ∑ M, ∑ L, if slotValue M + slotValue L = 2 * p then a M * b L else 0

def reflectSlot {p : ℕ} (M : ShortSlot p) : ShortSlot p := by
  have hM := slotValue_lt M
  have hM' := slotValue_pos M
  have hne := slotValue_ne M
  have ho := Nat.odd_iff.mp (slotValue_odd M)
  refine ⟨⟨2 * p - slotValue M, by omega⟩, ?_⟩
  change Odd (2 * p - slotValue M) ∧ 2 * p - slotValue M ≠ p
  exact ⟨Nat.odd_iff.mpr (by omega), by omega⟩

theorem reflectSlot_value {p : ℕ} (M : ShortSlot p) :
    slotValue (reflectSlot M) = 2 * p - slotValue M := rfl

theorem reflectSlot_involutive {p : ℕ} : Function.Involutive (@reflectSlot p) := by
  intro M
  apply slotValue_injective p
  rw [reflectSlot_value, reflectSlot_value]
  have h := slotValue_lt M
  omega

def reflectSlotEquiv (p : ℕ) : ShortSlot p ≃ ShortSlot p :=
  (reflectSlot_involutive (p := p)).toPerm _

theorem diagonalSum_reflected {p : ℕ} (a b : ShortSlot p → ℂ) :
    diagonalSum p a b = ∑ M, a M * b (reflectSlot M) := by
  classical
  unfold diagonalSum
  apply Finset.sum_congr rfl
  intro M _
  have hM := slotValue_lt M
  have he (L : ShortSlot p) : slotValue M + slotValue L = 2 * p ↔ L = reflectSlot M := by
    constructor
    · intro h
      apply slotValue_injective p
      rw [reflectSlot_value]
      omega
    · rintro rfl
      rw [reflectSlot_value]
      omega
  simp only [he]
  simp

theorem reflectedInner_eq_diagonalSum {p : ℕ} (a : ShortSlot p → ℝ) :
    inner ℂ (WithLp.toLp 2 (fun M => (a (reflectSlot M) : ℂ)))
      (WithLp.toLp 2 (fun M => (a M : ℂ))) =
      diagonalSum p (fun M => a M) (fun M => a M) := by
  rw [EuclideanSpace.inner_toLp_toLp, diagonalSum_reflected]
  simp [dotProduct, Pi.star_apply]

def additivePolynomial (p n : ℕ) [NeZero n] (a : ShortSlot p → ℂ) (j : ZMod n) : ℂ :=
  ∑ M, a M * ZMod.stdAddChar (j * (slotValue M : ZMod n))

private theorem additiveKernel {n : ℕ} [NeZero n] (z : ZMod n) :
    (∑ j : ZMod n, ZMod.stdAddChar (j*z)) = if z = 0 then (n : ℂ) else 0 := by
  by_cases h : z = 0 <;>
    simpa only [ZMod.card, h, ite_true, ite_false, Nat.cast_zero] using
      AddChar.sum_mulShift z (ZMod.isPrimitive_stdAddChar n)

theorem finiteAdditiveDetector {p n : ℕ} [NeZero n]
    (a b : ShortSlot p → ℂ) (c : ZMod n)
    (hc : ∀ M L : ShortSlot p,
      (slotValue M : ZMod n) + (slotValue L : ZMod n) = c ↔ slotValue M + slotValue L = 2*p) :
    (∑ j : ZMod n, ZMod.stdAddChar (-(j*c)) *
      additivePolynomial p n a j * additivePolynomial p n b j) / (n : ℂ) =
        diagonalSum p a b := by
  classical
  have hterm (j : ZMod n) (M L : ShortSlot p) :
      ZMod.stdAddChar (-(j*c)) * (a M * ZMod.stdAddChar (j * (slotValue M : ZMod n))) *
          (b L * ZMod.stdAddChar (j * (slotValue L : ZMod n))) =
        (a M * b L) * ZMod.stdAddChar (j * ((slotValue M : ZMod n) + (slotValue L : ZMod n) - c)) := by
    rw [show j * ((slotValue M : ZMod n) + (slotValue L : ZMod n) - c) =
      -(j*c) + j * (slotValue M : ZMod n) + j * (slotValue L : ZMod n) by ring]
    simp only [AddChar.map_add_eq_mul]
    ring
  unfold additivePolynomial diagonalSum
  simp only [Finset.mul_sum, Finset.sum_mul, hterm]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro M _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro L _
  rw [← Finset.sum_div, ← Finset.mul_sum, additiveKernel]
  simp only [sub_eq_zero, hc L M]
  split_ifs with h
  · exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))
  · simp

theorem finiteAdditiveCircle {p : ℕ} [NeZero p] (hodd : Odd p) (a b : ShortSlot p → ℂ) :
    (∑ j : ZMod p, additivePolynomial p p a j * additivePolynomial p p b j) / (p : ℂ) =
      diagonalSum p a b := by
  simpa using finiteAdditiveDetector a b (0 : ZMod p) (shortSlot_sum_mod_p_iff hodd)

theorem finiteAdditiveCircleP2 {p : ℕ} [NeZero p] (hp : 2 ≤ p) (a b : ShortSlot p → ℂ) :
    (∑ j : ZMod (p^2), ZMod.stdAddChar (-(j*((2*p : ℕ) : ZMod (p^2)))) *
        additivePolynomial p (p^2) a j * additivePolynomial p (p^2) b j) / ((p^2 : ℕ) : ℂ) =
      diagonalSum p a b := by
  exact finiteAdditiveDetector (n := p^2) a b _ (shortSlot_sum_mod_p2_iff hp)

def dirichletPolynomial (p : ℕ) (a : ShortSlot p → ℂ) (χ : DirichletCharacter ℂ p) : ℂ :=
  ∑ M, a M * χ (slotValue M : ZMod p)

private theorem dirichletKernel {p : ℕ} [Fact p.Prime] (hodd : Odd p) (M L : ShortSlot p) :
    (∑ χ : DirichletCharacter ℂ p, χ (-1) * χ (slotValue M) * star (χ (slotValue L))) =
      if slotValue M + slotValue L = 2*p then ((p-1 : ℕ) : ℂ) else 0 := by
  classical
  have hunit : IsUnit (slotValue L : ZMod p) := isUnit_iff_ne_zero.mpr (slotValue_cast_ne_zero L)
  have hterm (χ : DirichletCharacter ℂ p) :
      χ (-1) * χ (slotValue M) * star (χ (slotValue L)) =
        χ ((slotValue L : ZMod p)⁻¹) * χ (-(slotValue M : ZMod p)) := by
    rw [MulChar.star_apply', MulChar.inv_apply',
      show -(slotValue M : ZMod p) = (-1) * (slotValue M : ZMod p) by ring, map_mul]
    ring
  simp_rw [hterm]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit, Nat.totient_prime (Fact.out)]
  have he : (slotValue L : ZMod p) = -(slotValue M : ZMod p) ↔
      slotValue M + slotValue L = 2*p := by
    rw [eq_neg_iff_add_eq_zero, add_comm, shortSlot_sum_mod_p_iff hodd]
  simp only [he]

theorem finiteDirichletBilinear {p : ℕ} [Fact p.Prime] (hodd : Odd p)
    (a b : ShortSlot p → ℂ) :
    (∑ χ : DirichletCharacter ℂ p, χ (-1) * dirichletPolynomial p a χ *
        (∑ L, b L * star (χ (slotValue L : ZMod p)))) / ((p-1 : ℕ) : ℂ) =
      diagonalSum p a b := by
  classical
  unfold dirichletPolynomial diagonalSum
  simp only [Finset.mul_sum, Finset.sum_mul]
  have hterm (χ : DirichletCharacter ℂ p) (M L : ShortSlot p) :
      χ (-1) * (a M * χ (slotValue M)) * (b L * star (χ (slotValue L))) =
      (a M * b L) * (χ (-1) * χ (slotValue M) * star (χ (slotValue L))) := by ring
  simp_rw [hterm]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro M _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro L _
  rw [← Finset.sum_div, ← Finset.mul_sum, dirichletKernel hodd L M]
  split_ifs with h
  · have hp : 1 < p := (Fact.out : p.Prime).one_lt
    exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (by omega))
  · simp

theorem finiteDirichletCircle {p : ℕ} [Fact p.Prime] (hodd : Odd p) (a : ShortSlot p → ℝ) :
    (∑ χ : DirichletCharacter ℂ p,
      χ (-1) * (‖dirichletPolynomial p (fun M => (a M : ℂ)) χ‖ ^ 2 : ℝ)) /
        ((p-1 : ℕ) : ℂ) = diagonalSum p (fun M => a M) (fun M => a M) := by
  have hconj (χ : DirichletCharacter ℂ p) :
      star (dirichletPolynomial p (fun M => (a M : ℂ)) χ) =
        ∑ L, (a L : ℂ) * star (χ (slotValue L : ZMod p)) := by
    change (starRingEnd ℂ) (∑ L, (a L : ℂ) * χ (slotValue L : ZMod p)) = _
    simp only [map_sum, map_mul, Complex.star_def, Complex.conj_ofReal]
  have he (χ : DirichletCharacter ℂ p) :
      dirichletPolynomial p (fun M => (a M : ℂ)) χ *
          (∑ L, (a L : ℂ) * star (χ (slotValue L : ZMod p))) =
        (‖dirichletPolynomial p (fun M => (a M : ℂ)) χ‖ ^ 2 : ℝ) := by
    rw [← hconj]
    simpa only [Complex.star_def, Complex.ofReal_pow] using
      Complex.mul_conj' (dirichletPolynomial p (fun M => (a M : ℂ)) χ)
  rw [← finiteDirichletBilinear hodd (fun M => (a M : ℂ)) (fun M => (a M : ℂ))]
  simp_rw [mul_assoc, he]

/-- The circle scalar and signed character scalar are the same short diagonal. -/
theorem finiteCircleDirichletIdentity {p : ℕ} [Fact p.Prime]
    (hodd : Odd p) (a : ShortSlot p → ℝ) :
    (∑ j : ZMod p, additivePolynomial p p (fun M => (a M : ℂ)) j ^ 2) / (p : ℂ) =
      (∑ χ : DirichletCharacter ℂ p,
        χ (-1) * (‖dirichletPolynomial p (fun M => (a M : ℂ)) χ‖ ^ 2 : ℝ)) /
          ((p-1 : ℕ) : ℂ) := by
  have ha : (∑ j : ZMod p, additivePolynomial p p (fun M => (a M : ℂ)) j ^ 2) / (p : ℂ) =
      diagonalSum p (fun M => a M) (fun M => a M) := by
    simpa only [pow_two] using finiteAdditiveCircle hodd (fun M => (a M : ℂ)) (fun M => (a M : ℂ))
  exact ha.trans (finiteDirichletCircle hodd a).symm

def mangoldtA (p : ℕ) : EuclideanSpace ℂ (ShortSlot p) :=
  WithLp.toLp 2 (fun M => (ArithmeticFunction.vonMangoldt (slotValue M) : ℂ))

def mangoldtV (p : ℕ) : EuclideanSpace ℂ (ShortSlot p) :=
  WithLp.toLp 2 (fun M => (ArithmeticFunction.vonMangoldt (slotValue (reflectSlot M)) : ℂ))

theorem vonMangoldtCircleIdentity {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    inner ℂ (mangoldtV p) (mangoldtA p) =
      (∑ j : ZMod p,
        additivePolynomial p p (fun M => (mangoldtA p).ofLp M) j ^ 2) / (p : ℂ) ∧
    inner ℂ (mangoldtV p) (mangoldtA p) =
      (∑ χ : DirichletCharacter ℂ p,
        χ (-1) * (‖dirichletPolynomial p (fun M => (mangoldtA p).ofLp M) χ‖ ^ 2 : ℝ)) /
          ((p-1 : ℕ) : ℂ) := by
  have hinner := reflectedInner_eq_diagonalSum
    (fun M : ShortSlot p => ArithmeticFunction.vonMangoldt (slotValue M))
  change inner ℂ (mangoldtV p) (mangoldtA p) = _ at hinner
  constructor
  · have hc := finiteAdditiveCircle hodd ((mangoldtA p).ofLp) ((mangoldtA p).ofLp)
    rw [hinner]
    simpa only [pow_two, mangoldtA, WithLp.ofLp_toLp] using hc.symm
  · rw [hinner]
    exact (finiteDirichletCircle hodd
      (fun M : ShortSlot p => ArithmeticFunction.vonMangoldt (slotValue M))).symm

private theorem mangoldtA_norm_sq (p : ℕ) :
    ‖mangoldtA p‖^2 = ∑ M : ShortSlot p, (ArithmeticFunction.vonMangoldt (slotValue M))^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ M : ShortSlot p, ‖(ArithmeticFunction.vonMangoldt (slotValue M) : ℂ)‖^2) = _
  simp [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

theorem mangoldtV_norm_eq (p : ℕ) : ‖mangoldtV p‖ = ‖mangoldtA p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, mangoldtA_norm_sq]
  change (∑ M : ShortSlot p, ‖(ArithmeticFunction.vonMangoldt (slotValue (reflectSlot M)) : ℂ)‖^2) = _
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact Equiv.sum_comp (reflectSlotEquiv p) (fun M => (ArithmeticFunction.vonMangoldt (slotValue M))^2)

theorem mangoldtNormProduct_le (p : ℕ) :
    ‖mangoldtV p‖ * ‖mangoldtA p‖ ≤
      (Real.log 4 + 4) * (2 * (p : ℝ)) * Real.log (2 * (p : ℝ)) := by
  classical
  let Λ := ArithmeticFunction.vonMangoldt
  rw [mangoldtV_norm_eq, ← pow_two, mangoldtA_norm_sq]
  calc
    (∑ M : ShortSlot p, (Λ (slotValue M))^2)
        = ∑ n ∈ (Finset.univ : Finset (ShortSlot p)).image slotValue, (Λ n)^2 := by
          exact (Finset.sum_image (f := fun n : ℕ => (Λ n)^2)
            (slotValue_injective p).injOn).symm
    _ ≤ ∑ n ∈ Finset.range (2*p), (Λ n)^2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hn
            exact Finset.mem_range.mpr (slotValue_lt M)
          · intro n _ _
            exact sq_nonneg _
    _ ≤ ∑ n ∈ Finset.range (2*p), Real.log (2 * (p : ℝ)) * Λ n := by
          apply Finset.sum_le_sum
          intro n hn
          by_cases h : n = 0
          · simp [h, Λ]
          · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
            have hnl : (n : ℝ) ≤ 2 * (p : ℝ) := by
              exact_mod_cast (Finset.mem_range.mp hn).le
            rw [pow_two]
            exact mul_le_mul_of_nonneg_right
              (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hnpos hnl))
              ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ Real.log (2 * (p : ℝ)) * ((Real.log 4 + 4) * ((2*p : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left (Chebyshev.sum_range_vonMangoldt_le (2*p))
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using Real.log_natCast_nonneg (2*p)
    _ = _ := by push_cast; ring

/-- The classical Chebyshev estimate supplies the two unchanged slot weights. -/
theorem mangoldtNormProduct_rpow {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 0 < p) :
    ‖mangoldtV p‖ * ‖mangoldtA p‖ ≤
      ((Real.log 4 + 4) * 2 * (2 : ℝ)^ε / ε) * (p : ℝ)^(1 + ε) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  refine (mangoldtNormProduct_le p).trans ?_
  calc
    (Real.log 4 + 4) * (2 * (p : ℝ)) * Real.log (2 * (p : ℝ)) ≤
        (Real.log 4 + 4) * (2 * (p : ℝ)) * ((2 * (p : ℝ))^ε / ε) := by
          apply mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (by positivity) hε)
          positivity
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp'.le,
        add_comm (1 : ℝ) ε, Real.rpow_add_one hp'.ne']
      ring

private theorem thresholdScale {p η δ ε : ℝ} (hp : 0 < p) :
    p ^ (1 + 2 * η) * p ^ (-2 * η - δ + ε) = p ^ (1 - δ + ε) := by
  rw [← Real.rpow_add hp]
  congr 1
  ring

private theorem thresholdError {p η δ ε C : ℝ} (hp : 1 ≤ p)
    (hcap : δ ≤ 1/2 - η) (hC : 0 ≤ C) :
    C * p ^ (1/2 + η + ε) ≤ C * p ^ (1 - δ + ε) :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp (by linarith)) hC

/-- A normalized saving of \(2\eta+\delta\) transfers to counting exponent \(1-\delta\). -/
theorem scalarThresholdForward {p η δ ε α E F R C₁ C₂ : ℝ}
    (hp : 1 ≤ p) (hcap : δ ≤ 1/2 - η) (hα : 0 ≤ α) (hC₂ : 0 ≤ C₂)
    (hcompare : F = α * p ^ (1 + 2 * η) * E + R)
    (hE : |E| ≤ C₁ * p ^ (-2 * η - δ + ε))
    (hR : |R| ≤ C₂ * p ^ (1/2 + η + ε)) :
    |F| ≤ (α * C₁ + C₂) * p ^ (1 - δ + ε) := by
  have hp₀ : 0 < p := by linarith
  have hs : 0 ≤ α * p ^ (1 + 2 * η) := mul_nonneg hα (Real.rpow_nonneg hp₀.le _)
  calc
    |F| = |α * p ^ (1 + 2 * η) * E + R| := by rw [hcompare]
    _ ≤ |α * p ^ (1 + 2 * η) * E| + |R| := abs_add_le ..
    _ ≤ (α * p ^ (1 + 2 * η)) * (C₁ * p ^ (-2 * η - δ + ε)) +
        C₂ * p ^ (1 - δ + ε) := by
          rw [abs_mul, abs_of_nonneg hs]
          exact add_le_add (mul_le_mul_of_nonneg_left hE hs)
            (hR.trans (thresholdError hp hcap hC₂))
    _ = (α * C₁ + C₂) * p ^ (1 - δ + ε) := by
      rw [← thresholdScale hp₀ (η := η)]
      ring

/-- The reverse exponent transfer under the same comparison and precision cap. -/
theorem scalarThresholdReverse {p η δ ε α E F R C₁ C₂ : ℝ}
    (hp : 1 ≤ p) (hcap : δ ≤ 1/2 - η) (hα : 0 < α) (hC₂ : 0 ≤ C₂)
    (hcompare : F = α * p ^ (1 + 2 * η) * E + R)
    (hF : |F| ≤ C₁ * p ^ (1 - δ + ε))
    (hR : |R| ≤ C₂ * p ^ (1/2 + η + ε)) :
    |E| ≤ ((C₁ + C₂) / α) * p ^ (-2 * η - δ + ε) := by
  have hp₀ : 0 < p := by linarith
  have hs : 0 < α * p ^ (1 + 2 * η) := mul_pos hα (Real.rpow_pos_of_pos hp₀ _)
  apply (mul_le_mul_iff_right₀ hs).mp
  calc
    (α * p ^ (1 + 2 * η)) * |E| = |F - R| := by
      rw [hcompare, add_sub_cancel_right, abs_mul, abs_of_nonneg hs.le]
    _ ≤ |F| + |R| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le F (-R)
    _ ≤ (C₁ + C₂) * p ^ (1 - δ + ε) := by
      rw [add_mul]
      exact add_le_add hF (hR.trans (thresholdError hp hcap hC₂))
    _ = (α * p ^ (1 + 2 * η)) * (((C₁ + C₂) / α) * p ^ (-2 * η - δ + ε)) := by
      rw [← thresholdScale hp₀ (η := η)]
      field_simp

def PowerBoundOnOddPrimes (f : ℕ → ℝ) (e : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p, p.Prime → Odd p → |f p| ≤ C * (p : ℝ) ^ e

/-- Uniform finite exponent bookkeeping for a comparison with a positive bounded prefactor. -/
theorem scalarThresholdIff {η δ ε lo hi : ℝ} (hcap : δ ≤ 1/2 - η) (hlo : 0 < lo)
    (α E F R : ℕ → ℝ)
    (hα : ∀ p, p.Prime → Odd p → lo ≤ α p ∧ α p ≤ hi)
    (hcompare : ∀ p, p.Prime → Odd p → F p = α p * (p : ℝ) ^ (1 + 2 * η) * E p + R p)
    (herror : PowerBoundOnOddPrimes R (1/2 + η + ε)) :
    PowerBoundOnOddPrimes E (-2 * η - δ + ε) ↔ PowerBoundOnOddPrimes F (1 - δ + ε) := by
  obtain ⟨C₂, hC₂, hR⟩ := herror
  have hhi : 0 ≤ hi := hlo.le.trans ((hα 3 (by decide) (by decide)).1.trans
    (hα 3 (by decide) (by decide)).2)
  constructor
  · rintro ⟨C₁, hC₁, hE⟩
    refine ⟨hi * C₁ + C₂, by positivity, ?_⟩
    intro p hp hodd
    have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
    have hαp := hα p hp hodd
    have forward := scalarThresholdForward hp' hcap (hlo.le.trans hαp.1) hC₂
      (hcompare p hp hodd) (hE p hp hodd) (hR p hp hodd)
    exact forward.trans (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right hαp.2 hC₁) le_rfl) (by positivity))
  · rintro ⟨C₁, hC₁, hF⟩
    refine ⟨(C₁ + C₂) / lo, by positivity, ?_⟩
    intro p hp hodd
    have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
    have hαp := hα p hp hodd
    have backward := scalarThresholdReverse hp' hcap (hlo.trans_le hαp.1) hC₂
      (hcompare p hp hodd) (hF p hp hodd) (hR p hp hodd)
    exact backward.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (add_nonneg hC₁ hC₂) hlo hαp.1) (by positivity))

/-- The exact finite exponent bookkeeping for the Paper 10 prefactor. -/
theorem paper10ThresholdIff {η δ ε : ℝ} (hcap : δ ≤ 1/2 - η)
    (E F R : ℕ → ℝ)
    (hcompare : ∀ p, p.Prime → Odd p →
      F p = ((p : ℝ) - 2) / ((p : ℝ) - 1) * (2 * (p : ℝ)) ^ (1 + 2 * η) * E p + R p)
    (herror : PowerBoundOnOddPrimes R (1/2 + η + ε)) :
    PowerBoundOnOddPrimes E (-2 * η - δ + ε) ↔ PowerBoundOnOddPrimes F (1 - δ + ε) := by
  let c : ℝ := (2 : ℝ) ^ (1 + 2 * η)
  let α (p : ℕ) : ℝ := ((p : ℝ) - 2) / ((p : ℝ) - 1) * c
  have hc : 0 < c := by dsimp [c]; positivity
  refine scalarThresholdIff (hi := c) hcap (half_pos hc) α E F R ?_ ?_ herror
  · intro p hp hodd
    have hp2 := hp.two_le
    have hp3 : (3 : ℕ) ≤ p := by rw [Nat.odd_iff] at hodd; omega
    have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have hpos : 0 < (p : ℝ) - 1 := by linarith
    have hlow : (1 : ℝ)/2 ≤ ((p : ℝ) - 2) / ((p : ℝ) - 1) :=
      (le_div_iff₀ hpos).2 (by linarith)
    have hhigh : ((p : ℝ) - 2) / ((p : ℝ) - 1) ≤ 1 :=
      (div_le_iff₀ hpos).2 (by linarith)
    dsimp [α]
    constructor
    · have h := mul_le_mul_of_nonneg_right hlow hc.le
      linarith
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hhigh hc.le
  · intro p hp hodd
    rw [hcompare p hp hodd, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg p)]
    dsimp [α, c]
    ring

end FareyGoldbach.ModP2SeesawSupercontraction.Arithmetic

open scoped Matrix.Norms.L2Operator
noncomputable section

namespace FareyGoldbach.ModP2SeesawSupercontraction.Arithmetic

open FareyGoldbach.ModP2SeesawSupercontraction.Core

variable (p : ℕ) [Fact p.Prime]

local notation "R" => ZMod (p ^ 2)
local notation "k" => ZMod p
local notation "G" => (ZMod p)ˣ

/-- The index on the low units supplied by the balanced slot coordinate. -/
def shortIndex (hodd : Odd p) : ShortSlot p ≃ G :=
  (shortBalancedEquiv hodd).trans (balancedUnitsEquiv hodd)

theorem shortIndex_val (hodd : Odd p) (M : ShortSlot p) :
    (shortIndex p hodd M : k) = (balancedRep M : k) := by
  change (balancedUnitsEquiv hodd (shortBalancedEquiv hodd M) : k) = _
  rw [balancedUnitsEquiv_apply_val, shortBalancedEquiv_apply_val]

/-- The same odd slot treated as a unit of the depth-two ring. -/
def arithmeticShortUnit (M : ShortSlot p) : Rˣ :=
  ((ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by decide : 0 < 2)).2
    (slotValue_not_dvd M)).unit

@[simp] theorem arithmeticShortUnit_val (M : ShortSlot p) :
    (arithmeticShortUnit p M : R) = (slotValue M : R) := IsUnit.unit_spec _

/-- The coordinate \(p+2r_M\) agrees with the original integral slot. -/
theorem shortSlot_shortIndex_value (hp2 : p ≠ 2) (hodd : Odd p) (M : ShortSlot p) :
    (shortSlot p hp2 (shortIndex p hodd M) : R) = (slotValue M : R) := by
  rw [shortSlot_value, shortIndex_val, balancedLift, balancedRep_valMinAbs hodd M]
  have hcast := congrArg (fun z : ℤ => (z : R)) (two_mul_balancedRep hodd M)
  push_cast at hcast
  linear_combination hcast

theorem shortSlot_shortIndex (hp2 : p ≠ 2) (hodd : Odd p) (M : ShortSlot p) :
    shortSlot p hp2 (shortIndex p hodd M) = arithmeticShortUnit p M := by
  apply Units.ext
  rw [shortSlot_shortIndex_value p hp2 hodd M, arithmeticShortUnit_val]

/-- Low reduction of the balanced-index parametrization is multiplication by \(2\). -/
def shortLowEquiv (hp2 : p ≠ 2) : G ≃ G :=
  Equiv.mulLeft (Units.mk0 (2 : k) (geom_two_ne_zero p hp2))

theorem lowUnit_shortSlot_eq (hp2 : p ≠ 2) (a : G) :
    lowUnit p (shortSlot p hp2 a) = shortLowEquiv p hp2 a := by
  apply Units.ext
  change geomReduce p (shortSlot p hp2 a : R) = (2 : k) * (a : k)
  rw [shortSlot_value]
  simp only [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_add,
    map_ofNat, reduce_balancedLift]

theorem lowUnit_shortSlot_bijective (hp2 : p ≠ 2) :
    Function.Bijective (fun a : G => lowUnit p (shortSlot p hp2 a)) := by
  have h : (fun a : G => lowUnit p (shortSlot p hp2 a)) = shortLowEquiv p hp2 :=
    funext (lowUnit_shortSlot_eq p hp2)
  rw [h]
  exact (shortLowEquiv p hp2).bijective

theorem shortLow_operatorNorm_le (hp2 : p ≠ 2) (B : Matrix G G ℂ) :
    ‖B.submatrix (fun a => lowUnit p (shortSlot p hp2 a))
      (fun a => lowUnit p (shortSlot p hp2 a))‖ ≤ ‖B‖ := by
  have h : (fun a : G => lowUnit p (shortSlot p hp2 a)) = shortLowEquiv p hp2 :=
    funext (lowUnit_shortSlot_eq p hp2)
  rw [h]
  exact reindex_operatorNorm_le B (shortLowEquiv p hp2)

theorem lowUnit_arithmeticShortUnit (hodd : Odd p) (M : ShortSlot p) :
    lowUnit p (arithmeticShortUnit p M) = shortResidueEquiv hodd M := by
  apply Units.ext
  rw [coe_lowUnit, arithmeticShortUnit_val, map_natCast, shortResidueEquiv_val]

theorem shortRestriction_reindex (hp2 : p ≠ 2) (hodd : Odd p) (B : Matrix Rˣ Rˣ ℂ) :
    B.submatrix (arithmeticShortUnit p) (arithmeticShortUnit p) =
      (B.submatrix (shortSlot p hp2) (shortSlot p hp2)).submatrix
        (shortIndex p hodd) (shortIndex p hodd) := by
  apply Matrix.ext
  intro M L
  simp only [Matrix.submatrix_apply, shortSlot_shortIndex p hp2 hodd]

theorem shortRestriction_operatorNorm_le (hp2 : p ≠ 2) (hodd : Odd p)
    (B : Matrix Rˣ Rˣ ℂ) :
    ‖B.submatrix (arithmeticShortUnit p) (arithmeticShortUnit p)‖ ≤
      ‖B.submatrix (shortSlot p hp2) (shortSlot p hp2)‖ := by
  rw [shortRestriction_reindex p hp2 hodd B]
  exact reindex_operatorNorm_le _ (shortIndex p hodd)

/-- The concrete ambient Weyl compression written in the coordinate basis. -/
def ambientSlotTMatrix (ν : G) : Matrix Rˣ Rˣ ℂ :=
  fun M L => (T p ν (EuclideanSpace.single L 1)).ofLp M

theorem ambientSlotTMatrix_kloosterman (ν : G) (M L : Rˣ) :
    let N := geomDigit p (ν : k)
    ambientSlotTMatrix p ν M L =
      ((p : ℂ)^4)⁻¹ * geomKloosterman p (-1) (-((M : R) * (L : R))) *
        geomKloosterman p (-1) (-((N - (M : R)) * (N - (L : R)))) :=
  concreteT_entry_kloosterman p ν M L

def shortT (hp2 : p ≠ 2) (ν : G) : Matrix G G ℂ :=
  (ambientSlotTMatrix p ν).submatrix (shortSlot p hp2) (shortSlot p hp2)

def integerShortT (ν : G) : Matrix (ShortSlot p) (ShortSlot p) ℂ :=
  (ambientSlotTMatrix p ν).submatrix (arithmeticShortUnit p) (arithmeticShortUnit p)

theorem shortT_reindex_operatorNorm_le (hp2 : p ≠ 2) (hodd : Odd p) (ν : G) :
    ‖integerShortT p ν‖ ≤ ‖shortT p hp2 ν‖ :=
  shortRestriction_operatorNorm_le p hp2 hodd (ambientSlotTMatrix p ν)

end FareyGoldbach.ModP2SeesawSupercontraction.Arithmetic

namespace FareyGoldbach.ModP2SeesawSupercontraction.Operator

open scoped BigOperators Matrix.Norms.L2Operator InnerProductSpace
open Matrix

noncomputable section

/-- The real trace of the square of a Hermitian matrix is its squared entrywise norm. -/
theorem hermitianTraceSq {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ)
    (hH : Hᴴ = H) :
    (Matrix.trace (H * H)).re = ∑ i, ∑ j, ‖H i j‖ ^ 2 := by
  have hij (i j : ι) : H j i = star (H i j) :=
    (congrFun (congrFun hH j) i).symm
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hij i j]
  change (H i j * (starRingEnd ℂ) (H i j)).re = _
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Squared Euclidean operator norm is bounded by squared entrywise norm. -/
theorem matrixOpNormSq_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    ‖A‖ ^ 2 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  let s : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2
  have hs : 0 ≤ s := by positivity
  have hA : ‖A‖ ≤ Real.sqrt s := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).opNorm_le_bound (Real.sqrt_nonneg s)
    intro x
    have hrow (i : ι) : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A x i‖ ^ 2 ≤
        (∑ j, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := by
      change ‖∑ j, A i j * x j‖ ^ 2 ≤ _
      have h1 : ‖∑ j, A i j * x j‖ ≤ ∑ j, ‖A i j‖ * ‖x j‖ := by
        simpa only [norm_mul] using norm_sum_le (Finset.univ : Finset ι) (fun j => A i j * x j)
      calc
        _ ≤ (∑ j, ‖A i j‖ * ‖x j‖) ^ 2 := by gcongr
        _ ≤ _ := by
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hsq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A x‖ ^ 2 ≤
        (Real.sqrt s * ‖x‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt hs]
      calc
        _ ≤ ∑ i, (∑ j, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hrow i
        _ = _ := by rw [Finset.sum_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  calc
    _ ≤ (Real.sqrt s) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt hs

/-- The complex fourth-trace identity underlying the short Fourier norm bound. -/
theorem fourthTraceRe {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) :
    (Matrix.trace ((B * Bᴴ) ^ 2)).re = ∑ s, ∑ t, ‖(B * Bᴴ) s t‖ ^ 2 := by
  rw [pow_two]
  exact hermitianTraceSq _ (by simp)

/-- The operator norm is the counting-measure Euclidean operator norm. -/
theorem fourthTraceNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) :
    ‖B‖ ^ 4 ≤ (Matrix.trace ((B * Bᴴ) ^ 2)).re := by
  rw [fourthTraceRe]
  have h := matrixOpNormSq_le_sum (B * Bᴴ)
  have hB : ‖B * Bᴴ‖ = ‖B‖ * ‖B‖ := by
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] using
      Matrix.l2_opNorm_conjTranspose_mul_self Bᴴ
  rw [hB] at h
  convert h using 1
  ring


section Fourier

variable {n : ℕ} [NeZero n]

private theorem starPhase (x : ZMod n) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  change (starRingEnd ℂ) (ZMod.stdAddChar x) = _
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
    AddChar.map_neg_eq_inv (ZMod.toCircle (N := n)), Circle.coe_inv_eq_conj]

/-- A finite Fourier restriction on the subset of available modular roots. -/
def fourierRestriction (S : Finset (ZMod n)) (a : ZMod n) (c : ℂ) : Matrix S S ℂ :=
  fun s t => c * ZMod.stdAddChar (a * s.val * t.val)

/-- The unnormalized Fourier transform of the indicator of the modular roots. -/
def phaseSum (S : Finset (ZMod n)) (u : ZMod n) : ℂ :=
  ∑ t : S, ZMod.stdAddChar (u * t.val)

/-- Ordered differences, counted with multiplicity. -/
def overlap (S : Finset (ZMod n)) (d : ZMod n) : ℕ :=
  (Finset.univ.filter (fun (st : S × S) => st.1.val - st.2.val = d)).card

/-- The Gram matrix of a Fourier restriction has constant values on differences. -/
theorem fourierRestrictionGram (S : Finset (ZMod n)) (a : ZMod n) (c : ℂ) (s t : S) :
    (fourierRestriction S a c * (fourierRestriction S a c)ᴴ) s t =
      (c * star c) * phaseSum S (a * (s.val - t.val)) := by
  rw [Matrix.mul_apply, phaseSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [fourierRestriction, Matrix.conjTranspose_apply, star_mul, starPhase]
  rw [show a * (s.val - t.val) * u.val = a * s.val * u.val + -(a * t.val * u.val) by
    ring, AddChar.map_add_eq_mul]
  ring

/-- Substituting the Gram matrix and grouping by differences in the fourth trace. -/
theorem fourierFourthTrace (S : Finset (ZMod n)) (a : ZMod n) (c : ℂ) :
    (Matrix.trace ((fourierRestriction S a c * (fourierRestriction S a c)ᴴ) ^ 2)).re =
      ‖c‖ ^ 4 * ∑ d : ZMod n, (overlap S d : ℝ) * ‖phaseSum S (a * d)‖ ^ 2 := by
  simp only [fourthTraceRe, fourierRestrictionGram, norm_mul, norm_star, mul_pow]
  calc
    (∑ s : S, ∑ t : S, (‖c‖ ^ 2 * ‖c‖ ^ 2) *
        ‖phaseSum S (a * (s.val - t.val))‖ ^ 2) =
        ‖c‖ ^ 4 * ∑ st : S × S, ‖phaseSum S (a * (st.1.val - st.2.val))‖ ^ 2 := by
      simp only [← Finset.mul_sum, Fintype.sum_prod_type, ← pow_add]
    _ = _ := by
      congr 1
      let f : S × S → ZMod n := fun st => st.1.val - st.2.val
      let M : ZMod n → ℝ := fun d => ‖phaseSum S (a * d)‖ ^ 2
      have h := Finset.sum_fiberwise' (Finset.univ : Finset (S × S)) f M
      simpa only [Finset.sum_const, nsmul_eq_mul, overlap] using h.symm

/-- Counting-measure Plancherel for the unnormalized indicator transform. -/
theorem finitePlancherel (S : Finset (ZMod n)) :
    ∑ ξ : ZMod n, ‖phaseSum S ξ‖ ^ 2 = (n : ℝ) * S.card := by
  rw [← Complex.ofReal_inj]
  push_cast
  have hnorm (ξ : ZMod n) : (‖phaseSum S ξ‖ ^ 2 : ℂ) =
        phaseSum S ξ * star (phaseSum S ξ) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
    exact (Complex.mul_conj _).symm
  simp only [hnorm]
  have hsum :
      ∑ ξ : ZMod n, phaseSum S ξ * star (phaseSum S ξ) =
      ∑ s : S, ∑ t : S, ∑ ξ : ZMod n, ZMod.stdAddChar (ξ * (t.val - s.val)) := by
    simp only [phaseSum, star_sum, Finset.sum_mul, Finset.mul_sum, starPhase]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro ξ _
    rw [← AddChar.map_add_eq_mul, show ξ * t.val + -(ξ * s.val) = ξ * (t.val - s.val) by ring]
  rw [hsum]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n), ZMod.card]
  have hst (s t : S) : t.val - s.val = 0 ↔ s = t := by
    rw [sub_eq_zero, eq_comm]
    exact Subtype.ext_iff.symm
  simp [hst, mul_comm]


omit [NeZero n] in
/-- Difference multiplicity is the cardinality of the overlap with the translate. -/
theorem overlap_eq_translateCount (S : Finset (ZMod n)) (d : ZMod n) :
    overlap S d = Fintype.card {t : S // t.val + d ∈ S} := by
  classical
  let A := (Finset.univ : Finset (S × S)).filter (fun st => st.1.val - st.2.val = d)
  change A.card = _
  rw [← Fintype.card_coe]
  let e : A ≃ {t : S // t.val + d ∈ S} :=
    { toFun := fun st =>
        ⟨st.val.2, by
          have h := (Finset.mem_filter.mp st.property).2
          rw [add_comm, ← sub_eq_iff_eq_add.mp h]
          exact st.val.1.property⟩
      invFun := fun t =>
        ⟨(⟨t.val.val + d, t.property⟩, t.val), by simp [A]⟩
      left_inv := by
        intro st
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          simpa only [add_comm] using
            (sub_eq_iff_eq_add.mp (Finset.mem_filter.mp st.property).2).symm
        · rfl
      right_inv := by
        intro t
        rfl }
  exact Fintype.card_congr e

omit [NeZero n] in
@[simp]
theorem overlap_zero (S : Finset (ZMod n)) : overlap S 0 = S.card := by
  rw [overlap_eq_translateCount]
  have h : ∀ t : S, t.val + (0 : ZMod n) ∈ S := fun t => by simp
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv h), Fintype.card_coe]

@[simp]
theorem phaseSum_zero (S : Finset (ZMod n)) : phaseSum S 0 = (S.card : ℂ) := by
  simp [phaseSum]

/-- Bound the finite fourth trace using a bound on each nonzero overlap. -/
theorem fourierFourth_le (S : Finset (ZMod n)) (a : (ZMod n)ˣ) (c : ℂ) (D : ℝ)
    (hD : 0 ≤ D) (hover : ∀ d : ZMod n, d ≠ 0 → (overlap S d : ℝ) ≤ D) :
    ‖fourierRestriction S a.val c‖ ^ 4 ≤
      ‖c‖ ^ 4 * ((S.card : ℝ)^3 + D * (n : ℝ) * (S.card : ℝ)) := by
  classical
  have hnorm : ∑ d : ZMod n, ‖phaseSum S (a.val * d)‖ ^ 2 = (n : ℝ) * S.card := by
    rw [← finitePlancherel S]
    exact Fintype.sum_equiv a.mulLeft _ _ (fun d => rfl)
  have hmain :
      ∑ d : ZMod n, (overlap S d : ℝ) * ‖phaseSum S (a.val * d)‖ ^ 2 ≤
        (S.card : ℝ)^3 + D * (n : ℝ) * S.card := by
    calc
      _ ≤ ∑ d : ZMod n, ((if d = 0 then (S.card : ℝ)^3 else 0) +
          D * ‖phaseSum S (a.val * d)‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro d _
        by_cases hd : d = 0
        · subst d
          simp only [overlap_zero, mul_zero, phaseSum_zero, Complex.norm_natCast, ite_true]
          have hnon : 0 ≤ D * ((S.card : ℝ) ^ 2) := by positivity
          linarith only [hnon, (show (S.card : ℝ) * (S.card : ℝ)^2 = (S.card : ℝ)^3 by ring)]
        · rw [ite_eq_right hd, zero_add]
          exact mul_le_mul_of_nonneg_right (hover d hd) (sq_nonneg _)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hnorm]
        simp [mul_assoc]
  exact (fourthTraceNorm _).trans (by
    rw [fourierFourthTrace]
    exact mul_le_mul_of_nonneg_left hmain (by positivity))

end Fourier


/-- Integer short box for the quadratic congruence from Lemma 2.1 of Paper 15. -/
def shortBox (p C₀ : ℕ) (lam : ZMod (p ^ 2)) : Finset (ℤ × ℤ) :=
  let I := Finset.Icc (-(C₀ : ℤ) * p) ((C₀ : ℤ) * p)
  (I.product I).filter fun z =>
    (z.1 : ZMod (p ^ 2)) ^ 2 + lam ^ 2 = lam * (z.2 : ZMod (p ^ 2))

/-- The uniform short-box estimate proved as Lemma 2.1 in Paper 15. -/
def ShortBoxLatticeInput : Prop :=
  ∀ (C₀ : ℕ) (ε : ℝ), 0 < C₀ → 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (p : ℕ), p.Prime → Odd p → ∀ lam : (ZMod (p ^ 2))ˣ,
      ((shortBox p C₀ lam.val).card : ℝ) ≤ C * (p : ℝ) ^ (1 / 2 + ε)

/-- Katz's rank-two estimate on the even multiplicative characters used by the zero block. -/
def KatzTwistedKloostermanInput : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), Odd p →
    letI : NeZero p := ⟨hp.ne_zero⟩
    ∀ (ν : (ZMod p)ˣ) (χ : (ZMod p)ˣ →* ℂˣ), χ (-1) = 1 →
      ‖∑ s : (ZMod p)ˣ, (χ s).val *
        ZMod.stdAddChar (-ν.val * (s.val + (s⁻¹).val))‖ ≤ 2 * Real.sqrt p

/-- A nonzero difference that is a multiple of \(p\) cannot occur among single lifts. -/
theorem overlap_eq_zero_of_singleLift {p : ℕ} [NeZero (p ^ 2)]
    (S : Finset (ZMod (p ^ 2))) (red : ZMod (p ^ 2) →+ ZMod p)
    (hinj : Function.Injective fun t : S => red t.val)
    (d : ZMod (p ^ 2)) (hd : d ≠ 0) (hred : red d = 0) :
    overlap S d = 0 := by
  rw [overlap_eq_translateCount]
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun t => ?_⟩
  have hh : (⟨t.val.val + d, t.property⟩ : S) = t.val := hinj (by simp [hred])
  apply hd
  have heq : t.val.val + d = t.val.val + 0 := by
    simpa only [add_zero] using congrArg Subtype.val hh
  exact add_left_cancel heq

/-- Inject a modular-root overlap into the integer box via the difference of balanced lifts. -/
theorem overlap_le_shortBox {p : ℕ} [NeZero (p ^ 2)]
    (ho : Odd p) (S : Finset (ZMod (p ^ 2))) (κ d : (ZMod (p ^ 2))ˣ)
    (hrep : ∀ s : S, ∃ r : ℤ, -(p : ℤ) ≤ r ∧ r ≤ p ∧
      (r : ZMod (p ^ 2)) = κ.val * s.val ^ 2) :
    overlap S d.val ≤ (shortBox p 4 (κ * d ^ 2).val).card := by
  classical
  let A := {s : S // s.val + d.val ∈ S}
  let r (s : S) := Classical.choose (hrep s)
  have hr (s : S) : -(p : ℤ) ≤ r s ∧ r s ≤ p ∧
      (r s : ZMod (p ^ 2)) = κ.val * s.val ^ 2 :=
    Classical.choose_spec (hrep s)
  let s' (s : A) : S := ⟨s.val.val + d.val, s.property⟩
  let point (s : A) : ℤ × ℤ := (r (s' s) - r s.val, 2 * (r (s' s) + r s.val))
  let lam : ZMod (p ^ 2) := (κ * d ^ 2).val
  have X (s : A) : ((point s).1 : ZMod (p ^ 2)) = 2 * κ.val * d.val * s.val.val + lam := by
    change ((r (s' s) - r s.val : ℤ) : ZMod (p ^ 2)) = _
    push_cast
    rw [(hr (s' s)).2.2, (hr s.val).2.2]
    simp only [s', lam, Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  have inside (s : A) : point s ∈ shortBox p 4 lam := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩, ?_⟩
    · dsimp [point]
      exact ⟨by linarith [(hr (s' s)).1, (hr s.val).2.1],
        by linarith [(hr (s' s)).2.1, (hr s.val).1]⟩
    · dsimp [point]
      exact ⟨by linarith [(hr (s' s)).1, (hr s.val).1],
        by linarith [(hr (s' s)).2.1, (hr s.val).2.1]⟩
    · rw [X]
      change _ = lam * ((2 * (r (s' s) + r s.val) : ℤ) : ZMod (p ^ 2))
      push_cast
      rw [(hr (s' s)).2.2, (hr s.val).2.2]
      simp only [s', lam, Units.val_mul, Units.val_pow_eq_pow_val]
      ring
  have htwo : IsUnit (2 : ZMod (p ^ 2)) := by
    exact (ZMod.isUnit_iff_coprime 2 (p ^ 2)).mpr
      ((show Odd (p ^ 2) from ho.pow).coprime_two_left)
  obtain ⟨u, hu⟩ := (htwo.mul κ.isUnit).mul d.isUnit
  have hinj : Function.Injective point := by
    intro s t he
    have hh := congrArg (fun z : ℤ × ℤ => (z.1 : ZMod (p ^ 2))) he
    rw [X s, X t] at hh
    apply Subtype.ext
    apply Subtype.ext
    apply u.mulLeft.injective
    change u.val * s.val.val = u.val * t.val.val
    rw [hu]
    exact add_right_cancel hh
  rw [overlap_eq_translateCount, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective (fun s : A => (⟨point s, inside s⟩ : shortBox p 4 lam))
    (fun _ _ h => hinj (congrArg Subtype.val h))

/-- Apply the named box premise to the overlaps of a single-lift set of modular roots. -/
theorem overlapBound_of_boxInput (hbox : ShortBoxLatticeInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p : ℕ) (_hp : p.Prime) (_ho : Odd p) [NeZero (p ^ 2)]
        (S : Finset (ZMod (p ^ 2))) (κ : (ZMod (p ^ 2))ˣ),
        (∀ s : S, ∃ r : ℤ, -(p : ℤ) ≤ r ∧ r ≤ p ∧
          (r : ZMod (p ^ 2)) = κ.val * s.val ^ 2) →
        ∀ d : (ZMod (p ^ 2))ˣ, (overlap S d.val : ℝ) ≤ C * (p : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨C, hC, hCbound⟩ := hbox 4 ε (by decide) hε
  refine ⟨C, hC, ?_⟩
  intro p hp ho _ S κ hrep d
  exact (Nat.cast_le.mpr (overlap_le_shortBox ho S κ d hrep)).trans
    (hCbound p hp ho (κ * d ^ 2))



/-- Reduction modulo \(p\) of the unit slot ring. -/
def reduceModP (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (by simp [pow_two]) (ZMod p)

/-- Elements that are nonzero after reduction are units modulo \(p^2\). -/
theorem isUnit_of_reduce_ne_zero {p : ℕ} [NeZero (p ^ 2)] (hp : p.Prime)
    (d : ZMod (p ^ 2)) (hn : reduceModP p d ≠ 0) : IsUnit d := by
  have ndvd : ¬ p ∣ d.val := by
    intro h
    apply hn
    rw [← ZMod.natCast_zmod_val d, map_natCast, ZMod.natCast_eq_zero_iff]
    exact h
  rw [← ZMod.natCast_zmod_val d, ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff (by decide : 0 < 2), Nat.coprime_comm,
    hp.coprime_iff_not_dvd]
  exact ndvd

/-- The named lattice premise bounds every nonzero modular-root overlap. -/
theorem allOverlapBound_of_boxInput (hbox : ShortBoxLatticeInput)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p : ℕ) (_hp : p.Prime) (_ho : Odd p) [NeZero (p ^ 2)]
        (S : Finset (ZMod (p ^ 2))) (κ : (ZMod (p ^ 2))ˣ),
        Function.Injective (fun t : S => reduceModP p t.val) →
        (∀ s : S, ∃ r : ℤ, -(p : ℤ) ≤ r ∧ r ≤ p ∧
          (r : ZMod (p ^ 2)) = κ.val * s.val ^ 2) →
        ∀ d : ZMod (p ^ 2), d ≠ 0 →
          (overlap S d : ℝ) ≤ C * (p : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨C, hC, hCb⟩ := overlapBound_of_boxInput hbox hε
  refine ⟨C, hC, ?_⟩
  intro p hp ho _ S κ hr hrep d hd
  by_cases hz : reduceModP p d = 0
  · simpa only [overlap_eq_zero_of_singleLift S (reduceModP p).toAddMonoidHom hr d hd hz,
      Nat.cast_zero] using
      (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg p) (1 / 2 + ε)))
  · obtain ⟨u, hu⟩ := isUnit_of_reduce_ne_zero hp d hz
    simpa only [hu] using hCb p hp ho S κ hrep u

/-- The fourth power bound after including the factor \(p^{-1}\) of the high-block model. -/
theorem shortHighFourth {p : ℕ} [NeZero (p ^ 2)]
    (S : Finset (ZMod (p ^ 2))) (a : (ZMod (p ^ 2))ˣ) (D : ℝ)
    (hD : 0 ≤ D) (hcard : S.card = p - 1)
    (hover : ∀ d : ZMod (p ^ 2), d ≠ 0 → (overlap S d : ℝ) ≤ D) :
    ‖fourierRestriction S a.val (((p : ℂ)⁻¹) ^ 2)‖ ^ 4 ≤
      (((p - 1 : ℕ) : ℝ)^3 + (p : ℝ)^2 * ((p - 1 : ℕ) : ℝ) * D) / (p : ℝ)^8 := by
  have H := fourierFourth_le S a (((p : ℂ)⁻¹) ^ 2) D hD hover
  rw [hcard, norm_pow, norm_inv, Complex.norm_natCast, Nat.cast_pow] at H
  convert H using 1
  rw [div_eq_mul_inv, ← inv_pow]
  ring


section MultiplicativeSpectrum

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Unnormalized Fourier coefficients for a finite abelian group in additive notation. -/
def groupFourier (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  ∑ x, χ x * f x

/-- Counting-measure convolution. -/
def groupConvolution (k f : G → ℂ) (x : G) : ℂ :=
  ∑ y, k (x - y) * f y

private theorem starChar (χ : AddChar G ℂ) (x : G) : star (χ x) = χ (-x) := by
  exact (AddChar.map_neg_eq_conj χ x).symm

/-- Counting-measure Parseval on a finite abelian group. -/
theorem groupPlancherel (f : G → ℂ) :
    ∑ χ : AddChar G ℂ, ‖groupFourier f χ‖ ^ 2 =
      (Fintype.card G : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  classical
  have nsq (z : ℂ) : (‖z‖ ^ 2 : ℂ) = z * star z := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
    exact (Complex.mul_conj _).symm
  rw [← Complex.ofReal_inj]
  push_cast
  simp only [nsq, groupFourier, star_sum, star_mul, starChar,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    (∑ s : G, ∑ χ : AddChar G ℂ, ∑ t : G, (χ t * f t) * (star (f s) * χ (-s))) =
      ∑ s : G, ∑ t : G, (f t * star (f s)) * ∑ χ : AddChar G ℂ, χ (t - s) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    _ = _ := by
      simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero, mul_ite, mul_zero]
      simp [mul_left_comm, mul_comm]

/-- The finite character transform takes convolution to multiplication. -/
theorem groupFourier_convolution (k f : G → ℂ) (χ : AddChar G ℂ) :
    groupFourier (groupConvolution k f) χ = groupFourier k χ * groupFourier f χ := by
  simp only [groupFourier, groupConvolution, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = ∑ z : G, χ (z + y) * (k (z + y - y) * f y) :=
      (Fintype.sum_equiv (Equiv.addRight y) _ _ fun _ => rfl).symm
    _ = _ := by
      rw [Finset.sum_mul]
      simp only [add_sub_cancel_right, AddChar.map_add_eq_mul]
      apply Finset.sum_congr rfl
      intro z _
      ring

/-- Translation invariance annihilates Fourier coefficients at the excluded characters. -/
theorem groupFourier_zero_of_translate (f : G → ℂ) (a : G) (χ : AddChar G ℂ)
    (hf : ∀ x, f (x + a) = f x) (hχ : χ a ≠ 1) :
    groupFourier f χ = 0 := by
  have hshift : groupFourier f χ = χ a * groupFourier f χ := by
    calc
      _ = ∑ x : G, χ (x + a) * f (x + a) :=
        (Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl).symm
      _ = _ := by
        simp only [hf, AddChar.map_add_eq_mul, groupFourier, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
  have hprod : (χ a - 1) * groupFourier f χ = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hχ)

/-- The norm bound for convolution on vectors invariant under a fixed translation. -/
theorem convolutionNorm_of_characters (k : G → ℂ) (f : EuclideanSpace ℂ G)
    (a : G) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, f (x + a) = f x)
    (hχ : ∀ χ : AddChar G ℂ, χ a = 1 → ‖groupFourier k χ‖ ≤ C) :
    ‖WithLp.toLp 2 (groupConvolution k (fun x => f x))‖ ≤ C * ‖f‖ := by
  let y : EuclideanSpace ℂ G := WithLp.toLp 2 (groupConvolution k (fun x => f x))
  change ‖y‖ ≤ C * ‖f‖
  have hcard : 0 < (Fintype.card G : ℝ) := by
    have : Nonempty G := ⟨0⟩
    exact_mod_cast Fintype.card_pos
  have hs : (Fintype.card G : ℝ) * ‖y‖ ^ 2 ≤
      (Fintype.card G : ℝ) * (C * ‖f‖) ^ 2 := by
    rw [mul_pow C, mul_left_comm, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [y]
    rw [← groupPlancherel, ← groupPlancherel, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro χ _
    rw [groupFourier_convolution]
    by_cases hχa : χ a = 1
    · rw [norm_mul, mul_pow]
      gcongr
      exact hχ _ hχa
    · rw [groupFourier_zero_of_translate (fun x => f x) a χ hf hχa]
      simp
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    ((mul_le_mul_iff_right₀ hcard).mp hs)

end MultiplicativeSpectrum

/-- The unnormalized zero-digit convolution kernel, in additive group notation. -/
def katzKernel {p : ℕ} [NeZero p] (ν : (ZMod p)ˣ) (s : Additive (ZMod p)ˣ) : ℂ :=
  ZMod.stdAddChar (-ν.val * (s.toMul.val + (s.toMul⁻¹).val))

/-- Katz's estimate controls the zero-digit multiplicative convolution on even vectors. -/
theorem katzConvolutionBound (hKatz : KatzTwistedKloostermanInput)
    {p : ℕ} [NeZero p] (hp : p.Prime) (ho : Odd p) (ν : (ZMod p)ˣ)
    (f : EuclideanSpace ℂ (Additive (ZMod p)ˣ))
    (heven : ∀ s, f (s + Additive.ofMul (-1 : (ZMod p)ˣ)) = f s) :
    ‖WithLp.toLp 2 (groupConvolution (katzKernel ν) (fun s => f s))‖ ≤
      (2 * Real.sqrt p) * ‖f‖ := by
  apply convolutionNorm_of_characters _ f (Additive.ofMul (-1 : (ZMod p)ˣ))
    (by positivity) heven
  intro ψ hψ
  let χ : (ZMod p)ˣ →* ℂˣ := ψ.toMonoidHom.toHomUnits
  have hχ : χ (-1) = 1 := Units.ext hψ
  have hsum : groupFourier (katzKernel ν) ψ =
      ∑ s : (ZMod p)ˣ, (χ s).val * ZMod.stdAddChar (-ν.val * (s.val + (s⁻¹).val)) := by
    unfold groupFourier
    let e : Additive (ZMod p)ˣ ≃ (ZMod p)ˣ := ⟨Additive.toMul, Additive.ofMul, fun _ => rfl,
      fun _ => rfl⟩
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hsum]
  exact hKatz p hp ho ν χ hχ

section Growth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Extract a fourth root after applying the difference bound and add the zero block. -/
theorem shortOperatorBound (Tₕ T₀ : H →L[ℂ] H) {p ε C D : ℝ}
    (hp : 1 ≤ p) (hε : 0 < ε) (hC : 0 ≤ C)
    (hd : D ≤ C * p ^ (1 / 2 + 4 * ε))
    (hhi : ‖Tₕ‖ ^ 4 ≤ (1 + D) / p ^ 5)
    (hz : ‖T₀‖ ≤ 2 * p ^ (-(3 / 2) : ℝ)) :
    ‖Tₕ + T₀‖ ≤ ((1 + C) ^ (1 / 4 : ℝ) + 2) * p ^ (-(9 / 8) + ε) := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hpp : 0 < p ^ (5 : ℕ) := by positivity
  have hadd : 1 ≤ p ^ (1 / 2 + 4 * ε : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hp (show (0 : ℝ) ≤ 1 / 2 + 4 * ε by positivity)
  have hfour : ‖Tₕ‖ ^ 4 ≤ (1 + C) * p ^ (-(9 / 2) + 4 * ε) := by
    calc
      _ ≤ (1 + D) / p ^ 5 := hhi
      _ ≤ ((1 + C) * p ^ (1 / 2 + 4 * ε : ℝ)) / p ^ 5 := by
        apply (div_le_div_iff_of_pos_right hpp).mpr
        nlinarith [hd, hadd]
      _ = _ := by
        rw [← Real.rpow_natCast p 5, mul_div_assoc, ← Real.rpow_sub hp']
        congr 2
        ring
  have hroot := Real.rpow_le_rpow (show 0 ≤ ‖Tₕ‖ ^ (4 : ℕ) by positivity) hfour
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hhigh : ‖Tₕ‖ ≤ (1 + C) ^ (1 / 4 : ℝ) * p ^ (-(9 / 8) + ε) := by
    rw [← Real.rpow_natCast ‖Tₕ‖ 4, ← Real.rpow_mul (norm_nonneg _),
      Real.mul_rpow (by positivity : 0 ≤ 1 + C) (by positivity : 0 ≤ p ^ (-(9 / 2) + 4 * ε)),
      ← Real.rpow_mul hp'.le] at hroot
    norm_num at hroot
    convert hroot using 3
    ring
  calc
    _ ≤ ‖Tₕ‖ + ‖T₀‖ := norm_add_le _ _
    _ ≤ (1 + C) ^ (1 / 4 : ℝ) * p ^ (-(9 / 8) + ε) + 2 * p ^ (-(9 / 8) + ε) := by
      refine add_le_add hhigh (hz.trans ?_)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp (by linarith)) (by norm_num)
    _ = _ := (add_mul _ _ _).symm

/-- The weight norm budget incurs \(p\log p\), with the log allocated half the exponent slack. -/
theorem weylDecay (T : H →L[ℂ] H) (v a : H) {p ε C A : ℝ}
    (hp : 1 ≤ p) (hε : 0 < ε) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hT : ‖T‖ ≤ C * p ^ (-(9 / 8) + ε / 2))
    (hweights : ‖v‖ * ‖a‖ ≤ A * p * Real.log p) :
    ‖⟪v, T a⟫_ℂ‖ ≤ (C * A / (ε / 2)) * p ^ (-(1 / 8) + ε) := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hlog := Real.log_le_rpow_div hp'.le (show 0 < ε / 2 by positivity)
  calc
    _ ≤ ‖v‖ * ‖T a‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖T‖ * ‖a‖) := by gcongr; exact T.le_opNorm a
    _ = ‖T‖ * (‖v‖ * ‖a‖) := by ring
    _ ≤ (C * p ^ (-(9 / 8) + ε / 2)) * (A * p * Real.log p) := by gcongr
    _ ≤ (C * p ^ (-(9 / 8) + ε / 2)) * (A * p * (p ^ (ε / 2) / (ε / 2))) := by
      gcongr
    _ = (C * A / (ε / 2)) * (p ^ (-(9 / 8) + ε / 2) * p ^ (1 : ℝ) * p ^ (ε / 2)) := by
      rw [Real.rpow_one]
      ring
    _ = _ := by
      rw [← Real.rpow_add hp', ← Real.rpow_add hp']
      congr 2
      ring

variable [CompleteSpace H]

/-- A rank-deficient error term has a kernel that tests the recovery budget. -/
theorem shortInverseBudget (D E L R T : H →L[ℂ] H) (B : ℂ) (ε : ℝ)
    (hD : Module.finrank ℂ (LinearMap.range D.toLinearMap) < Module.finrank ℂ H)
    (hE : ‖E‖ ≤ ε)
    (hModel : ContinuousLinearMap.id ℂ H - D = B • L.adjoint.comp (T.comp R) + E) :
    1 - ε ≤ ‖B‖ * ‖L‖ * ‖R‖ * ‖T‖ := by
  have hker : ∃ x : H, x ≠ 0 ∧ D x = 0 := by
    by_contra hn
    push Not at hn
    have hinj : Function.Injective D.toLinearMap := by
      intro x y hxy
      apply sub_eq_zero.mp
      by_contra hneq
      have hzero : D (x - y) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact hxy
      exact hn (x - y) hneq hzero
    rw [LinearMap.finrank_range_of_inj hinj] at hD
    exact lt_irrefl _ hD
  obtain ⟨x, hx, hDx⟩ := hker
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hEq : x = B • L.adjoint (T (R x)) + E x := by
    have h := congrArg (fun f : H →L[ℂ] H => f x) hModel
    simpa [hDx] using h
  have hLE : ‖L.adjoint (T (R x))‖ ≤ ‖L‖ * (‖T‖ * (‖R‖ * ‖x‖)) := by
    calc
      _ ≤ ‖L.adjoint‖ * ‖T (R x)‖ := L.adjoint.le_opNorm _
      _ ≤ ‖L‖ * (‖T‖ * (‖R‖ * ‖x‖)) := by
        rw [LinearIsometryEquiv.norm_map]
        gcongr
        exact (T.le_opNorm _).trans (by gcongr; exact R.le_opNorm _)
  have hUpper : ‖x‖ ≤ (‖B‖ * ‖L‖ * ‖R‖ * ‖T‖ + ε) * ‖x‖ := by
    conv_lhs => rw [hEq]
    calc
      _ ≤ ‖B • L.adjoint (T (R x))‖ + ‖E x‖ := norm_add_le _ _
      _ ≤ ‖B‖ * (‖L‖ * (‖T‖ * (‖R‖ * ‖x‖))) + ε * ‖x‖ := by
        rw [norm_smul]
        exact add_le_add (mul_le_mul_of_nonneg_left hLE (norm_nonneg _))
          ((E.le_opNorm x).trans (mul_le_mul_of_nonneg_right hE hxp.le))
      _ = _ := by ring
  have hCancel : 1 ≤ ‖B‖ * ‖L‖ * ‖R‖ * ‖T‖ + ε := by
    apply (mul_le_mul_iff_right₀ hxp).mp
    simpa only [one_mul, mul_one, mul_comm ‖x‖] using hUpper
  linarith

/-- The short-space recovery budget after substituting the improved operator norm. -/
theorem improvedInverseCost (D E L R T : H →L[ℂ] H) (B : ℂ) (ε₀ p ε C : ℝ)
    (hp : 0 < p) (hC : 0 < C)
    (hD : Module.finrank ℂ (LinearMap.range D.toLinearMap) < Module.finrank ℂ H)
    (hE : ‖E‖ ≤ ε₀) (hT : ‖T‖ ≤ C * p ^ (-(9 / 8) + ε))
    (hModel : ContinuousLinearMap.id ℂ H - D = B • L.adjoint.comp (T.comp R) + E) :
    ((1 - ε₀) / C) * p ^ (9 / 8 - ε) ≤ ‖B‖ * ‖L‖ * ‖R‖ := by
  have h0 := shortInverseBudget D E L R T B ε₀ hD hE hModel
  have h1 : 1 - ε₀ ≤ (‖B‖ * ‖L‖ * ‖R‖) * (C * p ^ (-(9 / 8) + ε)) :=
    h0.trans (by gcongr)
  have hpositive : 0 < C * p ^ (-(9 / 8) + ε) := by positivity
  convert (div_le_iff₀ hpositive).mpr h1 using 1
  rw [show (-(9 / 8) + ε : ℝ) = -(9 / 8 - ε) by ring, Real.rpow_neg hp.le]
  field_simp

end Growth


/-- The exact fourth-trace bound in a form convenient for exponent extraction. -/
theorem shortHighFourthSimple {p : ℕ} [NeZero (p ^ 2)] (hp : 0 < p)
    (S : Finset (ZMod (p ^ 2))) (a : (ZMod (p ^ 2))ˣ) (D : ℝ)
    (hD : 0 ≤ D) (hcard : S.card = p - 1)
    (hover : ∀ d : ZMod (p ^ 2), d ≠ 0 → (overlap S d : ℝ) ≤ D) :
    ‖fourierRestriction S a.val (((p : ℂ)⁻¹) ^ 2)‖ ^ 4 ≤ (1 + D) / (p : ℝ)^5 := by
  have hcardLe : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  calc
    _ ≤ _ := shortHighFourth S a D hD hcard hover
    _ ≤ ((p : ℝ)^3 + (p : ℝ)^2 * (p : ℝ) * D) / (p : ℝ)^8 := by
      gcongr
    _ = _ := by
      field_simp

/-- The norm of each modeled high matrix from the sole short-box premise. -/
theorem shortHighNorm_of_boxInput (hbox : ShortBoxLatticeInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) (_hp : p.Prime) (_ho : Odd p) [NeZero (p ^ 2)]
        (S : Finset (ZMod (p ^ 2))) (κ a : (ZMod (p ^ 2))ˣ),
        S.card = p - 1 →
        Function.Injective (fun t : S => reduceModP p t.val) →
        (∀ s : S, ∃ r : ℤ, -(p : ℤ) ≤ r ∧ r ≤ p ∧
          (r : ZMod (p ^ 2)) = κ.val * s.val ^ 2) →
        ‖fourierRestriction S a.val (((p : ℂ)⁻¹) ^ 2)‖ ≤ C * (p : ℝ) ^ (-(9 / 8) + ε) := by
  obtain ⟨B, hB, hBound⟩ := allOverlapBound_of_boxInput hbox
    (show 0 < 4 * ε by positivity)
  refine ⟨(1 + B) ^ (1 / 4 : ℝ) + 2, by positivity, ?_⟩
  intro p hp ho _ S κ a hc hr hrep
  let D := B * (p : ℝ) ^ (1 / 2 + 4 * ε)
  let T := Matrix.toEuclideanCLM (n := S) (𝕜 := ℂ)
    (fourierRestriction S a.val (((p : ℂ)⁻¹) ^ 2))
  have hT : ‖T‖ = ‖fourierRestriction S a.val (((p : ℂ)⁻¹) ^ 2)‖ :=
    Matrix.l2_opNorm_toEuclideanCLM _
  have hf : ‖T‖ ^ 4 ≤ (1 + D) / (p : ℝ) ^ 5 := by
    rw [hT]
    exact shortHighFourthSimple hp.pos S a D (by positivity) hc (hBound p hp ho S κ hr hrep)
  have hp₁ : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hzero : ‖(0 : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S)‖ ≤
      2 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by simp; positivity
  simpa only [add_zero, hT] using shortOperatorBound T 0 hp₁ hε hB (le_refl D) hf hzero

/-- Katz's bound with both factors of \(p^{-1}\) involved in the short zero-digit block. -/
theorem shortKatzConvolutionBound (hKatz : KatzTwistedKloostermanInput)
    {p : ℕ} [NeZero p] (hp : p.Prime) (ho : Odd p) (ν : (ZMod p)ˣ)
    (f : EuclideanSpace ℂ (Additive (ZMod p)ˣ))
    (heven : ∀ s, f (s + Additive.ofMul (-1 : (ZMod p)ˣ)) = f s) :
    ‖((p : ℂ)⁻¹)^2 • WithLp.toLp 2 (groupConvolution (katzKernel ν) (fun s => f s))‖ ≤
      (2 * (p : ℝ) ^ (-(3 / 2) : ℝ)) * ‖f‖ := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  rw [norm_smul, norm_pow, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (p : ℝ)⁻¹ ^ 2 * ((2 * Real.sqrt p) * ‖f‖) :=
      mul_le_mul_of_nonneg_left (katzConvolutionBound hKatz hp ho ν f heven) (by positivity)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast p 2, ← Real.rpow_neg hp'.le]
      calc
        _ = 2 * ((p : ℝ) ^ (-(2 : ℝ)) * (p : ℝ) ^ (1 / 2 : ℝ)) * ‖f‖ := by ring_nf
        _ = _ := by
          rw [← Real.rpow_add hp']
          norm_num


section ZeroDigit

variable (p : ℕ) [Fact p.Prime]

local notation "U" => (ZMod p)ˣ
local notation "U+" => Additive U
local notation "eₚ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)

/-- The exact mod-\(p\) opposite-sign root kernel, with its two short factors of \(p^{-1}\). -/
def shortZeroRootKernel (ν a b : U) : ℂ :=
  ((p : ℂ)⁻¹)^2 * ∑ r : U,
    if r.val ^ 2 = a.val * b.val then eₚ (-ν.val * (a.val + b.val) / r.val) else 0

/-- The short zero block in coordinates indexed by low units. -/
def shortZeroRootCLM (ν : U) : EuclideanSpace ℂ U →L[ℂ] EuclideanSpace ℂ U :=
  Matrix.toEuclideanCLM (n := U) (𝕜 := ℂ) (fun a b => shortZeroRootKernel p ν a b)

private theorem shortZero_apply (ν : U) (f : EuclideanSpace ℂ U) (a : U) :
    shortZeroRootCLM p ν f a = ((p : ℂ)⁻¹)^2 * ∑ r : U,
      eₚ (-ν.val * (a.val + (r ^ 2 / a).val) / r.val) * f (r ^ 2 / a) := by
  classical
  have uniq (r b : U) : r.val ^ 2 = a.val * b.val ↔ b = r ^ 2 / a := by
    change (↑(r ^ 2 : U) : ZMod p) = (↑(a * b : U) : ZMod p) ↔ _
    rw [Units.val_inj, eq_div_iff_mul_eq'']
    exact eq_comm
  change (∑ b : U, shortZeroRootKernel p ν a b * f b) = _
  simp only [shortZeroRootKernel, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul, ite_mul, zero_mul, uniq]
  rw [Finset.sum_comm]
  simp

private def squarePull (a₀ : U) (f : EuclideanSpace ℂ U) : EuclideanSpace ℂ U+ :=
  WithLp.toLp 2 (fun s : U+ => f (a₀ * s.toMul ^ 2))

private theorem squarePull_even (a₀ : U) (f : EuclideanSpace ℂ U) (s : U+) :
    squarePull p a₀ f (s + Additive.ofMul (-1 : U)) = squarePull p a₀ f s := by
  change f (a₀ * (s.toMul * (-1)) ^ 2) = f (a₀ * s.toMul ^ 2)
  rw [mul_pow, neg_one_sq, mul_one]

private theorem zeroRoot_col (a₀ s t : U) :
    (a₀ * s * t) ^ 2 / (a₀ * s ^ 2) = a₀ * t ^ 2 := by
  apply (div_eq_iff_eq_mul').mpr
  simp [pow_two, mul_comm, mul_left_comm]

private theorem zeroRoot_phase (ν a₀ s t : U) :
    -ν.val * ((a₀ * s ^ 2).val + (a₀ * t ^ 2).val) / (a₀ * s * t).val =
      -ν.val * ((s / t).val + ((s / t)⁻¹).val) := by
  simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val, inv_div]
  field_simp [a₀.ne_zero, s.ne_zero, t.ne_zero]

private def unwrap : U+ ≃ U := ⟨Additive.toMul, Additive.ofMul, fun _ => rfl, fun _ => rfl⟩

set_option maxHeartbeats 1200000 in
private theorem squarePull_convolution (ν a₀ : U) (f : EuclideanSpace ℂ U) :
    squarePull p a₀ (shortZeroRootCLM p ν f) =
      ((p : ℂ)⁻¹)^2 • WithLp.toLp 2
        (groupConvolution (katzKernel ν) (fun t => squarePull p a₀ f t)) := by
  apply PiLp.ext
  intro s
  change shortZeroRootCLM p ν f (a₀ * s.toMul ^ 2) = _
  rw [shortZero_apply]
  let g : U → ℂ := fun r =>
    eₚ (-ν.val * ((a₀ * s.toMul ^ 2).val + (r^2 / (a₀ * s.toMul ^ 2)).val) / r.val) *
      f (r^2 / (a₀ * s.toMul ^ 2))
  let eqv : U+ ≃ U := (unwrap p).trans (Equiv.mulLeft (a₀ * s.toMul))
  have hsum : (∑ r : U, g r) = ∑ t : U+, katzKernel ν (s - t) * squarePull p a₀ f t := by
    rw [← Equiv.sum_comp eqv g]
    apply Finset.sum_congr rfl
    intro t _
    change g (a₀ * s.toMul * t.toMul) =
      eₚ (-ν.val * ((s.toMul / t.toMul).val + ((s.toMul / t.toMul)⁻¹).val)) *
      f (a₀ * t.toMul ^ 2)
    dsimp only [g]
    rw [zeroRoot_col, zeroRoot_phase]
  exact congrArg (((p : ℂ)⁻¹)^2 * ·) hsum

private theorem squarePull_mass (f : EuclideanSpace ℂ U) :
    (∑ a₀ : U, ‖squarePull p a₀ f‖ ^ 2) = (Fintype.card U : ℝ) * ‖f‖ ^ 2 := by
  simp_rw [PiLp.norm_sq_eq_of_L2]
  change (∑ a₀ : U, ∑ s : U+, ‖f (a₀ * s.toMul ^ 2)‖ ^ 2) =
    (Fintype.card U : ℝ) * ∑ a₀ : U, ‖f a₀‖ ^ 2
  rw [Finset.sum_comm]
  have perm (s : U+) : (∑ a₀ : U, ‖f (a₀ * s.toMul ^ 2)‖ ^ 2) =
      ∑ a₀ : U, ‖f a₀‖ ^ 2 :=
    Equiv.sum_comp (Equiv.mulRight (s.toMul ^ 2)) (fun a₀ => ‖f a₀‖ ^ 2)
  simp only [perm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fintype.card_congr (unwrap p)]

/-- The actual short zero-root matrix has the bound \(2p^{-3/2}\) under Katz's premise. -/
theorem shortZeroRootCLM_Katz (hk : KatzTwistedKloostermanInput) (ho : Odd p) (ν : U) :
    ‖shortZeroRootCLM p ν‖ ≤ 2 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
  have hC : 0 ≤ 2 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by positivity
  apply (shortZeroRootCLM p ν).opNorm_le_bound hC
  intro f
  have hm (a₀ : U) : ‖squarePull p a₀ (shortZeroRootCLM p ν f)‖ ≤
      (2 * (p : ℝ) ^ (-(3 / 2) : ℝ)) * ‖squarePull p a₀ f‖ := by
    rw [squarePull_convolution]
    exact shortKatzConvolutionBound hk Fact.out ho ν _ (squarePull_even p a₀ f)
  have hs (a₀ : U) : ‖squarePull p a₀ (shortZeroRootCLM p ν f)‖ ^ 2 ≤
      (2 * (p : ℝ) ^ (-(3 / 2) : ℝ))^2 * ‖squarePull p a₀ f‖ ^ 2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr (hm a₀)
  have hmain := Finset.sum_le_sum (fun (a₀ : U) (_ : a₀ ∈ Finset.univ) => hs a₀)
  rw [← Finset.mul_sum, squarePull_mass, squarePull_mass] at hmain
  have hcard : 0 < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsq : ‖shortZeroRootCLM p ν f‖ ^ 2 ≤ ((2 * (p : ℝ) ^ (-(3 / 2) : ℝ)) * ‖f‖)^2 := by
    apply (mul_le_mul_iff_right₀ hcard).mp
    apply hmain.trans_eq
    rw [mul_pow]
    ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq

end ZeroDigit

/-- Componentwise estimates can be transported through an isometric finite Hilbert-space model. -/
theorem opNorm_of_componentBounds {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    (T : H →L[ℂ] H) (U : H →ₗᵢ[ℂ] PiLp 2 E) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x i, ‖U (T x) i‖ ≤ C * ‖U x i‖) : ‖T‖ ≤ C := by
  apply T.opNorm_le_bound hC
  intro x
  rw [← U.norm_map (T x), ← U.norm_map x]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (h x i)

end
end FareyGoldbach.ModP2SeesawSupercontraction.Operator

open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section

namespace FareyGoldbach.ModP2SeesawSupercontraction.Core

section ZeroRootBridge
variable (p : ℕ) [Fact p.Prime]

local notation "R" => ZMod (p ^ 2)
local notation "k" => ZMod p

/-- Reduction gives an exact bijection for sums over unit roots of a fixed square. -/
theorem rootSum_reduce (hp2 : p ≠ 2) (D : R) (phase : kˣ → ℂ) :
    (∑ x : Rˣ, if (x : R)^2 = D then phase (lowUnit p x) else 0) =
      ∑ r : kˣ, if (r : k)^2 = geomReduce p D then phase r else 0 := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_nbij' (lowUnit p) (fun r => if hr : (r : k)^2 = geomReduce p D then
    Classical.choose (henselUnitRoot p hp2 r D hr) else 1)
  · intro x hx
    have h := (Finset.mem_filter.mp hx).2
    have hr := congrArg (geomReduce p) h
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, map_pow, coe_lowUnit] using hr
  · intro r hr
    have h := (Finset.mem_filter.mp hr).2
    rw [dite_eq_left h]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Classical.choose_spec (henselUnitRoot p hp2 r D h)).1.2⟩
  · intro x hx
    have h := (Finset.mem_filter.mp hx).2
    have hr : (lowUnit p x : k)^2 = geomReduce p D := by
      simpa only [map_pow, coe_lowUnit] using congrArg (geomReduce p) h
    rw [dite_eq_left hr]
    exact ((Classical.choose_spec (henselUnitRoot p hp2 (lowUnit p x) D hr)).2 x ⟨rfl, h⟩).symm
  · intro r hr
    have h := (Finset.mem_filter.mp hr).2
    rw [dite_eq_left h]
    exact (Classical.choose_spec (henselUnitRoot p hp2 r D h)).1.1
  · intro x _
    rfl

/-- The opposite-sign stationary sum equals the zero-digit kernel on the low slots. -/
theorem zeroRootPhase_eq_lowKernel (hp2 : p ≠ 2) (ν : kˣ) (M L : Rˣ) :
    (((p : ℂ)^2)⁻¹ * ∑ x : Rˣ, if (x : R)^2 = (M : R)*(L : R) then
      ZMod.stdAddChar (-(ν.val * (geomReduce p (M : R) + geomReduce p (L : R)) /
        geomReduce p (x : R))) else 0) =
      Operator.shortZeroRootKernel p ν (lowUnit p M) (lowUnit p L) := by
  have h := rootSum_reduce p hp2 ((M : R)*(L : R))
    (fun r => ZMod.stdAddChar (-ν.val * (geomReduce p (M : R) + geomReduce p (L : R)) / r.val))
  simp only [map_mul, neg_div, neg_mul, coe_lowUnit] at h
  rw [Operator.shortZeroRootKernel,
    show (((p : ℂ)⁻¹)^2) = (((p : ℂ)^2)⁻¹) by exact inv_pow _ _]
  simpa only [coe_lowUnit, neg_div, neg_mul] using congrArg ((((p : ℂ)^2)⁻¹) * ·) h

end ZeroRootBridge
end FareyGoldbach.ModP2SeesawSupercontraction.Core

open scoped BigOperators
noncomputable section

namespace FareyGoldbach.ModP2SeesawSupercontraction.Shear

open FareyGoldbach.ModP2SeesawSupercontraction.Core

variable (p : ℕ) [Fact p.Prime]

local notation "R" => ZMod (p ^ 2)
local notation "k" => ZMod p
local notation "e" => (ZMod.stdAddChar : AddChar R ℂ)

private theorem shearSumR (a : R) :
    ∑ u : R, e (u * a) = if a = 0 then (p : ℂ)^2 else 0 := by
  by_cases h : a = 0
  · simp [h, ZMod.card]
  · simpa [h, ZMod.card] using AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar (p^2))

private theorem phaseFixedLow (a : R) (t : k) :
    (∑ u : R, if geomReduce p u = t then e (a*u) else 0) =
      e (a * geomLift p t) * (if geomReduce p a = 0 then (p : ℂ) else 0) := by
  classical
  let f (u : R) : ℂ := if geomReduce p u = t then e (a*u) else 0
  change (∑ u : R, f u) = _
  have hterm (r d : k) : f ((geomDigits p) (r,d)) =
      if r = t then e (a * geomLift p r) * e (geomDigit p (d * geomReduce p a)) else 0 := by
    change (if geomReduce p (geomLift p r + geomDigit p d) = t
      then e (a*(geomLift p r + geomDigit p d)) else 0) = _
    rw [map_add, geom_reduce_lift, geom_reduce_digit, add_zero, mul_add, geom_digit_mul,
      AddChar.map_add_eq_mul, mul_comm (geomReduce p a) d]
  calc
    (∑ u : R, f u) = ∑ q : k × k, f ((geomDigits p) q) :=
      (Equiv.sum_comp (geomDigits p) f).symm
    _ = ∑ r : k, if r = t then e (a * geomLift p r) *
          (∑ d : k, e (geomDigit p (d * geomReduce p a))) else 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro r _
      simp only [hterm]
      split_ifs <;> simp [Finset.mul_sum, *]
    _ = _ := by simp [geom_digit_char_sum]

def planeNumerator (s : k) (a b : R) : ℂ :=
  ∑ u : R, ∑ v : R, e (a*u + b*v - geomDigit p s*u*v)

private theorem planeNumerator_reduce (s : k) (a b : R) :
    planeNumerator p s a b =
      (p : ℂ)^2 * ∑ u : R,
        if b = geomDigit p (s * geomReduce p u) then e (a*u) else 0 := by
  unfold planeNumerator
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have he (v : R) : a*u + b*v - geomDigit p s*u*v =
      a*u + v*(b - geomDigit p (s * geomReduce p u)) := by
    rw [mul_comm s (geomReduce p u), ← geom_digit_mul]
    ring
  simp_rw [he, AddChar.map_add_eq_mul]
  rw [← Finset.mul_sum, shearSumR]
  simp only [sub_eq_zero]
  split_ifs <;> ring

private theorem planeNumerator_rightDigit (s : k) (hs : s ≠ 0) (a : R) (b : k) :
    planeNumerator p s a (geomDigit p b) =
      (p : ℂ)^2 * (e (a * geomLift p (b / s)) *
        (if geomReduce p a = 0 then (p : ℂ) else 0)) := by
  rw [planeNumerator_reduce, ← phaseFixedLow]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  have h : geomDigit p b = geomDigit p (s * geomReduce p u) ↔
      geomReduce p u = b / s := by
    rw [(geom_digit_injective p).eq_iff, eq_div_iff hs]
    rw [mul_comm, eq_comm]
  simp only [h]

theorem planeNumerator_high (s : k) (hs : s ≠ 0) (a b : k) :
    planeNumerator p s (geomDigit p a) (geomDigit p b) =
      (p : ℂ)^3 * e (geomDigit p (a*b/s)) := by
  rw [planeNumerator_rightDigit p s hs]
  simp only [geom_reduce_digit, ite_true]
  rw [mul_comm (geomDigit p a), geom_digit_mul, geom_reduce_lift]
  rw [show b / s * a = a*b/s by ring]
  ring

theorem planeNumerator_zero_of_low (s : k) (hs : s ≠ 0) (a b : R)
    (hlo : geomReduce p a ≠ 0 ∨ geomReduce p b ≠ 0) :
    planeNumerator p s a b = 0 := by
  by_cases hh : geomReduce p b = 0
  · obtain ⟨u, hu, _⟩ := (geom_residue_zero p b).mp hh
    rw [← hu, planeNumerator_rightDigit p s hs]
    simp [hlo.resolve_right (not_not.mpr hh)]
  · rw [planeNumerator_reduce]
    have hne (u : R) : b ≠ geomDigit p (s * geomReduce p u) := fun hu =>
      hh (by rw [hu, geom_reduce_digit])
    simp [hne]

/-- The split tangent phase is a product after an affine coordinate change. -/
def tangentCoordinates (M d : k) (hM : M ≠ 0) (htwo : (2 : k) ≠ 0) : k × k ≃ k × k where
  toFun q := (q.1-q.2,d-M*(q.1+q.2))
  invFun q := ((q.1 + (d-q.2)/M)/2, ((d-q.2)/M-q.1)/2)
  left_inv q := by
    rcases q with ⟨u,v⟩
    apply Prod.ext <;> dsimp <;> field_simp <;> ring
  right_inv q := by
    rcases q with ⟨u,v⟩
    apply Prod.ext <;> dsimp <;> field_simp <;> ring

theorem tangentPhaseSum (M d s : k) (hM : M ≠ 0) (hs : s ≠ 0) (htwo : (2 : k) ≠ 0) :
    (∑ u : k, ∑ v : k,
      e (geomDigit p (s⁻¹ * (d*(u-v)-M*(u^2-v^2))))) = (p : ℂ) := by
  let f (q : k × k) := e (geomDigit p (s⁻¹ * (q.1*q.2)))
  have he (u v : k) : s⁻¹ * (d*(u-v)-M*(u^2-v^2)) =
      s⁻¹ * ((u-v)*(d-M*(u+v))) := by ring
  have hsum : (∑ q : k × k, f q) = (p : ℂ) := by
    rw [Fintype.sum_prod_type]
    have hc (u v : k) : s⁻¹ * (u*v) = v * (s⁻¹*u) := by ring
    simp only [f, hc, geom_digit_char_sum]
    have hn (u : k) : s⁻¹ * u = 0 ↔ u = 0 :=
      ⟨fun h => (mul_eq_zero.mp h).resolve_left (inv_ne_zero hs), fun h => by simp [h]⟩
    simp [hn]
  calc
    _ = ∑ q : k × k, f ((tangentCoordinates p M d hM htwo) q) := by
      rw [Fintype.sum_prod_type]
      simp_rw [he]
      rfl
    _ = ∑ q : k × k, f q := Equiv.sum_comp _ _
    _ = _ := hsum

def shearPolar (z z' : SeesawCell p) : R :=
  z.1.1*z'.2.1 + z.1.2*z'.2.2 + z'.1.1*z.2.1 + z'.1.2*z.2.2

def shearQ (z : SeesawCell p) : R := z.1.1*z.2.1 + z.1.2*z.2.2

def shearFourierMatrix : Matrix (SeesawCell p) (SeesawCell p) ℂ :=
  fun z Y => ((p : ℂ)^4)⁻¹ * e (-shearPolar p z Y)

theorem shearFourierMatrix_toContinuousLinearMap :
    (Matrix.toEuclideanLin (shearFourierMatrix p)).toContinuousLinearMap = fourierP2 p := rfl

def lowerShearMatrix (s : k) : Matrix (SeesawCell p) (SeesawCell p) ℂ :=
  shearFourierMatrix p * Matrix.diagonal (fun Y => e (-geomDigit p s * shearQ p Y)) *
    (shearFourierMatrix p).conjTranspose

private theorem shear_star_phase (x : R) : star (e x) = e (-x) := by
  change (starRingEnd ℂ) (e x) = _
  have h : (ZMod.toCircle : AddChar R Circle) (-x) = (ZMod.toCircle x)⁻¹ :=
    AddChar.map_neg_eq_inv (ZMod.toCircle (N := p^2)) x
  simp only [ZMod.stdAddChar_apply, h, Circle.coe_inv_eq_conj]

theorem lowerShearMatrix_kernel (s : k) (z z' : SeesawCell p) :
    lowerShearMatrix p s z z' =
      ((p : ℂ)^8)⁻¹ * ∑ Y : SeesawCell p,
        e (shearPolar p Y (z'-z) - geomDigit p s * shearQ p Y) := by
  unfold lowerShearMatrix
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Y _
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  simp only [shearFourierMatrix, star_mul, star_inv₀, star_pow, star_natCast, shear_star_phase, neg_neg]
  have h : -shearPolar p z Y + (-geomDigit p s * shearQ p Y) + shearPolar p z' Y =
      shearPolar p Y (z'-z) - geomDigit p s * shearQ p Y := by
    simp only [shearPolar, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [← h, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  rw [show (p : ℂ)^8 = ((p : ℂ)^4)*((p : ℂ)^4) by ring, mul_inv_rev]
  ring

private def planePhase (s : k) (a b x y : R) : ℂ :=
  e (a*x+b*y-geomDigit p s*x*y)

private theorem polarNumerator_factor (s : k) (w : SeesawCell p) :
    (∑ Y : SeesawCell p, e (shearPolar p Y w - geomDigit p s * shearQ p Y)) =
      planeNumerator p s w.2.1 w.1.1 * planeNumerator p s w.2.2 w.1.2 := by
  classical
  let f (x y : R) := planePhase p s w.2.1 w.1.1 x y
  let g (x y : R) := planePhase p s w.2.2 w.1.2 x y
  have hterm (x u y v : R) :
      e (shearPolar p ((x,u),(y,v)) w - geomDigit p s * shearQ p ((x,u),(y,v))) =
        f x y * g u v := by
    unfold f g planePhase
    rw [← AddChar.map_add_eq_mul]
    congr 1
    simp only [shearPolar, shearQ]
    ring
  calc
    _ = ∑ x : R, ∑ u : R, ∑ y : R, ∑ v : R, f x y * g u v := by
        simp only [Fintype.sum_prod_type, hterm]
    _ = ∑ x : R, ∑ y : R, ∑ u : R, ∑ v : R, f x y * g u v := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
    _ = (∑ x : R, ∑ y : R, f x y) * (∑ u : R, ∑ v : R, g u v) := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := rfl

theorem lowerShearMatrix_zero_of_low (s : k) (hs : s ≠ 0) (z z' : SeesawCell p)
    (h : geomReduce p (z'.1.1-z.1.1) ≠ 0 ∨ geomReduce p (z'.1.2-z.1.2) ≠ 0 ∨
      geomReduce p (z'.2.1-z.2.1) ≠ 0 ∨ geomReduce p (z'.2.2-z.2.2) ≠ 0) :
    lowerShearMatrix p s z z' = 0 := by
  rw [lowerShearMatrix_kernel, polarNumerator_factor]
  change ((p : ℂ)^8)⁻¹ * (planeNumerator p s (z'.2.1-z.2.1) (z'.1.1-z.1.1) *
    planeNumerator p s (z'.2.2-z.2.2) (z'.1.2-z.1.2)) = 0
  rcases h with h | h | h | h
  · rw [planeNumerator_zero_of_low p s hs _ _ (Or.inr h), zero_mul, mul_zero]
  · rw [planeNumerator_zero_of_low p s hs _ _ (Or.inr h), mul_zero, mul_zero]
  · rw [planeNumerator_zero_of_low p s hs _ _ (Or.inl h), zero_mul, mul_zero]
  · rw [planeNumerator_zero_of_low p s hs _ _ (Or.inl h), mul_zero, mul_zero]

theorem lowerShearMatrix_high (s : k) (hs : s ≠ 0) (z : SeesawCell p) (x y u v : k) :
    lowerShearMatrix p s z
      (z + ((geomDigit p x, geomDigit p u),(geomDigit p y,geomDigit p v))) =
      ((p : ℂ)^2)⁻¹ * e (geomDigit p (s⁻¹*(x*y+u*v))) := by
  rw [lowerShearMatrix_kernel, add_sub_cancel_left, polarNumerator_factor]
  simp only [planeNumerator_high p s hs]
  rw [show s⁻¹*(x*y+u*v) = y*x/s+v*u/s by ring, geom_digit_add, AddChar.map_add_eq_mul]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  field_simp

private def relativeUnitDigits (x : Rˣ) : kˣ × k ≃ Rˣ :=
  (geomUnitDigits p).trans (Equiv.mulLeft x)

private theorem relativeUnitDigits_low (x : Rˣ) (q : kˣ × k) :
    geomReduce p ((relativeUnitDigits p x q : Rˣ) : R) =
      geomReduce p (x : R) * (q.1 : k) := by
  change geomReduce p ((x * geomUnitLiftDigit p q.1 q.2 : Rˣ) : R) = _
  rw [Units.val_mul, map_mul, geom_reduce_unit_lift]

private theorem relativeUnitDigits_one (x : Rˣ) (u : k) :
    ((relativeUnitDigits p x (1,u) : Rˣ) : R) =
      (x : R) + geomDigit p (geomReduce p (x : R) * u) := by
  change (x : R) * (geomUnitLiftDigit p (1 : kˣ) u : R) = _
  have hone : geomLift p (1 : k) = 1 := by
    simp [geomLift, ZMod.val_one'' (Fact.out : p.Prime).ne_one]
  rw [geom_unit_lift_val, Units.val_one, hone, mul_add, mul_one, geom_digit_mul]

private theorem slotYTangent (M : R) (x x' : Rˣ) (d u : k)
    (hx : (x' : R) = (x : R) + geomDigit p (geomReduce p (x : R) * u)) :
    (M + geomDigit p d) * ((x'⁻¹ : Rˣ) : R) =
      M * ((x⁻¹ : Rˣ) : R) +
        geomDigit p ((d - geomReduce p M * u) * geomReduce p ((x⁻¹ : Rˣ) : R)) := by
  let i : R := (x⁻¹ : Rˣ)
  let h : k := geomReduce p (x : R) * u
  change (M + geomDigit p d) * ((x'⁻¹ : Rˣ) : R) =
      M * i + geomDigit p ((d - geomReduce p M * u) * geomReduce p i)
  rw [geom_inverse_with_square_zero x x' _ hx (geom_digit_sq p h)]
  change (M + geomDigit p d) * (i - geomDigit p h * i^2) =
    M * i + geomDigit p ((d - geomReduce p M * u) * geomReduce p i)
  have hcross : (geomDigit p d * i ^ 2) * geomDigit p h = 0 := by
    rw [geom_digit_mul, map_mul, geom_reduce_digit, zero_mul, zero_mul, geom_digit_zero]
  have hunit : geomReduce p (x : R) * geomReduce p i = 1 := by
    rw [← map_mul, show (x : R) * i = 1 from x.mul_inv, map_one]
  have hdigit : geomReduce p (M * i ^ 2) * h =
      (geomReduce p M * u) * geomReduce p i := by
    simp only [h, map_mul, map_pow]
    calc
      _ = (geomReduce p ((x : R)) * geomReduce p i) *
        ((geomReduce p M * u) * geomReduce p i) := by ring
      _ = _ := by rw [hunit, one_mul]
  calc
    _ = M*i + i*geomDigit p d - (M*i^2)*geomDigit p h -
        (geomDigit p d*i^2)*geomDigit p h := by ring
    _ = M*i + geomDigit p (geomReduce p i*d) -
        geomDigit p ((geomReduce p M * u) * geomReduce p i) := by
          rw [hcross, sub_zero, geom_digit_mul, geom_digit_mul, hdigit]
    _ = _ := by
          have he : geomReduce p i*d - (geomReduce p M*u)*geomReduce p i =
              (d - geomReduce p M*u)*geomReduce p i := by ring
          have hsub := (geomDigitHom p).map_sub (geomReduce p i*d)
            ((geomReduce p M*u)*geomReduce p i)
          change geomDigit p (geomReduce p i*d - (geomReduce p M*u)*geomReduce p i) =
            geomDigit p (geomReduce p i*d) -
              geomDigit p ((geomReduce p M*u)*geomReduce p i) at hsub
          rw [add_sub_assoc, ← hsub, he]

private theorem relativeSlotKernel (ν s : k) (hs : s ≠ 0) (M L x w : Rˣ) (d u v : k)
    (hL : (L : R) = (M : R) + geomDigit p d) :
    lowerShearMatrix p s
        (slotEmbedding p (geomDigit p ν) M (x,w))
        (slotEmbedding p (geomDigit p ν) L
          (relativeUnitDigits p x (1,u),relativeUnitDigits p w (1,v))) =
      ((p : ℂ)^2)⁻¹ * e (geomDigit p
        (s⁻¹*(d*(u-v)-geomReduce p (M : R)*(u^2-v^2)))) := by
  let N : R := geomDigit p ν
  let z : SeesawCell p := slotEmbedding p N M (x,w)
  let x' := relativeUnitDigits p x (1,u)
  let w' := relativeUnitDigits p w (1,v)
  let a := geomReduce p (x : R) * u
  let c := geomReduce p (w : R) * v
  let b := (d - geomReduce p (M : R) * u) * geomReduce p ((x⁻¹ : Rˣ) : R)
  let f := (-d - geomReduce p (N - (M : R)) * v) * geomReduce p ((w⁻¹ : Rˣ) : R)
  have hL' : N - (L : R) = (N - (M : R)) + geomDigit p (-d) := by
    rw [hL, show geomDigit p (-d) = -geomDigit p d from (geomDigitHom p).map_neg d]
    ring
  have hz : slotEmbedding p N L (x',w') =
      z + ((geomDigit p a,geomDigit p c),(geomDigit p b,geomDigit p f)) := by
    apply Prod.ext
    · apply Prod.ext
      · exact relativeUnitDigits_one p x u
      · exact relativeUnitDigits_one p w v
    · apply Prod.ext
      · change (L : R)*((x'⁻¹ : Rˣ) : R) =
          (M : R)*((x⁻¹ : Rˣ) : R) + geomDigit p b
        rw [hL]
        exact slotYTangent p (M : R) x x' d u (relativeUnitDigits_one p x u)
      · change (N - (L : R))*((w'⁻¹ : Rˣ) : R) =
          (N - (M : R))*((w⁻¹ : Rˣ) : R) + geomDigit p f
        rw [hL']
        exact slotYTangent p (N - (M : R)) w w' (-d) v (relativeUnitDigits_one p w v)
  change lowerShearMatrix p s z (slotEmbedding p N L (x',w')) = _
  rw [hz, lowerShearMatrix_high p s hs]
  have hxi : geomReduce p (x : R) * geomReduce p ((x⁻¹ : Rˣ) : R) = 1 := by
    rw [← map_mul, x.mul_inv, map_one]
  have hwi : geomReduce p (w : R) * geomReduce p ((w⁻¹ : Rˣ) : R) = 1 := by
    rw [← map_mul, w.mul_inv, map_one]
  have hab : a*b = u*(d - geomReduce p (M : R)*u) := by
    dsimp only [a,b]
    calc
      _ = (geomReduce p (x : R) * geomReduce p ((x⁻¹ : Rˣ) : R)) *
          (u*(d - geomReduce p (M : R)*u)) := by ring
      _ = _ := by rw [hxi, one_mul]
  have hcf : c*f = v*(-d + geomReduce p (M : R)*v) := by
    dsimp only [c,f,N]
    rw [map_sub, geom_reduce_digit, zero_sub]
    calc
      _ = (geomReduce p (w : R) * geomReduce p ((w⁻¹ : Rˣ) : R)) *
          (v*(-d + geomReduce p (M : R)*v)) := by ring
      _ = _ := by rw [hwi, one_mul]
  rw [hab,hcf]
  congr 4
  ring

private theorem relativeSlotKernel_zero (N : R) (s : k) (hs : s ≠ 0)
    (M L x w : Rˣ) (q r : kˣ × k) (h : q.1 ≠ 1 ∨ r.1 ≠ 1) :
    lowerShearMatrix p s (slotEmbedding p N M (x,w))
      (slotEmbedding p N L (relativeUnitDigits p x q,relativeUnitDigits p w r)) = 0 := by
  apply lowerShearMatrix_zero_of_low p s hs
  have hne (z : Rˣ) (q : kˣ × k) (hq : q.1 ≠ 1) :
      geomReduce p (((relativeUnitDigits p z q : Rˣ) : R) - (z : R)) ≠ 0 := by
    rw [map_sub, relativeUnitDigits_low, sub_ne_zero]
    intro he
    apply hq
    apply Units.ext
    have hz := (geom_isUnit_iff_reduce_ne_zero p (z : R)).mp z.isUnit
    apply mul_left_cancel₀ hz
    simpa only [mul_one, Units.val_one] using he
  rcases h with hq | hr
  · exact Or.inl (hne x q hq)
  · exact Or.inr (Or.inl (hne w r hr))

private theorem relativeSlotSum (ν s : k) (hs : s ≠ 0) (htwo : (2 : k) ≠ 0)
    (M L x w : Rˣ) (d : k)
    (hL : (L : R) = (M : R) + geomDigit p d) :
    (∑ x' : Rˣ, ∑ w' : Rˣ,
        lowerShearMatrix p s (slotEmbedding p (geomDigit p ν) M (x,w))
          (slotEmbedding p (geomDigit p ν) L (x',w'))) = (p : ℂ)⁻¹ := by
  classical
  let F (x' w' : Rˣ) := lowerShearMatrix p s
    (slotEmbedding p (geomDigit p ν) M (x,w)) (slotEmbedding p (geomDigit p ν) L (x',w'))
  let P (u v : k) : ℂ := ((p : ℂ)^2)⁻¹ *
    e (geomDigit p (s⁻¹*(d*(u-v)-geomReduce p (M : R)*(u^2-v^2))))
  have hterm (a b : kˣ) (u v : k) :
      F (relativeUnitDigits p x (a,u)) (relativeUnitDigits p w (b,v)) =
        if a = 1 ∧ b = 1 then P u v else 0 := by
    by_cases ha : a = 1
    · subst a
      by_cases hb : b = 1
      · subst b
        simp only [true_and, ite_true]
        exact relativeSlotKernel p ν s hs M L x w d u v hL
      · simp only [hb, and_false, ite_false]
        exact relativeSlotKernel_zero p _ s hs M L x w (1,u) (b,v) (Or.inr hb)
    · simp only [ha, false_and, ite_false]
      exact relativeSlotKernel_zero p _ s hs M L x w (a,u) (b,v) (Or.inl ha)
  change (∑ x', ∑ w', F x' w') = _
  calc
    _ = ∑ q : kˣ × k, ∑ r : kˣ × k,
          F (relativeUnitDigits p x q) (relativeUnitDigits p w r) := by
        rw [← Equiv.sum_comp (relativeUnitDigits p x)]
        apply Finset.sum_congr rfl
        intro q _
        exact (Equiv.sum_comp (relativeUnitDigits p w) (F (relativeUnitDigits p x q))).symm
    _ = ∑ u : k, ∑ v : k, P u v := by
        simp only [Fintype.sum_prod_type, hterm]
        have he (a : kˣ) (u : k) :
            (∑ b : kˣ, ∑ v : k, if a=1 ∧ b=1 then P u v else 0) =
              if a=1 then ∑ v : k, P u v else 0 := by
          by_cases ha : a=1
          · subst a
            simp only [true_and, ite_true]
            rw [Finset.sum_comm]
            simp
          · simp [ha]
        simp_rw [he]
        rw [Finset.sum_comm]
        simp
    _ = _ := by
        dsimp only [P]
        simp only [← Finset.mul_sum]
        rw [tangentPhaseSum p _ d s
          ((geom_isUnit_iff_reduce_ne_zero p (M : R)).mp M.isUnit) hs htwo]
        have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
        field_simp

theorem lowerShearSlotSum (ν s : k) (hs : s ≠ 0) (htwo : (2 : k) ≠ 0)
    (M L x w : Rˣ) :
    (∑ z' ∈ unitSlotSupport p (geomDigit p ν) L,
      lowerShearMatrix p s (slotEmbedding p (geomDigit p ν) M (x,w)) z') =
      if geomReduce p (M : R) = geomReduce p (L : R) then (p : ℂ)⁻¹ else 0 := by
  classical
  simp only [unitSlotSupport, Finset.sum_map, Fintype.sum_prod_type]
  split_ifs with h
  · have hz : geomReduce p ((L : R) - (M : R)) = 0 := by
      rw [map_sub, h, sub_self]
    obtain ⟨d, hd, _⟩ := (geom_residue_zero p ((L : R) - (M : R))).mp hz
    exact relativeSlotSum p ν s hs htwo M L x w d (by rw [hd]; ring)
  · apply Finset.sum_eq_zero
    intro x' _
    apply Finset.sum_eq_zero
    intro w' _
    apply lowerShearMatrix_zero_of_low p s hs
    by_cases hx : geomReduce p ((x' : R) - (x : R)) = 0
    · apply Or.inr; apply Or.inr; apply Or.inl
      change geomReduce p ((L : R) * ((x'⁻¹ : Rˣ) : R) -
        (M : R) * ((x⁻¹ : Rˣ) : R)) ≠ 0
      intro hy
      have hx' : geomReduce p (x' : R) = geomReduce p (x : R) :=
        sub_eq_zero.mp (by simpa only [map_sub] using hx)
      have hy' : geomReduce p ((L : R)*((x'⁻¹ : Rˣ) : R)) =
          geomReduce p ((M : R)*((x⁻¹ : Rˣ) : R)) :=
        sub_eq_zero.mp (by simpa only [map_sub] using hy)
      apply h
      have hM : geomReduce p ((x : R)*((M : R)*((x⁻¹ : Rˣ) : R))) = geomReduce p (M : R) := by
        congr 1
        rw [mul_left_comm, x.mul_inv, mul_one]
      have hL : geomReduce p ((x' : R)*((L : R)*((x'⁻¹ : Rˣ) : R))) = geomReduce p (L : R) := by
        congr 1
        rw [mul_left_comm, x'.mul_inv, mul_one]
      rw [← hM, ← hL]
      simp only [map_mul, hx', hy']
    · exact Or.inl hx

def shearSlotEmbed (ν : k) : Matrix (SeesawCell p) Rˣ ℂ :=
  fun z M => unitSlotVector p (geomDigit p ν) M z

private theorem shearSlotEmbed_toContinuousLinearMap (ν : k) :
    (Matrix.toEuclideanLin (shearSlotEmbed p ν)).toContinuousLinearMap =
      slotEmbed p (geomDigit p ν) := rfl

def lowerShearCompression (ν s : k) : Matrix Rˣ Rˣ ℂ :=
  (shearSlotEmbed p ν).conjTranspose * lowerShearMatrix p s * shearSlotEmbed p ν

/-- Compression of the Fourier-conjugated lower congruence shear is the zero-digit projection. -/
theorem lowerCongruenceShear (ν s : k) (hs : s ≠ 0) (htwo : (2 : k) ≠ 0) :
    lowerShearCompression p ν s = fun (M L : Rˣ) =>
      if geomReduce p (M : R) = geomReduce p (L : R) then (p : ℂ)⁻¹ else 0 := by
  classical
  apply Matrix.ext
  intro M L
  let φ : ℂ := ((p * (p-1) : ℕ) : ℂ)
  let N : R := geomDigit p ν
  let c : ℂ := if geomReduce p (M : R) = geomReduce p (L : R) then (p : ℂ)⁻¹ else 0
  have hφ : φ ≠ 0 := by
    have hp2 := (Fact.out : p.Prime).two_le
    dsimp only [φ]
    exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hright (z : SeesawCell p) :
      (∑ z' : SeesawCell p, lowerShearMatrix p s z z' * unitSlotVector p N L z') =
        (∑ z' ∈ unitSlotSupport p N L, lowerShearMatrix p s z z') * φ⁻¹ := by
    simp only [φ, unitSlotVector, mul_ite, mul_zero, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_mul]
  have hrow (z : SeesawCell p) (hz : z ∈ unitSlotSupport p N M) :
      (∑ z' ∈ unitSlotSupport p N L, lowerShearMatrix p s z z') = c := by
    rw [unitSlotSupport] at hz
    obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hz
    exact lowerShearSlotSum p ν s hs htwo M L q.1 q.2
  have hstar (z : SeesawCell p) : star (unitSlotVector p N M z) =
      if z ∈ unitSlotSupport p N M then φ⁻¹ else 0 := by
    simp only [φ, unitSlotVector]
    split_ifs <;> simp
  calc
    lowerShearCompression p ν s M L =
      ∑ z : SeesawCell p, star (unitSlotVector p N M z) *
        (∑ z' : SeesawCell p, lowerShearMatrix p s z z' * unitSlotVector p N L z') := by
          rw [lowerShearCompression, Matrix.mul_assoc, Matrix.mul_apply]
          simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, shearSlotEmbed, N]
    _ = ∑ z ∈ unitSlotSupport p N M,
        φ⁻¹ * ((∑ z' ∈ unitSlotSupport p N L, lowerShearMatrix p s z z') * φ⁻¹) := by
          simp only [hstar, hright, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ _ ∈ unitSlotSupport p N M, φ⁻¹ * (c * φ⁻¹) := by
          apply Finset.sum_congr rfl
          intro z hz
          rw [hrow z hz]
    _ = c := by
          rw [Finset.sum_const, unitSlotSupport_card, nsmul_eq_mul, Nat.cast_pow]
          change φ^2 * (φ⁻¹ * (c * φ⁻¹)) = c
          field_simp

end FareyGoldbach.ModP2SeesawSupercontraction.Shear

namespace FareyGoldbach.ModP2SeesawSupercontraction.Bruhat

open scoped BigOperators
open FareyGoldbach.ModP2SeesawSupercontraction.Core
noncomputable section
set_option maxHeartbeats 1200000

variable (p : ℕ) [Fact p.Prime]

local notation "R" => ZMod (p ^ 2)
local notation "k" => ZMod p
local notation "eR" => (ZMod.stdAddChar : AddChar R ℂ)
local notation "ek" => (ZMod.stdAddChar : AddChar k ℂ)

def lowPhaseImage (ν : k) : Set k :=
  Set.range fun z : kˣ => -ν * ((z : k) + ((z⁻¹ : kˣ) : k))

private theorem lowPhaseImage_neg (ν t : k) (h : t ∈ lowPhaseImage p ν) :
    -t ∈ lowPhaseImage p ν := by
  obtain ⟨z, rfl⟩ := h
  refine ⟨-z, ?_⟩
  simp only [Units.val_neg, Units.val_inv_eq_inv_val, inv_neg]
  ring

private theorem lowPhaseImage_not_neg (ν t : k) (h : t ∉ lowPhaseImage p ν) :
    -t ∉ lowPhaseImage p ν := by
  intro ht
  exact h (by simpa only [neg_neg] using lowPhaseImage_neg p ν (-t) ht)

def cosineCoeff (ν r₀ a : k) : ℂ :=
  (ek (2 * ν * a) + ek (-(2 * ν * a)) - ek (r₀ * a) - ek (-(r₀ * a))) / 2

@[simp] theorem cosineCoeff_zero (ν r₀ : k) : cosineCoeff p ν r₀ 0 = 0 := by
  simp [cosineCoeff]

private theorem norm_eR (z : R) : ‖eR z‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

private theorem norm_ek (z : k) : ‖ek z‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

private theorem sum_low_exp (d : k) :
    (∑ a : k, ek (a * d)) = if d = 0 then (p : ℂ) else 0 := by
  simpa only [geom_digit_stdChar] using geom_digit_char_sum p d

private theorem sum_low_cosine_exp (ν r₀ j : k) :
    (∑ a : k, cosineCoeff p ν r₀ a * ek (a * j)) =
    (p : ℂ) / 2 *
      ((if j = 2 * ν then 1 else 0) + (if j = -(2 * ν) then 1 else 0)
      - (if j = r₀ then 1 else 0) - (if j = -r₀ then 1 else 0)) := by
  have hterm (a : k) :
      cosineCoeff p ν r₀ a * ek (a * j) =
        (ek (a * (j + 2 * ν)) + ek (a * (j - 2 * ν)) -
          ek (a * (j + r₀)) - ek (a * (j - r₀))) / 2 := by
    unfold cosineCoeff
    rw [div_mul_eq_mul_div, sub_mul, sub_mul, add_mul, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 2 <;> ring_nf
  simp_rw [hterm]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sum_low_exp, sum_low_exp, sum_low_exp, sum_low_exp]
  simp only [add_eq_zero_iff_eq_neg, sub_eq_zero]
  split_ifs <;> ring

private theorem sum_units_eq_of_at_zero (f : k → ℂ) (hf : f 0 = 0) :
    (∑ a : kˣ, f (a : k)) = ∑ a : k, f a := by
  classical
  calc
    (∑ a : kˣ, f (a : k)) = ∑ a : {x : k // x ≠ 0}, f a.val :=
      Fintype.sum_equiv (unitsEquivNeZero : kˣ ≃ {x : k // x ≠ 0}) _ _ fun _ => rfl
    _ = ∑ a ∈ (Finset.univ : Finset k).filter (· ≠ 0), f a := by
      simpa only [Finset.subtype_univ] using
        (Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset k)) f (p := (· ≠ 0)))
    _ = ∑ a : k, f a := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a = 0
      · simp [ha, hf]
      · simp [ha]

/-- Lower residue of a slot. -/
def reduceSlot (x : Rˣ) : k := geomReduce p (x : R)

def liftedCosineCoeff (ν r₀ : k) (t : Rˣ) : ℂ :=
  cosineCoeff p ν r₀ (reduceSlot p t)

/-- The cosine combination kills an ambient character whose argument is a unit. -/
theorem lift_cosine_unit_sum (ν r₀ : k) (A : R) (hA : IsUnit A) :
    (∑ t : Rˣ, liftedCosineCoeff p ν r₀ t * eR ((t : R) * A)) = 0 := by
  classical
  rw [← (geomUnitDigits p).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro a _
  change (∑ u : k, liftedCosineCoeff p ν r₀ (geomUnitLiftDigit p a u) *
    eR ((geomUnitLiftDigit p a u : R) * A)) = 0
  simp_rw [liftedCosineCoeff, reduceSlot, geom_reduce_unit_lift, geom_unit_lift_val, add_mul]
  simp_rw [show ∀ u : k, geomDigit p u * A =
      geomDigit p (u * geomReduce p A) by intro u; rw [mul_comm, geom_digit_mul, mul_comm],
    AddChar.map_add_eq_mul, ← mul_assoc, ← Finset.mul_sum]
  rw [geom_digit_char_sum]
  simp [(geom_isUnit_iff_reduce_ne_zero p A).mp hA]

/-- On a high digit, the cosine combination is an exact selector of four low phases. -/
theorem lift_cosine_digit_sum (ν r₀ j : k) :
    (∑ t : Rˣ, liftedCosineCoeff p ν r₀ t * eR ((t : R) * geomDigit p j)) =
    (p : ℂ) ^ 2 / 2 *
      ((if j = 2 * ν then 1 else 0) + (if j = -(2 * ν) then 1 else 0)
      - (if j = r₀ then 1 else 0) - (if j = -r₀ then 1 else 0)) := by
  classical
  rw [← (geomUnitDigits p).sum_comp, Fintype.sum_prod_type]
  change (∑ a : kˣ, ∑ u : k, liftedCosineCoeff p ν r₀ (geomUnitLiftDigit p a u) *
    eR ((geomUnitLiftDigit p a u : R) * geomDigit p j)) = _
  simp only [geom_digit_mul, reduceSlot, liftedCosineCoeff,
    geom_reduce_unit_lift, geom_digit_stdChar, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul]
  rw [← Finset.mul_sum, sum_units_eq_of_at_zero p
    (fun a : k => cosineCoeff p ν r₀ a * ek (a*j)) (by simp), sum_low_cosine_exp]
  ring

private theorem phase_eq_target_iff {ν a b x : k}
    (hν : ν ≠ 0) (hx : x ≠ 0) (hx₂ : x ^ 2 = a * b) :
    (-(ν * (a+b)/x) = 2*ν ∨ -(ν * (a+b)/x) = -(2*ν)) ↔ a = b := by
  constructor
  · rintro (h | h)
    · have hh : ν * (a+b) = -(2*ν)*x := (div_eq_iff hx).mp (neg_eq_iff_eq_neg.mp h)
      have hab : a+b = -(2*x) := by
        apply mul_left_cancel₀ hν
        linear_combination hh
      have ha : (a+x)^2 = 0 := by linear_combination a*hab + hx₂
      have hb : (b+x)^2 = 0 := by linear_combination b*hab + hx₂
      have ha' : a+x = 0 := eq_zero_of_mul_self_eq_zero (by simpa only [pow_two] using ha)
      have hb' : b+x = 0 := eq_zero_of_mul_self_eq_zero (by simpa only [pow_two] using hb)
      linear_combination ha' - hb'
    · have hh : ν * (a+b) = (2*ν)*x := (div_eq_iff hx).mp (neg_inj.mp h)
      have hab : a+b = 2*x := by
        apply mul_left_cancel₀ hν
        linear_combination hh
      have ha : (a-x)^2 = 0 := by linear_combination a*hab + hx₂
      have hb : (b-x)^2 = 0 := by linear_combination b*hab + hx₂
      have ha' : a-x = 0 := eq_zero_of_mul_self_eq_zero (by simpa only [pow_two] using ha)
      have hb' : b-x = 0 := eq_zero_of_mul_self_eq_zero (by simpa only [pow_two] using hb)
      linear_combination ha' - hb'
  · intro h
    subst b
    rcases eq_or_eq_neg_of_sq_eq_sq x a (by simpa only [pow_two] using hx₂) with rfl | he
    · right
      congr 1
      apply (div_eq_iff hx).mpr
      ring
    · subst x
      left
      apply neg_eq_iff_eq_neg.mpr
      apply (div_eq_iff hx).mpr
      ring

private theorem phase_mem_image {ν a b x : k} (ha : a ≠ 0) (hx : x ≠ 0)
    (hx₂ : x ^ 2 = a*b) : -(ν*(a+b)/x) ∈ lowPhaseImage p ν := by
  let z : kˣ := Units.mk0 (a / x) (div_ne_zero ha hx)
  refine ⟨z, ?_⟩
  have hzi : ((z⁻¹ : kˣ) : k) = b / x := by
    rw [Units.val_inv_eq_inv_val]
    change (a / x)⁻¹ = b / x
    field_simp
    linear_combination hx₂
  change -ν * ((z : k) + ((z⁻¹ : kˣ) : k)) = _
  rw [hzi]
  change -ν * (a / x + b / x) = -(ν * (a+b) / x)
  rw [← add_div, ← mul_div_assoc]
  ring

private theorem sum_units_of_two_roots (hp2 : p ≠ 2) (D : R)
    (f : Rˣ → ℂ) (x : Rˣ) (hx : (x : R)^2 = D) :
    (∑ t : Rˣ, if (t : R)^2 = D then f t else 0) = f x + f (-x) := by
  classical
  have hne : x ≠ -x := by
    intro h
    have hc := congrArg (fun a : Rˣ => (a : R)) h
    exact geom_unit_ne_neg p hp2 (x : R) x.isUnit (by simpa only [Units.val_neg] using hc)
  have hcond (t : Rˣ) : (t : R)^2 = D ↔ t = x ∨ t = -x := by
    rw [← hx]
    constructor
    · intro ht
      rcases geom_unit_square_roots_eq_or_eq_neg p hp2 (t : R) (x : R) x.isUnit ht with h | h
      · exact .inl (Units.ext h)
      · exact .inr (Units.ext (by simpa only [Units.val_neg] using h))
    · rintro (rfl | rfl)
      · rfl
      · simp only [Units.val_neg, neg_sq]
  simp_rw [hcond]
  rw [← Finset.sum_filter]
  have hfilter : (Finset.univ : Finset Rˣ).filter (fun t => t = x ∨ t = -x) = {x, -x} := by
    ext t
    simp
  rw [hfilter, Finset.sum_pair hne]

def samePhase (ν : k) (half : R) (M L x : Rˣ) : R :=
  -2 * ((x : R) + geomShiftedRoot p (geomDigit p ν) (M : R) (L : R) half x)

def oppositePhase (ν : k) (_half : R) (M L x : Rˣ) : k :=
  -(ν * (reduceSlot p M + reduceSlot p L) / reduceSlot p x)

private theorem reduceSlot_ne_zero (x : Rˣ) : reduceSlot p x ≠ 0 :=
  (geom_isUnit_iff_reduce_ne_zero p _).mp x.isUnit

private theorem samePhase_isUnit (hp2 : p ≠ 2) (ν : k) (half : R) (M L x : Rˣ) :
    IsUnit (samePhase p ν half M L x) := by
  apply (geom_isUnit_iff_reduce_ne_zero p _).mpr
  have ht := geom_two_ne_zero p hp2
  have hx := reduceSlot_ne_zero p x
  have hred : geomReduce p (geomShiftedRoot p (geomDigit p ν) (M : R) (L : R) half x) =
      geomReduce p (x : R) := by simp [geomShiftedRoot, geom_reduce_digit]
  unfold samePhase
  have htwo : geomReduce p (2 : R) = (2 : k) := map_natCast (geomReduce p) 2
  rw [map_mul, map_add, hred, ← two_mul,
    map_neg, htwo]
  exact mul_ne_zero (neg_ne_zero.mpr ht) (mul_ne_zero ht hx)

def highEntry (ν : k) (half : R) (t M L : Rˣ) : ℂ :=
  ((p : ℂ)^2)⁻¹ *
    ∑ x : Rˣ, if (x : R)^2 = (M : R)*(L : R) then eR ((t : R)*samePhase p ν half M L x) else 0

def zeroEntry (ν : k) (half : R) (t M L : Rˣ) : ℂ :=
  ((p : ℂ)^2)⁻¹ *
    ∑ x : Rˣ, if (x : R)^2 = (M : R)*(L : R) then ek (reduceSlot p t * oppositePhase p ν half M L x) else 0

def torusEntry (ν : k) (half : R) (t M L : Rˣ) : ℂ :=
  highEntry p ν half t M L + zeroEntry p ν half t M L

def piZeroEntry (M L : Rˣ) : ℂ :=
  if reduceSlot p M = reduceSlot p L then (p : ℂ)⁻¹ else 0

private theorem branch_norm_le_two (hp2 : p ≠ 2) (D : R) (f : Rˣ → ℂ)
    (hf : ∀ x, ‖f x‖ = 1) :
    ‖∑ x : Rˣ, if (x : R)^2 = D then f x else 0‖ ≤ 2 := by
  by_cases h : ∃ x : Rˣ, (x : R)^2 = D
  · obtain ⟨x,hx⟩ := h
    rw [sum_units_of_two_roots p hp2 D f x hx]
    calc
      ‖f x + f (-x)‖ ≤ ‖f x‖ + ‖f (-x)‖ := norm_add_le _ _
      _ = 2 := by rw [hf, hf]; norm_num
  · simp only [not_exists] at h
    simp [h]

theorem highEntry_norm (hp2 : p ≠ 2) (ν : k) (half : R) (t M L : Rˣ) :
    ‖highEntry p ν half t M L‖ ≤ 2/(p : ℝ)^2 := by
  unfold highEntry
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  rw [div_eq_inv_mul]
  gcongr
  apply branch_norm_le_two p hp2
  intro
  exact norm_eR p _

theorem zeroEntry_norm (hp2 : p ≠ 2) (ν : k) (half : R) (t M L : Rˣ) :
    ‖zeroEntry p ν half t M L‖ ≤ 2/(p : ℝ)^2 := by
  unfold zeroEntry
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  rw [div_eq_inv_mul]
  gcongr
  apply branch_norm_le_two p hp2
  intro
  exact norm_ek p _

theorem torusEntry_norm (hp2 : p ≠ 2) (ν : k) (half : R) (t M L : Rˣ) :
    ‖torusEntry p ν half t M L‖ ≤ 4/(p : ℝ)^2 := by
  unfold torusEntry
  calc
    ‖highEntry p ν half t M L + zeroEntry p ν half t M L‖ ≤
        ‖highEntry p ν half t M L‖ + ‖zeroEntry p ν half t M L‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [show 4 / (p : ℝ)^2 = 2 / (p : ℝ)^2 + 2 / (p : ℝ)^2 by ring]
      exact add_le_add (highEntry_norm p hp2 ν half t M L) (zeroEntry_norm p hp2 ν half t M L)

theorem bigCellSynthesis_high (hp2 : p ≠ 2) (ν r₀ : k) (half : R)
    (M L : Rˣ) :
    (∑ t : Rˣ, liftedCosineCoeff p ν r₀ t * highEntry p ν half t M L) = 0 := by
  classical
  unfold highEntry
  simp_rw [mul_left_comm (liftedCosineCoeff p ν r₀ _), ← Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : (x : R)^2 = (M : R)*(L : R)
  · simp only [hx, ite_true, ← Finset.mul_sum]
    rw [lift_cosine_unit_sum p ν r₀ _ (samePhase_isUnit p hp2 ν half M L x), mul_zero]
  · simp [hx]

private theorem oppositePhase_sum (hp2 : p ≠ 2) (ν r₀ : k) (hν : ν ≠ 0)
    (hr₀ : r₀ ∉ lowPhaseImage p ν) (half : R) (M L x : Rˣ)
    (hx : (x : R)^2 = (M : R)*(L : R)) :
    (∑ t : Rˣ, liftedCosineCoeff p ν r₀ t *
        ek (reduceSlot p t * oppositePhase p ν half M L x)) =
      if reduceSlot p M = reduceSlot p L then (p : ℂ)^2 / 2 else 0 := by
  classical
  let j := oppositePhase p ν half M L x
  have hred : (reduceSlot p x)^2 = reduceSlot p M * reduceSlot p L := by
    simpa only [map_pow, map_mul, reduceSlot] using congrArg (geomReduce p) hx
  have hj : j ∈ lowPhaseImage p ν :=
    phase_mem_image p (reduceSlot_ne_zero p M) (reduceSlot_ne_zero p x) hred
  have h₁ : j ≠ r₀ := by
    intro h
    exact hr₀ (h ▸ hj)
  have h₂ : j ≠ -r₀ := by
    intro h
    exact lowPhaseImage_not_neg p ν r₀ hr₀ (h ▸ hj)
  have hiff : (j = 2*ν ∨ j = -(2*ν)) ↔ reduceSlot p M = reduceSlot p L :=
    phase_eq_target_iff p hν (reduceSlot_ne_zero p x) hred
  have ht : 2*ν ≠ -(2*ν) := by
    intro h
    have h' : (2 : k)*(2*ν) = 0 := by linear_combination h
    exact mul_ne_zero (geom_two_ne_zero p hp2)
      (mul_ne_zero (geom_two_ne_zero p hp2) hν) h'
  change (∑ t : Rˣ, liftedCosineCoeff p ν r₀ t * ek (reduceSlot p t * j)) = _
  simp_rw [reduceSlot, ← geom_digit_stdChar p (_ * j), ← geom_digit_mul]
  rw [lift_cosine_digit_sum p ν r₀ j]
  simp only [h₁, h₂, ite_false, sub_zero]
  change _ = if reduceSlot p M = reduceSlot p L then (p : ℂ)^2 / 2 else 0
  by_cases he : reduceSlot p M = reduceSlot p L
  · rcases hiff.mpr he with h | h
    · simp [h, ht, he]
    · simp [h, Ne.symm ht, he]
  · have hn := not_or.mp (fun hh => he (hiff.mp hh))
    simp [hn.1, hn.2, he]

/-- The entire zero block obtained by the explicit cosine coefficients. -/
theorem bigCellSynthesis (hp2 : p ≠ 2) (ν r₀ : k) (hν : ν ≠ 0)
    (hr₀ : r₀ ∉ lowPhaseImage p ν) (half : R) (M L : Rˣ) :
    (∑ t : Rˣ, liftedCosineCoeff p ν r₀ t * torusEntry p ν half t M L) =
      (p : ℂ) * piZeroEntry p M L := by
  classical
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  unfold torusEntry
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [bigCellSynthesis_high p hp2 ν r₀ half M L, zero_add]
  unfold zeroEntry
  simp_rw [mul_left_comm (liftedCosineCoeff p ν r₀ _), ← Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  by_cases he : reduceSlot p M = reduceSlot p L
  · have hcrit : (geomReduce p (M : R))^2 = geomReduce p ((M : R)*(L : R)) := by
      rw [map_mul, show geomReduce p (L : R) = geomReduce p (M : R) from he.symm, pow_two]
    have h₂ : (2 : k) * geomReduce p (M : R) ≠ 0 :=
      mul_ne_zero (geom_two_ne_zero p hp2) (reduceSlot_ne_zero p M)
    obtain ⟨u,hu,-⟩ := geom_square_root_unique_digit p (M : R) _ hcrit h₂
    have hunit : IsUnit ((M : R) + geomDigit p u) := by
      apply (geom_isUnit_iff_reduce_ne_zero p _).mpr
      simpa only [map_add, geom_reduce_digit, add_zero, reduceSlot] using reduceSlot_ne_zero p M
    let x := hunit.unit
    have hx : (x : R)^2 = (M : R)*(L : R) := by
      rw [show (x : R) = (M : R)+geomDigit p u from hunit.unit_spec]
      exact hu
    have hs (v : Rˣ) : (∑ t : Rˣ, ((p : ℂ)^2)⁻¹ *
        (liftedCosineCoeff p ν r₀ t * if (v : R)^2 = (M : R)*(L : R) then
          ek (reduceSlot p t * oppositePhase p ν half M L v) else 0)) =
        if (v : R)^2 = (M : R)*(L : R) then 1/2 else 0 := by
      by_cases hv : (v : R)^2 = (M : R)*(L : R)
      · simp only [hv, ite_true, ← Finset.mul_sum]
        rw [oppositePhase_sum p hp2 ν r₀ hν hr₀ half M L v hv, ite_eq_left he]
        field_simp
      · simp [hv]
    simp_rw [hs]
    rw [sum_units_of_two_roots p hp2 _ (fun _ => 1/2 : Rˣ → ℂ) x hx]
    simp [piZeroEntry, he, hp0]
    norm_num
  · rw [piZeroEntry, ite_eq_right he, mul_zero]
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : (v : R)^2 = (M : R)*(L : R)
    · simp only [hv, ite_true, ← Finset.mul_sum]
      rw [oppositePhase_sum p hp2 ν r₀ hν hr₀ half M L v hv, ite_eq_right he, mul_zero]
    · simp [hv]

/-- The big-cell subgroup condition is invertibility of the lower-left entry. -/
def BruhatBigCell (p : ℕ) :=
  {g : Matrix.SpecialLinearGroup (Fin 2) (ZMod (p^2)) //
    IsUnit ((g : Matrix (Fin 2) (Fin 2) (ZMod (p^2))) 1 0)}

def bigCellMatrix (g : BruhatBigCell p) : Matrix (Fin 2) (Fin 2) R := g.val.val

def bigCellScale (g : BruhatBigCell p) : Rˣ := g.property.unit⁻¹

def upperMatrix (u : R) : Matrix (Fin 2) (Fin 2) R := !![1,u;0,1]

def gₖ (t : Rˣ) : BruhatBigCell p := by
  let m : Matrix (Fin 2) (Fin 2) R := !![0,-(t : R);((t⁻¹ : Rˣ) : R),0]
  have hm : m.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [m, t.mul_inv]
  exact ⟨Matrix.SpecialLinearGroup.mk m hm, (t⁻¹).isUnit⟩

omit [Fact p.Prime] in
private theorem bigCellScale_gₖ (t : Rˣ) : bigCellScale p (gₖ p t) = t := by
  unfold bigCellScale
  have h : (gₖ p t).property.unit = t⁻¹ := by
    apply Units.ext
    exact (gₖ p t).property.unit_spec
  rw [h, inv_inv]

omit [Fact p.Prime] in
/-- Bruhat decomposition over the finite depth-two ring on the unit locus. -/
theorem bigCellFactor (g : BruhatBigCell p) :
    let m := bigCellMatrix p g;
    let t := bigCellScale p g;
    m = upperMatrix p (m 0 0 * (t : R)) * bigCellMatrix p (gₖ p t) *
      upperMatrix p (m 1 1 * (t : R)) := by
  intro m t
  let a := m 0 0
  let b := m 0 1
  let c := m 1 0
  let d := m 1 1
  have hti : ((t⁻¹ : Rˣ) : R) = c := by
    dsimp [t, bigCellScale, c, m]
    rw [inv_inv]
    exact g.property.unit_spec
  have hct : c * (t : R) = 1 := hti ▸ t.inv_mul
  have htc : (t : R) * c = 1 := by rw [mul_comm]; exact hct
  have hdet : a*d - b*c = 1 := by
    have hg : m.det = 1 := g.val.property
    rw [Matrix.det_fin_two] at hg
    exact hg
  have hab : a*d*(t : R) - (t : R) = b := by
    calc
      _ = (a*d - 1) * (t : R) := by ring
      _ = (b*c) * (t : R) := by rw [show a*d-1=b*c by linear_combination hdet]
      _ = b := by rw [mul_assoc, hct, mul_one]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [upperMatrix, bigCellMatrix, gₖ, Matrix.mul_apply, Fin.sum_univ_two, hti]
  all_goals
    first
    | change a = (a*(t : R))*c
      rw [mul_assoc, htc, mul_one]
    | change b = ((a*(t : R))*c)*(d*(t : R)) + -(t : R)
      rw [mul_assoc a, htc, mul_one, ← mul_assoc, ← sub_eq_add_neg, hab]
    | change c = c
      rfl
    | change d = c*(d*(t : R))
      rw [← mul_assoc, mul_comm c d, mul_assoc, hct, mul_one]

def bigCellShellScalar (ν : k) (g : BruhatBigCell p) : ℂ :=
  eR (geomDigit p ν * (bigCellMatrix p g 0 0 + bigCellMatrix p g 1 1) *
    (bigCellScale p g : R))

/-- Entry of the shell compression after the upper shears have been evaluated. -/
def bigCellEntry (ν : k) (half : R) (g : BruhatBigCell p) (M L : Rˣ) : ℂ :=
  bigCellShellScalar p ν g * torusEntry p ν half (bigCellScale p g) M L

def bigCellZeroEntry (ν : k) (half : R) (g : BruhatBigCell p) (M L : Rˣ) : ℂ :=
  bigCellShellScalar p ν g * zeroEntry p ν half (bigCellScale p g) M L

theorem bigCellEntry_gₖ (ν : k) (half : R) (t M L : Rˣ) :
    bigCellEntry p ν half (gₖ p t) M L = torusEntry p ν half t M L := by
  unfold bigCellEntry bigCellShellScalar
  rw [bigCellScale_gₖ p t]
  have h₀ : bigCellMatrix p (gₖ p t) 0 0 = 0 := rfl
  have h₁ : bigCellMatrix p (gₖ p t) 1 1 = 0 := rfl
  simp [h₀, h₁]

theorem bigCellSynthesis_matrix (hp2 : p ≠ 2) (ν r₀ : k) (hν : ν ≠ 0)
    (hr₀ : r₀ ∉ lowPhaseImage p ν) (half : R) :
    (fun M L => ∑ t : Rˣ, liftedCosineCoeff p ν r₀ t * bigCellEntry p ν half (gₖ p t) M L) =
      (fun M L => (p : ℂ) * piZeroEntry p M L) := by
  funext M L
  simp only [bigCellEntry_gₖ]
  exact bigCellSynthesis p hp2 ν r₀ hν hr₀ half M L

theorem bigCellEntry_norm (hp2 : p ≠ 2) (ν : k) (half : R)
    (g : BruhatBigCell p) (M L : Rˣ) :
    ‖bigCellEntry p ν half g M L‖ ≤ 4/(p : ℝ)^2 := by
  unfold bigCellEntry bigCellShellScalar
  rw [norm_mul, norm_eR p, one_mul]
  exact torusEntry_norm p hp2 ν half _ M L

theorem bigCellZeroEntry_norm (hp2 : p ≠ 2) (ν : k) (half : R)
    (g : BruhatBigCell p) (M L : Rˣ) :
    ‖bigCellZeroEntry p ν half g M L‖ ≤ 2/(p : ℝ)^2 := by
  unfold bigCellZeroEntry bigCellShellScalar
  rw [norm_mul, norm_eR p, one_mul]
  exact zeroEntry_norm p hp2 ν half _ M L

private theorem mass_of_entry {G : Type*} [Fintype G] (c h : G → ℂ) {n α : ℝ}
    (hn : 0 < n) (hα : ∀ g, ‖h g‖ ≤ α/n)
    (hcomb : 0 ≤ α) (hsize : α ≠ 0) (ht : ℝ) (ht' : ht ≤ ‖∑ g, c g * h g‖) :
    ht * n / α ≤ ∑ g, ‖c g‖ := by
  have hb :
      ‖∑ g, c g * h g‖ ≤ (∑ g, ‖c g‖) * (α/n) := by
    calc
      ‖∑ g, c g * h g‖ ≤ ∑ g, ‖c g * h g‖ := norm_sum_le _ _
      _ ≤ (∑ g, ‖c g‖) * (α/n) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun g _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hα g) (norm_nonneg _)
  rw [div_le_iff₀ (lt_of_le_of_ne hcomb (Ne.symm hsize))]
  have h := (le_div_iff₀ hn).mp (by simpa [mul_div_assoc] using ht'.trans hb :
    ht ≤ (∑ g, ‖c g‖) * α / n)
  exact h

/-- A single diagonal test gives the universal coefficient budget. -/
theorem bigCellCoefficientMass (hp2 : p ≠ 2) (ν : k) (half : R)
    [Fintype (BruhatBigCell p)] (c : BruhatBigCell p → ℂ) (M : Rˣ) (ε₀ : ℝ)
    (hε : ‖1 - ∑ g, c g * bigCellEntry p ν half g M M‖ ≤ ε₀) :
    (1 - ε₀) * (p : ℝ)^2 / 4 ≤ ∑ g, ‖c g‖ := by
  have hp : 0 < (p : ℝ)^2 := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) 2
  refine mass_of_entry c (fun g => bigCellEntry p ν half g M M) hp
    (fun g => bigCellEntry_norm p hp2 ν half g M M) (by norm_num) (by norm_num) _ ?_
  let z := ∑ g, c g * bigCellEntry p ν half g M M
  have hz := norm_add_le ((1 : ℂ) - z) z
  rw [sub_add_cancel, norm_one] at hz
  change ‖1 - z‖ ≤ ε₀ at hε
  linarith

/-- The exact ambient zero synthesis has the stronger one-diagonal budget. -/
theorem bigCellExactZeroMass (hp2 : p ≠ 2) (ν : k) (half : R)
    [Fintype (BruhatBigCell p)] (c : BruhatBigCell p → ℂ) (M : Rˣ)
    (hs : (∑ g, c g * bigCellZeroEntry p ν half g M M) = 1) :
    (p : ℝ)^2 / 2 ≤ ∑ g, ‖c g‖ := by
  have hp : 0 < (p : ℝ)^2 := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) 2
  simpa only [one_mul] using mass_of_entry c
    (fun g => bigCellZeroEntry p ν half g M M) hp
    (fun g => bigCellZeroEntry_norm p hp2 ν half g M M) (by norm_num) (by norm_num) 1
    (by rw [hs, norm_one])

theorem torusEntry_eq_kloosterman_one (hp2 : p ≠ 2) (ν : k) (half : R)
    (hhalf : 2*half = 1) (M L : Rˣ) :
    torusEntry p ν half 1 M L = ((p : ℂ)^4)⁻¹ *
      (geomKloosterman p (-1) (-((M : R)*(L : R))) *
        geomKloosterman p (-1) (-((geomDigit p ν - (M : R))*(geomDigit p ν - (L : R))))) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hnorm : ((p : ℂ)^4)⁻¹ * (p : ℂ)^2 = ((p : ℂ)^2)⁻¹ := by
    field_simp
  rw [geom_two_plane_stationary_product p hp2 _ _ _ half (geom_reduce_digit p ν) hhalf,
    ← mul_assoc, hnorm]
  unfold torusEntry highEntry zeroEntry
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : (x : R)^2 = (M : R)*(L : R)
  · have h := (geom_shifted_root_phases p (M : R) (L : R) half x ν hhalf).2
    simp only [hx, ite_true, Units.val_one, one_mul, reduceSlot, map_one, samePhase, oppositePhase]
    rw [show (x : R) - geomShiftedRoot p (geomDigit p ν) (M : R) (L : R) half x =
        (x : R) - ((x : R) - geomDigit p ν * ((M : R) + (L : R)) * half * ((x⁻¹ : Rˣ) : R))
      from rfl, h, geom_digit_stdChar]
  · simp [hx]

theorem scale_kloosterman (t : Rˣ) (D : R) :
    geomKloosterman p (-(t : R)) (-((t : R)*D)) =
      geomKloosterman p (-1) (-((t : R)^2*D)) := by
  unfold geomKloosterman
  apply Fintype.sum_equiv (Equiv.mulLeft t)
  intro x
  congr 1
  change -(t : R)*(x : R) + (-((t : R)*D))*((x⁻¹ : Rˣ) : R) =
    (-1 : R)*((t*x : Rˣ) : R) + (-((t : R)^2*D))*((((t*x)⁻¹ : Rˣ) : R))
  rw [mul_inv_rev, Units.val_mul, Units.val_mul]
  have h : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := t.mul_inv
  linear_combination ((t : R)*D*((x⁻¹ : Rˣ) : R)) * h

private theorem scaled_kloosterman_stationary (hp2 : p ≠ 2) (t : Rˣ) (D : R) :
    geomKloosterman p (-(t : R)) (-((t : R)*D)) =
      (p : ℂ)*∑ x : Rˣ,
        if (x : R)^2 = D then eR (-2 * (t : R) * (x : R)) else 0 := by
  rw [scale_kloosterman p t D, geom_kloosterman_stationary p hp2]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft t⁻¹)
  intro y
  change (if (y : R)^2 = (t : R)^2*D then eR (-2*(y : R)) else 0) =
    if ((t⁻¹*y : Rˣ) : R)^2 = D then eR (-2*(t : R)*((t⁻¹*y : Rˣ) : R)) else 0
  have hmul : (t : R)*((t⁻¹*y : Rˣ) : R) = (y : R) := by
    rw [Units.val_mul, ← mul_assoc, t.mul_inv, one_mul]
  have hr : (y : R)^2 = (t : R)^2*D ↔ ((t⁻¹*y : Rˣ) : R)^2 = D := by
    rw [← hmul, mul_pow]
    exact (t.isUnit.pow 2).mul_right_inj
  by_cases hy : (y : R)^2 = (t : R)^2*D
  · rw [ite_eq_left hy, ite_eq_left (hr.mp hy)]
    rw [mul_assoc, hmul]
  · rw [ite_eq_right hy, ite_eq_right (fun h => hy (hr.mpr h))]

private theorem scaled_kloosterman_at_square (hp2 : p ≠ 2) (t y : Rˣ) :
    geomKloosterman p (-(t : R)) (-((t : R)*(y : R)^2)) =
      (p : ℂ)*(eR (-2*(t : R)*(y : R)) + eR (2*(t : R)*(y : R))) := by
  rw [scaled_kloosterman_stationary p hp2,
    sum_units_of_two_roots p hp2 _ (fun x => eR (-2*(t : R)*(x : R))) y rfl]
  simp only [Units.val_neg]
  rw [show (-2 : R)*(t : R)*-(y : R) = 2*(t : R)*(y : R) by ring]

/-- The scaled Bruhat entry equals the product of the two scaled Kloosterman sums. -/
theorem torusEntry_eq_kloosterman (hp2 : p ≠ 2) (ν : k) (half : R)
    (hhalf : 2*half = 1) (t M L : Rˣ) :
    torusEntry p ν half t M L = ((p : ℂ)^4)⁻¹ *
      (geomKloosterman p (-(t : R)) (-((t : R)*((M : R)*(L : R)))) *
        geomKloosterman p (-(t : R))
          (-((t : R)*((geomDigit p ν - (M : R))*(geomDigit p ν - (L : R)))))) := by
  let D := (M : R)*(L : R)
  let D' := (geomDigit p ν-(M : R))*(geomDigit p ν-(L : R))
  change torusEntry p ν half t M L = ((p : ℂ)^4)⁻¹ *
    (geomKloosterman p (-(t : R)) (-((t : R)*D)) *
      geomKloosterman p (-(t : R)) (-((t : R)*D')))
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [scaled_kloosterman_stationary p hp2 t D]
  unfold torusEntry highEntry zeroEntry
  have hsum (f : Rˣ → ℂ) (z : ℂ) :
      ((p : ℂ)^4)⁻¹ * (((p : ℂ)* ∑ x, f x)*z) =
        ∑ x, ((p : ℂ)^4)⁻¹ * (p : ℂ) * (f x*z) := by
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [← mul_add, ← Finset.sum_add_distrib, hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : (x : R)^2 = D
  · have hD : (x : R)^2 = (M : R)*(L : R) := hx
    obtain ⟨hsq, _, hunit⟩ := geom_shifted_depth_two_root p (geomDigit p ν)
      (M : R) (L : R) half x hhalf (geom_reduce_digit p ν) hD
    let y : Rˣ := hunit.unit
    have hy : (y : R) = geomShiftedRoot p (geomDigit p ν) (M : R) (L : R) half x := IsUnit.unit_spec _
    have hy₂ : (y : R)^2 = D' := by rw [hy]; exact hsq
    simp only [hD, ite_true]
    rw [ite_eq_left (show (M : R)*(L : R) = D from rfl)]
    rw [← hy₂, scaled_kloosterman_at_square p hp2]
    have hphase : -2*((x : R) - (y : R)) = geomDigit p (oppositePhase p ν half M L x) := by
      rw [hy]
      exact (geom_shifted_root_phases p (M : R) (L : R) half x ν hhalf).2
    have hplus : (t : R)*samePhase p ν half M L x =
        -2*(t : R)*(x : R) + -2*(t : R)*(y : R) := by
      unfold samePhase
      rw [← hy]
      ring
    have hminus : geomDigit p (reduceSlot p t * oppositePhase p ν half M L x) =
        -2*(t : R)*(x : R) + 2*(t : R)*(y : R) := by
      unfold reduceSlot
      rw [← geom_digit_mul p (t : R), ← hphase]
      ring
    rw [hplus, ← geom_digit_stdChar p (reduceSlot p t * oppositePhase p ν half M L x),
      hminus, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    field_simp
  · have hD : ¬(x : R)^2 = (M : R)*(L : R) := hx
    simp [hx, hD]

omit [Fact p.Prime] in
private theorem samePhase_neg (ν : k) (half : R) (M L x : Rˣ) :
    samePhase p ν half M L (-x) = -samePhase p ν half M L x := by
  have hx : (((-x)⁻¹ : Rˣ) : R) = -((x⁻¹ : Rˣ) : R) := by
    apply Units.inv_eq_of_mul_eq_one_left
    rw [Units.val_neg, neg_mul_neg, x.inv_mul]
  unfold samePhase geomShiftedRoot
  rw [hx, Units.val_neg]
  ring

omit [Fact p.Prime] in
private theorem shifted_sum_square (ν : k) (half : R) (hhalf : 2*half = 1)
    (M L x : Rˣ) (hx : (x : R)^2 = (M : R)*(L : R)) :
    ((x : R) + geomShiftedRoot p (geomDigit p ν) (M : R) (L : R) half x)^2 =
      (2*(M : R)-geomDigit p ν)*(2*(L : R)-geomDigit p ν) := by
  let d := geomDigit p ν * ((M : R)+(L : R)) * half * ((x⁻¹ : Rˣ) : R)
  have hd : 2*(x : R)*d = geomDigit p ν*((M : R)+(L : R)) := by
    calc
      _ = geomDigit p ν * ((M : R)+(L : R)) * (2*half) *
          ((x : R) * ((x⁻¹ : Rˣ) : R)) := by dsimp [d]; ring
      _ = _ := by rw [hhalf, x.mul_inv, mul_one, mul_one]
  have hd₂ : d^2 = 0 := by simp [d, mul_pow, geom_digit_sq]
  change ((x : R)+((x : R)-d))^2 = _
  linear_combination 4 * hx - 2 * hd + hd₂ - geom_digit_sq p ν

private theorem shifted_sum_unit (hp2 : p ≠ 2) (ν : k) (half : R) (M L x : Rˣ) :
    IsUnit ((x : R) + geomShiftedRoot p (geomDigit p ν) (M : R) (L : R) half x) := by
  apply (geom_isUnit_iff_reduce_ne_zero p _).mpr
  have hred : geomReduce p (geomShiftedRoot p (geomDigit p ν) (M : R) (L : R) half x) =
      geomReduce p (x : R) := by simp [geomShiftedRoot, geom_reduce_digit]
  rw [map_add, hred, ← two_mul]
  exact mul_ne_zero (geom_two_ne_zero p hp2) (reduceSlot_ne_zero p x)

/-- The same-sign branch agrees at shifted-product collisions with unit roots. -/
theorem highEntry_equal_of_shifted_product (hp2 : p ≠ 2) (ν : k) (half : R)
    (hhalf : 2*half = 1) (t M L M' L' x y : Rˣ)
    (hx : (x : R)^2 = (M : R)*(L : R))
    (hy : (y : R)^2 = (M' : R)*(L' : R))
    (hs : (2*(M : R)-geomDigit p ν)*(2*(L : R)-geomDigit p ν) =
        (2*(M' : R)-geomDigit p ν)*(2*(L' : R)-geomDigit p ν)) :
    highEntry p ν half t M L = highEntry p ν half t M' L' := by
  unfold highEntry
  rw [sum_units_of_two_roots p hp2 _ _ x hx, sum_units_of_two_roots p hp2 _ _ y hy,
    samePhase_neg p ν half M L x, samePhase_neg p ν half M' L' y]
  let X := (x : R)+geomShiftedRoot p (geomDigit p ν) (M : R) (L : R) half x
  let Y := (y : R)+geomShiftedRoot p (geomDigit p ν) (M' : R) (L' : R) half y
  have hxy : X^2 = Y^2 :=
    (shifted_sum_square p ν half hhalf M L x hx).trans
      (hs.trans (shifted_sum_square p ν half hhalf M' L' y hy).symm)
  rcases geom_unit_square_roots_eq_or_eq_neg p hp2 X Y
      (shifted_sum_unit p hp2 ν half M' L' y) hxy with h | h
  · change ((p : ℂ)^2)⁻¹ * (eR ((t : R)*(-2*X))+eR ((t : R)*(-(-2*X)))) =
      ((p : ℂ)^2)⁻¹ * (eR ((t : R)*(-2*Y))+eR ((t : R)*(-(-2*Y))))
    rw [h]
  · change ((p : ℂ)^2)⁻¹ * (eR ((t : R)*(-2*X))+eR ((t : R)*(-(-2*X)))) =
      ((p : ℂ)^2)⁻¹ * (eR ((t : R)*(-2*Y))+eR ((t : R)*(-(-2*Y))))
    rw [h, show (-2 : R)*(-Y) = -(-2*Y) by ring, neg_neg]
    rw [add_comm]

theorem unit_of_small_translate (h : 11 ≤ p) (i : ℕ) (hi : 0 < i) (hi' : i ≤ 8) :
    IsUnit ((p : R) + (i : R)) := by
  apply (geom_isUnit_iff_reduce_ne_zero p _).mpr
  rw [map_add, map_natCast, map_natCast, ZMod.natCast_self, zero_add]
  intro hz
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt (by omega : i < p), ZMod.val_zero] at hv
  omega

def witnessSlot (h : 11 ≤ p) (i : ℕ) (hi : 0 < i) (hi' : i ≤ 8) : Rˣ :=
  (unit_of_small_translate p h i hi hi').unit

@[simp] theorem witnessSlot_val (h : 11 ≤ p) (i : ℕ) (hi : 0 < i) (hi' : i ≤ 8) :
    (witnessSlot p h i hi hi' : R) = (p : R) + i := IsUnit.unit_spec _

/-- The two actual odd short witnesses have identical same-sign entries. -/
theorem shiftedHighWitness (h : 11 ≤ p) (half : R) (hhalf : 2*half = 1) (t : Rˣ) :
    let M₂ := witnessSlot p h 2 (by decide) (by decide);
    let M₄ := witnessSlot p h 4 (by decide) (by decide);
    let M₈ := witnessSlot p h 8 (by decide) (by decide);
    highEntry p 2 half t M₄ M₄ = highEntry p 2 half t M₂ M₈ := by
  intro M₂ M₄ M₈
  have hp2 : p ≠ 2 := by omega
  let M : R := (M₂ : R)
  let L : R := (M₈ : R)
  have hM : M = (p : R)+2 := witnessSlot_val p h 2 (by decide) (by decide)
  have hL : L = (p : R)+8 := witnessSlot_val p h 8 (by decide) (by decide)
  have hcrit : (geomReduce p (4 : R))^2 = geomReduce p (M * L) := by
    rw [hM, hL]
    simp [map_ofNat]
    norm_num
  have h₂ : (2 : k)*geomReduce p (4 : R) ≠ 0 := by
    rw [map_ofNat]
    have h4 : (4 : k) ≠ 0 := by
      intro hf
      have hv := congrArg ZMod.val hf
      change ((4 : ℕ) : k).val = (0 : k).val at hv
      rw [ZMod.val_natCast_of_lt (by omega : 4 < p), ZMod.val_zero] at hv
      omega
    exact mul_ne_zero (geom_two_ne_zero p hp2) h4
  obtain ⟨u, hu, -⟩ := geom_square_root_unique_digit p (4 : R) (M * L) hcrit h₂
  have hU : IsUnit ((4 : R)+geomDigit p u) := by
    apply (geom_isUnit_iff_reduce_ne_zero p _).mpr
    rw [map_add, geom_reduce_digit, add_zero]
    exact (mul_ne_zero_iff.mp h₂).2
  let y := hU.unit
  have hy : (y : R)^2 = M * L := by
    rw [show (y : R) = (4 : R)+geomDigit p u from hU.unit_spec]
    exact hu
  apply highEntry_equal_of_shifted_product p hp2 2 half hhalf t M₄ M₄ M₂ M₈ M₄ y
    (by ring) hy
  dsimp [M₂, M₄, M₈]
  simp only [witnessSlot_val]
  rw [show geomDigit p (2 : k) = (p : R) * (2 : R) from geom_digit_natCast p 2]
  ring

private theorem roots_of_same_low (hp2 : p ≠ 2) (M L : Rˣ)
    (h : reduceSlot p M = reduceSlot p L) : ∃ x : Rˣ, (x : R)^2 = (M : R)*(L : R) := by
  have hcrit : (geomReduce p (M : R))^2 = geomReduce p ((M : R)*(L : R)) := by
    rw [map_mul, show geomReduce p (L : R) = geomReduce p (M : R) from h.symm, pow_two]
  have h₂ : (2 : k)*geomReduce p (M : R) ≠ 0 :=
    mul_ne_zero (geom_two_ne_zero p hp2) (reduceSlot_ne_zero p M)
  obtain ⟨u,hu,-⟩ := geom_square_root_unique_digit p (M : R) _ hcrit h₂
  have hU : IsUnit ((M : R)+geomDigit p u) := by
    apply (geom_isUnit_iff_reduce_ne_zero p _).mpr
    simpa only [map_add, geom_reduce_digit, add_zero, reduceSlot] using reduceSlot_ne_zero p M
  refine ⟨hU.unit, ?_⟩
  rw [show (hU.unit : R) = (M : R)+geomDigit p u from hU.unit_spec]
  exact hu

private theorem high_same_fibre_uses_sum (hp2 : p ≠ 2) (ν : k) (half : R)
    (hhalf : 2*half = 1) (t : Rˣ) (a : kˣ) (u v : k) :
    highEntry p ν half t (geomUnitLiftDigit p a u) (geomUnitLiftDigit p a v) =
      highEntry p ν half t (geomUnitLiftDigit p a 0) (geomUnitLiftDigit p a (u+v)) := by
  have hsame (i j : k) :
      reduceSlot p (geomUnitLiftDigit p a i) = reduceSlot p (geomUnitLiftDigit p a j) := by
    simp only [reduceSlot, geom_reduce_unit_lift]
  obtain ⟨x,hx⟩ := roots_of_same_low p hp2 _ _ (hsame u v)
  obtain ⟨y,hy⟩ := roots_of_same_low p hp2 _ _ (hsame 0 (u+v))
  apply highEntry_equal_of_shifted_product p hp2 ν half hhalf t _ _ _ _ x y hx hy
  simp only [geom_unit_lift_val, geom_digit_add, geom_digit_zero, add_zero]
  have h : geomDigit p u * geomDigit p v = 0 := by
    rw [geom_digit_mul, geom_reduce_digit, zero_mul, geom_digit_zero]
  linear_combination 4*h

private theorem high_diagonal_sum_zero (hp2 : p ≠ 2) (α : kˣ) (f : k → ℂ) :
    (∑ u : k, ∑ v : k, ek (-((α : k)*u)) * f (u+v) * ek ((α : k)*v)) = 0 := by
  have hsum (u : k) :
      (∑ v : k, ek (-((α : k)*u)) * f (u+v) * ek ((α : k)*v)) =
      ∑ r : k, ek (u*(-2*(α : k))) * (f r * ek ((α : k)*r)) := by
    apply Fintype.sum_equiv (Equiv.addLeft u)
    intro v
    change _ = ek (u*(-2*(α : k))) * (f (u+v)*ek ((α : k)*(u+v)))
    calc
      _ = ek (-(α : k)*u+(α : k)*v)*f (u+v) := by
        rw [AddChar.map_add_eq_mul, neg_mul]
        ring
      _ = ek (u*(-2*(α : k))+(α : k)*(u+v))*f (u+v) := by
        rw [show -(α : k)*u+(α : k)*v = u*(-2*(α : k))+(α : k)*(u+v) by ring]
      _ = _ := by rw [AddChar.map_add_eq_mul]; ring
  simp_rw [hsum, ← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_low_exp p]
  have h : -2*(α : k) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (geom_two_ne_zero p hp2)) α.ne_zero
  rw [ite_eq_right h, zero_mul]

/-- Same-sign Bruhat block in the nonzero digit Fourier basis. -/
def highDigitMatrix (ν : k) (half : R) (g : BruhatBigCell p) :
    Matrix (kˣ × kˣ) (kˣ × kˣ) ℂ :=
  fun i j => bigCellShellScalar p ν g * ((p : ℂ)⁻¹ *
    ∑ u : k, ∑ v : k, ek (-((i.2 : k)*u)) *
      highEntry p ν half (bigCellScale p g) (geomUnitLiftDigit p i.1 u)
        (geomUnitLiftDigit p j.1 v) * ek ((j.2 : k)*v))

theorem bigCellHighDiag (hp2 : p ≠ 2) (ν : k) (half : R) (hhalf : 2*half = 1)
    (g : BruhatBigCell p) (i : kˣ × kˣ) : highDigitMatrix p ν half g i i = 0 := by
  unfold highDigitMatrix
  let f (u v : k) := highEntry p ν half (bigCellScale p g) (geomUnitLiftDigit p i.1 u)
    (geomUnitLiftDigit p i.1 v)
  change bigCellShellScalar p ν g * ((p : ℂ)⁻¹ *
    ∑ u : k, ∑ v : k, ek (-((i.2 : k)*u)) * f u v * ek ((i.2 : k)*v)) = _
  have hs : (∑ u : k, ∑ v : k, ek (-((i.2 : k)*u)) * f u v * ek ((i.2 : k)*v)) =
      ∑ u : k, ∑ v : k, ek (-((i.2 : k)*u)) * f 0 (u+v) * ek ((i.2 : k)*v) := by
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    have hf : f u v = f 0 (u+v) := high_same_fibre_uses_sum p hp2 ν half hhalf
      (bigCellScale p g) i.1 u v
    rw [hf]
  rw [hs, high_diagonal_sum_zero p hp2, mul_zero, mul_zero]

theorem shortHighEntryError {c : ℂ} {K : ℝ} {ε : ℝ}
    (hd : ‖(K : ℂ) - c‖ ≤ ε) (ho : ‖c‖ ≤ ε) (hK : 0 ≤ K) : K/2 ≤ ε := by
  have h := norm_add_le ((K : ℂ)-c) c
  rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hK] at h
  linarith

private theorem average_char_eq_cos (a : ℤ) :
    (ek (a : k) + ek (-(a : k))) / 2 =
      (Real.cos (2 * Real.pi * (a : ℝ) / (p : ℝ)) : ℂ) := by
  rw [← Int.cast_neg, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, Complex.ofReal_cos,
    Complex.cos]
  push_cast
  congr 2 <;> apply congrArg Complex.exp <;> ring

/-- The finite character formula agrees with the two real cosines for any integer lifts. -/
theorem cosineCoeff_integer (ν r₀ a : ℤ) :
    cosineCoeff p (ν : k) (r₀ : k) (a : k) =
      ((Real.cos (2 * Real.pi * (2 * (ν : ℝ) * (a : ℝ)) / (p : ℝ)) -
        Real.cos (2 * Real.pi * ((r₀ : ℝ) * (a : ℝ)) / (p : ℝ))) : ℂ) := by
  unfold cosineCoeff
  rw [show (2 : k)*(ν : k)*(a : k) = ((2*ν*a : ℤ) : k) by push_cast; rfl,
    ← Int.cast_mul]
  rw [show ∀ A B C D : ℂ, (A+B-C-D)/2 = (A+B)/2 - (C+D)/2 by intros; ring]
  rw [average_char_eq_cos p (2*ν*a), average_char_eq_cos p (r₀*a)]
  push_cast
  rfl

private def tangentChange (hp2 : p ≠ 2) (a d : k) (ha : a ≠ 0) : k × k ≃ k × k where
  toFun x := (x.1-x.2, d-a*(x.1+x.2))
  invFun y := ((y.1+(d-y.2)/a)/2, ((d-y.2)/a-y.1)/2)
  left_inv x := by
    have htwo := geom_two_ne_zero p hp2
    apply Prod.ext <;> dsimp <;> field_simp <;> ring
  right_inv y := by
    have htwo := geom_two_ne_zero p hp2
    apply Prod.ext <;> dsimp <;> field_simp <;> ring

/-- Exact phase sum for the two tangent constraints in the lower shear. -/
theorem lowerShearTangentSum (hp2 : p ≠ 2) (s a : kˣ) (d : k) :
    (∑ x : k × k, ek (((s⁻¹ : kˣ) : k)*((x.1-x.2)*(d-(a : k)*(x.1+x.2))))) = (p : ℂ) := by
  classical
  let F : k × k → ℂ := fun xy => ek (((s⁻¹ : kˣ) : k)*(xy.1*xy.2))
  change (∑ x : k × k, F (tangentChange p hp2 (a : k) d a.ne_zero x)) = _
  rw [(tangentChange p hp2 (a : k) d a.ne_zero).sum_comp, Fintype.sum_prod_type]
  calc
    (∑ x : k, ∑ y : k, F (x,y)) = ∑ x : k, if x = 0 then (p : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [F]
      simp_rw [show ∀ y : k, ((s⁻¹ : kˣ) : k)*(x*y) =
        y * (((s⁻¹ : kˣ) : k)*x) by intro y; ring]
      rw [sum_low_exp p]
      simp only [mul_eq_zero, or_iff_right (s⁻¹).ne_zero]
    _ = (p : ℂ) := by simp

/-- The slot kernel of the lower shear in tangent coordinates. -/
def lowerShearEntry (s : kˣ) (M L : Rˣ) : ℂ :=
  if reduceSlot p M = reduceSlot p L then
    let a : kˣ := Units.map (geomReduce p).toMonoidHom M
    let d := ((geomDigits p).symm ((L : R) - (M : R))).2
    ((p : ℂ)^2)⁻¹ * (∑ x : k × k,
      ek (((s⁻¹ : kˣ) : k)*((x.1-x.2)*(d-(a : k)*(x.1+x.2)))))
  else 0

theorem lowerCongruenceShear (hp2 : p ≠ 2) (s : kˣ) (M L : Rˣ) :
    lowerShearEntry p s M L = piZeroEntry p M L := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  unfold lowerShearEntry piZeroEntry
  split_ifs
  · dsimp only
    rw [lowerShearTangentSum p hp2]
    field_simp
  · rfl

open scoped Matrix.Norms.L2Operator

private theorem entry_le_l2OpNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (i j : ι) : ‖A i j‖ ≤ ‖A‖ := by
  let v : EuclideanSpace ℂ ι := EuclideanSpace.single j 1
  let w : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm (Matrix.mulVec A v)
  have hv : ‖v‖ = 1 := by
    change ‖EuclideanSpace.single j (1 : ℂ)‖ = _
    simp [EuclideanSpace.single]
  have hw : w i = A i j := by
    change (Matrix.mulVec A (Pi.single j (1 : ℂ))) i = _
    rw [Matrix.mulVec_single_one]
    rfl
  calc
    ‖A i j‖ = ‖w i‖ := by rw [hw]
    _ ≤ ‖w‖ := PiLp.norm_apply_le w i
    _ ≤ ‖A‖ := by
      simpa only [hv, mul_one] using A.l2_opNorm_mulVec v

/-- An operator-norm test on any slot submatrix containing the tested diagonal. -/
def bigCellSubmatrixSum (ν : k) (half : R) [Fintype (BruhatBigCell p)]
    (c : BruhatBigCell p → ℂ) {ι : Type*} (slot : ι → Rˣ) : Matrix ι ι ℂ :=
  fun i j => ∑ g, c g * bigCellEntry p ν half g (slot i) (slot j)

theorem bigCellCoefficientMass_op (hp2 : p ≠ 2) (ν : k) (half : R)
    [Fintype (BruhatBigCell p)] (c : BruhatBigCell p → ℂ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) (slot : ι → Rˣ) (ε₀ : ℝ)
    (hε : ‖(1 : Matrix ι ι ℂ) - bigCellSubmatrixSum p ν half c slot‖ ≤ ε₀) :
    (1 - ε₀)*(p : ℝ)^2/4 ≤ ∑ g, ‖c g‖ := by
  apply bigCellCoefficientMass p hp2 ν half c (slot j) ε₀
  have h := (entry_le_l2OpNorm ((1 : Matrix ι ι ℂ) -
    bigCellSubmatrixSum p ν half c slot) j j).trans hε
  simpa only [Matrix.sub_apply, Matrix.one_apply_eq, bigCellSubmatrixSum] using h

/-- Exact coefficient bound when the synthesized zero matrix is the full projection. -/
theorem bigCellExactZeroMass_matrix (hp2 : p ≠ 2) (ν : k) (half : R)
    [Fintype (BruhatBigCell p)] (c : BruhatBigCell p → ℂ)
    (h : (fun i j : Rˣ => ∑ g, c g * bigCellZeroEntry p ν half g i j) =
      fun i j : Rˣ => (p : ℂ) * piZeroEntry p i j) :
    (p : ℝ)^2/2 ≤ ∑ g, ‖c g‖ := by
  apply bigCellExactZeroMass p hp2 ν half c 1
  have h' := congrFun (congrFun h 1) 1
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simpa only [piZeroEntry, ite_true, mul_inv_cancel₀ hp0] using h'

theorem bigCellAmbientHighDistance (hp2 : p ≠ 2) (ν : k) (half : R) (hhalf : 2*half = 1)
    [Fintype (BruhatBigCell p)] (c : BruhatBigCell p → ℂ) :
    1 ≤ ‖(1 : Matrix (kˣ × kˣ) (kˣ × kˣ) ℂ) -
      ∑ g, c g • highDigitMatrix p ν half g‖ := by
  let j : kˣ × kˣ := (1,1)
  have h := entry_le_l2OpNorm ((1 : Matrix (kˣ × kˣ) (kˣ × kˣ) ℂ) -
      ∑ g, c g • highDigitMatrix p ν half g) j j
  simpa [Matrix.sum_apply, Matrix.smul_apply, bigCellHighDiag p hp2 ν half hhalf] using h

/-- A unit slot with one of the odd representatives below \(2p\). -/
def ShortUnitSlot (p : ℕ) :=
  {M : (ZMod (p^2))ˣ // Odd ((M : ZMod (p^2)).val) ∧ (M : ZMod (p^2)).val < 2*p}

noncomputable instance : Fintype (ShortUnitSlot p) := by
  unfold ShortUnitSlot
  exact Fintype.ofFinite _
noncomputable instance : DecidableEq (ShortUnitSlot p) := Classical.decEq _

private theorem witnessSlot_val_nat (h : 11 ≤ p) (i : ℕ) (hi : 0 < i) (hi' : i ≤ 8) :
    (witnessSlot p h i hi hi' : R).val = p+i := by
  rw [witnessSlot_val, ← Nat.cast_add]
  have hlt : p+i < 2*p := by omega
  have hle : 2*p ≤ p^2 := by
    simpa only [pow_two, Nat.mul_comm 2 p] using Nat.mul_le_mul_left p (by omega : 2≤p)
  exact ZMod.val_natCast_of_lt (hlt.trans_le hle)

private def witnessShort (h : 11 ≤ p) (i : ℕ) (hi : 0 < i) (hi' : i ≤ 8) (he : Even i) :
    ShortUnitSlot p := by
  refine ⟨witnessSlot p h i hi hi', ?_⟩
  rw [witnessSlot_val_nat p h i hi hi']
  exact ⟨((Fact.out : p.Prime).odd_of_ne_two (by omega)).add_even he, by omega⟩

def shortHighMatrix (half : R) (g : BruhatBigCell p) :
    Matrix (ShortUnitSlot p) (ShortUnitSlot p) ℂ :=
  fun M L => bigCellShellScalar p 2 g * highEntry p 2 half (bigCellScale p g) M.val L.val

/-- Coefficient-independent obstruction on the actual odd short slot matrix. -/
theorem shortHighDistance (h : 11 ≤ p) (half : R) (hhalf : 2*half = 1)
    [Fintype (BruhatBigCell p)] (c : BruhatBigCell p → ℂ) :
    (1-(p : ℝ)⁻¹)/2 ≤ ‖(1-(p : ℂ)⁻¹) • (1 : Matrix (ShortUnitSlot p) (ShortUnitSlot p) ℂ) -
        ∑ g, c g • shortHighMatrix p half g‖ := by
  let M₂ := witnessShort p h 2 (by decide) (by decide) (by decide)
  let M₄ := witnessShort p h 4 (by decide) (by decide) (by decide)
  let M₈ := witnessShort p h 8 (by decide) (by decide) (by decide)
  let B : Matrix (ShortUnitSlot p) (ShortUnitSlot p) ℂ := ∑ g, c g • shortHighMatrix p half g
  let A : Matrix (ShortUnitSlot p) (ShortUnitSlot p) ℂ := (1-(p : ℂ)⁻¹) • 1 - B
  have hne : M₂ ≠ M₈ := by
    intro he
    have hval := congrArg (fun M : ShortUnitSlot p => ((M.val : R)).val) he
    change (witnessSlot p h 2 (by decide) (by decide) : R).val =
      (witnessSlot p h 8 (by decide) (by decide) : R).val at hval
    rw [witnessSlot_val_nat, witnessSlot_val_nat] at hval
    omega
  have hB : B M₄ M₄ = B M₂ M₈ := by
    simp only [B, Matrix.sum_apply, Matrix.smul_apply, shortHighMatrix]
    apply Finset.sum_congr rfl
    intro g _
    rw [show highEntry p 2 half (bigCellScale p g) M₄.val M₄.val =
      highEntry p 2 half (bigCellScale p g) M₂.val M₈.val by
        exact shiftedHighWitness p h half hhalf (bigCellScale p g)]
  have hd := entry_le_l2OpNorm A M₄ M₄
  have ho := entry_le_l2OpNorm A M₂ M₈
  have hK : 0 ≤ 1-(p : ℝ)⁻¹ := by
    have h₁ : 1 ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    rwa [sub_nonneg, inv_le_one₀ (by positivity)]
  apply shortHighEntryError (c := B M₄ M₄) (K := 1-(p : ℝ)⁻¹) _ _ hK
  · simpa only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv,
      Complex.ofReal_natCast] using hd
  · simpa [A, Matrix.sub_apply, Matrix.one_apply_ne hne, ←hB] using ho

end
end FareyGoldbach.ModP2SeesawSupercontraction.Bruhat

namespace FareyGoldbach.ModP2SeesawSupercontraction.Bruhat

open scoped BigOperators
open FareyGoldbach.ModP2SeesawSupercontraction.Core
noncomputable section
set_option maxHeartbeats 1200000

variable (p : ℕ) [Fact p.Prime]
local notation "R" => ZMod (p ^ 2)
local notation "k" => ZMod p
local notation "eR" => (ZMod.stdAddChar : AddChar R ℂ)

theorem exists_outside_lowPhaseImage (ν : k) : ∃ r₀ : k, r₀ ∉ lowPhaseImage p ν := by
  classical
  by_contra! h
  have hs : Function.Surjective (fun z : kˣ =>
      -ν*((z : k)+((z⁻¹ : kˣ) : k))) := h
  have hc := Fintype.card_le_of_surjective _ hs
  rw [Fintype.card_units, ZMod.card] at hc
  have hp := (Fact.out : p.Prime).pos
  omega

theorem cosineCoeff_norm_le_two (ν r₀ a : k) : ‖cosineCoeff p ν r₀ a‖ ≤ 2 := by
  let e : AddChar k ℂ := ZMod.stdAddChar
  have hn (x : k) : ‖e x‖ = 1 := by
    change ‖ZMod.stdAddChar x‖ = 1
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  unfold cosineCoeff
  change ‖(e (2*ν*a) + e (-(2*ν*a)) - e (r₀*a) - e (-(r₀*a))) / 2‖ ≤ 2
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ ‖e (2*ν*a) + e (-(2*ν*a)) - e (r₀*a)‖ + ‖e (-(r₀*a))‖ := norm_sub_le _ _
    _ ≤ (‖e (2*ν*a) + e (-(2*ν*a))‖ + ‖e (r₀*a)‖) + ‖e (-(r₀*a))‖ := by
      exact add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ((‖e (2*ν*a)‖ + ‖e (-(2*ν*a))‖) + ‖e (r₀*a)‖) + ‖e (-(r₀*a))‖ := by
      exact add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ = _ := by simp only [hn]; norm_num

theorem bigCellSynthesis_coeffMass_upper (ν r₀ : k) :
    (∑ t : Rˣ, ‖liftedCosineCoeff p ν r₀ t‖) ≤ 2 * (p : ℝ) * ((p : ℝ)-1) := by
  have hcard := Fintype.card_congr (geomUnitDigits p)
  rw [Fintype.card_prod, Fintype.card_units, ZMod.card] at hcard
  calc
    _ ≤ ∑ _t : Rˣ, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro t _
      exact cosineCoeff_norm_le_two p ν r₀ (reduceSlot p t)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, ← hcard]
      have hp : 1 ≤ p := (Fact.out : p.Prime).pos
      simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub hp]
      ring

private theorem shortLow_injective (hodd : Odd p) :
    Function.Injective (fun M : ShortUnitSlot p => reduceSlot p M.val) := by
  intro x y h
  apply Subtype.ext
  apply Units.ext
  apply (ZMod.val_injective (p^2))
  let n := ((x.val : R)).val
  let m := ((y.val : R)).val
  change n=m
  change reduceSlot p x.val = reduceSlot p y.val at h
  have hv (z : Rˣ) : (reduceSlot p z).val = ((z : R)).val % p := by
    simpa only [reduceSlot, geomReduce, ZMod.castHom_apply, ← ZMod.natCast_val] using
      (ZMod.val_natCast p ((z : R)).val)
  have hmod : n%p=m%p := by
    change ((x.val : R)).val % p = ((y.val : R)).val % p
    rw [← hv, ← hv, h]
  have hn : n < 2*p := x.property.2
  have hm : m < 2*p := y.property.2
  have hpn : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨a,ha⟩ := x.property.1
  obtain ⟨b,hb⟩ := y.property.1
  obtain ⟨c,hc⟩ := hodd
  change n = 2*a+1 at ha
  change m = 2*b+1 at hb
  by_cases h₁ : n < p <;> by_cases h₂ : m < p
  · rwa [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at hmod
  · rw [Nat.mod_eq_of_lt h₁, Nat.mod_eq_sub_mod (by omega : p ≤ m),
        Nat.mod_eq_of_lt (by omega : m-p < p)] at hmod
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : p ≤ n),
        Nat.mod_eq_of_lt (by omega : n-p < p), Nat.mod_eq_of_lt h₂] at hmod
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : p ≤ n), Nat.mod_eq_sub_mod (by omega : p ≤ m),
        Nat.mod_eq_of_lt (by omega : n-p < p), Nat.mod_eq_of_lt (by omega : m-p < p)] at hmod
    omega

/-- The explicit big-cell synthesis is the identity on the odd short support. -/
theorem bigCellSynthesis_short (hp2 : p ≠ 2) (hodd : Odd p) (ν r₀ : k) (hν : ν ≠ 0)
    (hr₀ : r₀ ∉ lowPhaseImage p ν) (half : R) :
    (fun M L : ShortUnitSlot p => ∑ t : Rˣ, liftedCosineCoeff p ν r₀ t *
      bigCellEntry p ν half (gₖ p t) M.val L.val) =
      (1 : Matrix (ShortUnitSlot p) (ShortUnitSlot p) ℂ) := by
  classical
  ext M L
  simp only [bigCellEntry_gₖ]
  rw [bigCellSynthesis p hp2 ν r₀ hν hr₀ half M.val L.val]
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  by_cases h : M = L
  · subst L
    simp [piZeroEntry, hp0]
  · have hn : reduceSlot p M.val ≠ reduceSlot p L.val :=
      fun he => h (shortLow_injective p hodd he)
    simp [piZeroEntry, hn, Matrix.one_apply_ne h]

end
end FareyGoldbach.ModP2SeesawSupercontraction.Bruhat

namespace FareyGoldbach.ModP2SeesawSupercontraction.Bruhat

open scoped BigOperators
open FareyGoldbach.ModP2SeesawSupercontraction.Core
noncomputable section
set_option maxHeartbeats 1200000

variable (p : ℕ) [Fact p.Prime]
local notation "R" => ZMod (p ^ 2)
local notation "k" => ZMod p
local notation "eR" => (ZMod.stdAddChar : AddChar R ℂ)

private theorem mean_roots_two (hp2 : p ≠ 2) (f : Rˣ → ℂ)
    (D : R) (x : Rˣ) (hx : (x : R)^2 = D) :
    (∑ y : Rˣ, if (y : R)^2 = D then f y else 0) = f x + f (-x) := by
  classical
  have hne : x ≠ -x := by
    intro h
    have h' := congrArg (fun z : Rˣ => (z : R)) h
    exact geom_unit_ne_neg p hp2 (x : R) x.isUnit (by simpa only [Units.val_neg] using h')
  have hcond (y : Rˣ) : (y : R)^2 = D ↔ y = x ∨ y = -x := by
    rw [← hx]
    constructor
    · intro hh
      rcases geom_unit_square_roots_eq_or_eq_neg p hp2 (y : R) (x : R) x.isUnit hh with h | h
      · exact .inl (Units.ext h)
      · exact .inr (Units.ext (by simpa only [Units.val_neg] using h))
    · rintro (rfl | rfl)
      · rfl
      · simp only [Units.val_neg, neg_sq]
  simp_rw [hcond]
  rw [← Finset.sum_filter]
  have hh : (Finset.univ : Finset Rˣ).filter (fun y => y=x ∨ y= -x) = {x,-x} := by
    ext y
    simp
  rw [hh, Finset.sum_pair hne]

omit [Fact p.Prime] in
private theorem mean_neg_phase (ν : k) (half : R) (M L x : Rˣ) :
    samePhase p ν half M L (-x) = -samePhase p ν half M L x := by
  have hx : (((-x)⁻¹ : Rˣ) : R) = -((x⁻¹ : Rˣ) : R) := by
    apply Units.inv_eq_of_mul_eq_one_left
    rw [Units.val_neg, neg_mul_neg, x.inv_mul]
  unfold samePhase geomShiftedRoot
  rw [hx, Units.val_neg]
  ring

private theorem mean_affine_phase (t : Rˣ) (A : R) (d c : k) (hc : c ≠ 0) :
    (∑ v : k, eR ((t : R)*(A + geomDigit p (d+c*v)))) = 0 := by
  have ht : geomReduce p (t : R) ≠ 0 :=
    (geom_isUnit_iff_reduce_ne_zero p _).mp t.isUnit
  have hargs (v : k) :
      (t : R)*(A+geomDigit p (d+c*v)) =
        (t : R)*(A+geomDigit p d) + geomDigit p (v*(geomReduce p (t : R)*c)) := by
    rw [geom_digit_add, ← add_assoc, mul_add, geom_digit_mul p (t : R)]
    congr 2
    ring
  simp_rw [hargs, AddChar.map_add_eq_mul, ← Finset.mul_sum]
  rw [geom_digit_char_sum p, ite_eq_right (mul_ne_zero ht hc), mul_zero]

theorem highEntry_symm (ν : k) (half : R) (t M L : Rˣ) :
    highEntry p ν half t M L = highEntry p ν half t L M := by
  unfold highEntry
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  have hphase : samePhase p ν half L M x = samePhase p ν half M L x := by
    unfold samePhase geomShiftedRoot
    rw [add_comm (L : R) (M : R)]
  rw [hphase, mul_comm (L : R) (M : R)]

/-- The constant input digit is killed by the same-sign stationary branch. -/
theorem highEntry_row_mean (hp2 : p ≠ 2) (ν : k) (half : R) (hhalf : 2*half = 1)
    (t : Rˣ) (a b : kˣ) (u : k) :
    (∑ v : k, highEntry p ν half t
      (geomUnitLiftDigit p a u) (geomUnitLiftDigit p b v)) = 0 := by
  classical
  let M := geomUnitLiftDigit p a u
  let L := geomUnitLiftDigit p b
  change (∑ v : k, highEntry p ν half t M (L v)) = 0
  by_cases h : ∃ r : k, r^2 = (a : k)*(b : k)
  · obtain ⟨r,hr⟩ := h
    have hr0 : r ≠ 0 := by
      rintro rfl
      have h' : (a : k)*(b : k)=0 := by simpa only [zero_pow (by decide : 2≠0)] using hr.symm
      exact mul_ne_zero a.ne_zero b.ne_zero h'
    have hden : 2*r ≠ 0 := mul_ne_zero (geom_two_ne_zero p hp2) hr0
    have hcrit : (geomReduce p (geomLift p r))^2 =
        geomReduce p (geomLift p (a : k)*geomLift p (b : k)) := by
      simpa only [map_mul, geom_reduce_lift]
    have hder : (2 : k) * geomReduce p (geomLift p r) ≠ 0 := by
      rw [geom_reduce_lift]
      exact hden
    obtain ⟨w,hw, -⟩ := geom_square_root_unique_digit p (geomLift p r) _ hcrit hder
    have hU : IsUnit (geomLift p r+geomDigit p w) := by
      apply (geom_isUnit_iff_reduce_ne_zero p _).mpr
      rwa [map_add, geom_reduce_lift, geom_reduce_digit, add_zero]
    let xstar : Rˣ := hU.unit
    have hstar : (xstar : R) = geomLift p r+geomDigit p w := IsUnit.unit_spec _
    have hred : geomReduce p (xstar : R)=r := by
      rw [hstar, map_add, geom_reduce_lift, geom_reduce_digit, add_zero]
    have hstar₂ : (xstar : R)^2 = geomLift p (a : k)*geomLift p (b : k) := by
      rw [hstar]
      exact hw
    let δ (v : k) := ((b : k)*u+(a : k)*v)/(2*r)
    have hV (v : k) : IsUnit ((xstar : R)+geomDigit p (δ v)) := by
      apply (geom_isUnit_iff_reduce_ne_zero p _).mpr
      rwa [map_add, hred, geom_reduce_digit, add_zero]
    let X (v : k) : Rˣ := (hV v).unit
    have hX (v : k) : (X v : R) = (xstar : R)+geomDigit p (δ v) := IsUnit.unit_spec _
    have hXred (v : k) : geomReduce p (X v : R)=r := by
      rw [hX, map_add, hred, geom_reduce_digit, add_zero]
    have hX₂ (v : k) : (X v : R)^2 = (M : R)*(L v : R) := by
      rw [hX]
      change ((xstar : R)+geomDigit p (δ v))^2 =
        (geomUnitLiftDigit p a u : R)*(geomUnitLiftDigit p b v : R)
      rw [geom_unit_lift_val, geom_unit_lift_val]
      dsimp [δ]
      simpa only [hred] using geom_perturbed_root p hp2 (a : k) (b : k) u v xstar hstar₂
    let A : R := -4*(xstar : R)
    let d : k := ν*((a : k)+(b : k))/r + (-2*(b : k)/r)*u
    let c : k := -2*(a : k)/r
    have hc : c ≠ 0 := div_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr (geom_two_ne_zero p hp2)) a.ne_zero) hr0
    have hp (v : k) : samePhase p ν half M (L v) (X v) = A+geomDigit p (d+c*v) := by
      have hh := (geom_shifted_root_phases p (M : R) (L v : R) half (X v) ν hhalf).1
      change samePhase p ν half M (L v) (X v) =
        -4*(X v : R)+geomDigit p (ν*(geomReduce p (M : R)+geomReduce p (L v : R))/
          geomReduce p (X v : R)) at hh
      rw [hh, hXred, hX]
      change -4*((xstar : R)+geomDigit p (δ v)) +
        geomDigit p (ν*(geomReduce p (geomUnitLiftDigit p a u : R) +
          geomReduce p (geomUnitLiftDigit p b v : R))/r) = _
      rw [geom_reduce_unit_lift, geom_reduce_unit_lift]
      exact geom_expand_same_sign_digits p hp2 (a : k) (b : k) u v ν r (xstar : R) hr0
    have hsum (v : k) : highEntry p ν half t M (L v) =
        ((p : ℂ)^2)⁻¹*(eR ((t : R)*(A+geomDigit p (d+c*v)))+
          eR ((t : R)*(-A+geomDigit p (-d+(-c)*v)))) := by
      unfold highEntry
      have hn : geomDigit p (-(d+c*v)) = -geomDigit p (d+c*v) :=
        (geomDigitHom p).map_neg _
      rw [mean_roots_two p hp2 _ _ (X v) (hX₂ v), mean_neg_phase p ν half M (L v),
        hp, neg_add, ← hn]
      change _ * (eR _ + eR ((t : R)*(-A+geomDigit p (-(d+c*v))))) = _
      rw [neg_add, neg_mul]
    simp_rw [hsum, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [mean_affine_phase p t A d c hc, mean_affine_phase p t (-A) (-d) (-c)
      (neg_ne_zero.mpr hc), add_zero, mul_zero]
  · apply Finset.sum_eq_zero
    intro v _
    have hn (x : Rˣ) : ¬(x : R)^2=(M : R)*(L v : R) := by
      intro hx
      apply h
      refine ⟨geomReduce p (x : R), ?_⟩
      have hy := congrArg (geomReduce p) hx
      change geomReduce p ((x : R)^2) =
        geomReduce p ((geomUnitLiftDigit p a u : R)*(geomUnitLiftDigit p b v : R)) at hy
      simpa only [map_pow, map_mul, geom_reduce_unit_lift] using hy
    simp [highEntry, hn]

theorem highEntry_col_mean (hp2 : p ≠ 2) (ν : k) (half : R) (hhalf : 2*half = 1)
    (t : Rˣ) (a b : kˣ) (v : k) :
    (∑ u : k, highEntry p ν half t
      (geomUnitLiftDigit p a u) (geomUnitLiftDigit p b v)) = 0 := by
  calc
    _ = ∑ u : k, highEntry p ν half t
          (geomUnitLiftDigit p b v) (geomUnitLiftDigit p a u) := by
        apply Finset.sum_congr rfl
        intro u _
        exact highEntry_symm p ν half t _ _
    _ = _ := highEntry_row_mean p hp2 ν half hhalf t b a v

private theorem high_timesPiZero_entry (hp2 : p ≠ 2) (ν : k) (half : R)
    (hhalf : 2*half = 1) (t M L : Rˣ) :
    (∑ b : Rˣ, highEntry p ν half t M b * piZeroEntry p b L) = 0 := by
  classical
  obtain ⟨⟨a,u⟩,rfl⟩ := (geomUnitDigits p).surjective M
  obtain ⟨⟨d,w⟩,rfl⟩ := (geomUnitDigits p).surjective L
  rw [← (geomUnitDigits p).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro b _
  change (∑ v : k, highEntry p ν half t (geomUnitLiftDigit p a u)
    (geomUnitLiftDigit p b v) * piZeroEntry p (geomUnitLiftDigit p b v)
      (geomUnitLiftDigit p d w)) = 0
  simp only [piZeroEntry, reduceSlot, geom_reduce_unit_lift]
  by_cases he : (b : k) = (d : k)
  · simp only [he, ite_true, ← Finset.sum_mul]
    rw [highEntry_row_mean p hp2 ν half hhalf, zero_mul]
  · simp [he]

/-- Both ambient constant-digit projections annihilate the same-sign block. -/
theorem highEntry_highProjection (hp2 : p ≠ 2) (ν : k) (half : R)
    (hhalf : 2*half = 1) (t : Rˣ) :
    let H : Matrix Rˣ Rˣ ℂ := highEntry p ν half t
    let Z : Matrix Rˣ Rˣ ℂ := piZeroEntry p
    H * Z = 0 ∧ Z * H = 0 := by
  intro H Z
  constructor
  · ext M L
    change (∑ b : Rˣ, highEntry p ν half t M b * piZeroEntry p b L) = 0
    exact high_timesPiZero_entry p hp2 ν half hhalf t M L
  · ext M L
    change (∑ b : Rˣ, piZeroEntry p M b * highEntry p ν half t b L) = 0
    calc
      _ = ∑ b : Rˣ, highEntry p ν half t L b * piZeroEntry p b M := by
        apply Finset.sum_congr rfl
        intro b _
        rw [highEntry_symm p ν half t b L, mul_comm]
        simp only [piZeroEntry, eq_comm]
      _ = 0 := high_timesPiZero_entry p hp2 ν half hhalf t L M

/-- The stronger budget applies to exact synthesis of the full ambient target. -/
theorem bigCellExactMass (hp2 : p ≠ 2) (ν : k) (half : R) (hhalf : 2*half = 1)
    [Fintype (BruhatBigCell p)] (c : BruhatBigCell p → ℂ)
    (hfull : ∀ M L : Rˣ,
      (∑ g, c g * bigCellEntry p ν half g M L) = (p : ℂ) * piZeroEntry p M L) :
    (p : ℝ)^2 / 2 ≤ ∑ g, ‖c g‖ := by
  classical
  let L := geomUnitLiftDigit p (1 : kˣ)
  let M := L 0
  let F (g : BruhatBigCell p) (v : k) := bigCellEntry p ν half g M (L v)
  let μ (g : BruhatBigCell p) := (p : ℂ)⁻¹ * ∑ v : k, F g v
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hμ (g : BruhatBigCell p) : ‖μ g‖ ≤ 2/(p : ℝ)^2 := by
    have hrow :
        (∑ v : k, F g v) = ∑ v : k, bigCellZeroEntry p ν half g M (L v) := by
      dsimp only [F, bigCellEntry, torusEntry, bigCellZeroEntry]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hz := highEntry_row_mean p hp2 ν half hhalf (bigCellScale p g) 1 1 0
      change (∑ v : k, highEntry p ν half (bigCellScale p g) M (L v)) = 0 at hz
      rw [hz, mul_zero, zero_add]
    change ‖(p : ℂ)⁻¹ * ∑ v : k, F g v‖ ≤ _
    rw [hrow, norm_mul, norm_inv, Complex.norm_natCast]
    calc
      _ ≤ (p : ℝ)⁻¹ * ∑ v : k, ‖bigCellZeroEntry p ν half g M (L v)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (p : ℝ)⁻¹ * ∑ _ : k, 2/(p : ℝ)^2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun v _ => bigCellZeroEntry_norm p hp2 ν half g M (L v))
          (by positivity)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        field_simp
  have hF (v : k) : (∑ g, c g*F g v) = 1 := by
    change (∑ g, c g*bigCellEntry p ν half g M (L v)) = 1
    rw [hfull, piZeroEntry]
    have hv : reduceSlot p M = reduceSlot p (L v) := by
      change geomReduce p (geomUnitLiftDigit p (1 : kˣ) 0 : R) =
        geomReduce p (geomUnitLiftDigit p (1 : kˣ) v : R)
      rw [geom_reduce_unit_lift, geom_reduce_unit_lift]
    rw [ite_eq_left hv, mul_inv_cancel₀ hpC]
  have hμsum : (∑ g, c g * μ g) = 1 := by
    calc
      _ = (p : ℂ)⁻¹ * ∑ g, ∑ v : k, c g * F g v := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g _
        rw [← Finset.mul_sum]
        dsimp only [μ]
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [hF]
        simp [hpC]
  have hm :
      ‖∑ g, c g*μ g‖ ≤ (∑ g, ‖c g‖) * (2/(p : ℝ)^2) := by
    calc
      _ ≤ ∑ g, ‖c g*μ g‖ := norm_sum_le _ _
      _ ≤ _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro g _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hμ g) (norm_nonneg _)
  rw [hμsum, norm_one, ← mul_div_assoc] at hm
  have hpos : 0 < (p : ℝ)^2 := pow_pos hpR 2
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  simpa only [one_mul] using (le_div_iff₀ hpos).mp hm

end
end FareyGoldbach.ModP2SeesawSupercontraction.Bruhat

namespace FareyGoldbach.ModP2SeesawSupercontraction.Bruhat

open scoped BigOperators Matrix.Norms.L2Operator
open FareyGoldbach.ModP2SeesawSupercontraction.Core
open Matrix
noncomputable section

variable (p : ℕ) [Fact p.Prime]

local notation "R" => ZMod (p ^ 2)
local notation "k" => ZMod p

/-- Averaging over the high digit at each nonzero low residue. -/
def piZeroMatrix : Matrix Rˣ Rˣ ℂ := piZeroEntry p

/-- Projection away from the constant high digit. -/
def piHighMatrix : Matrix Rˣ Rˣ ℂ := 1 - piZeroMatrix p

private theorem sum_with_low_selector (b : kˣ) (F : Rˣ → ℂ) :
    (∑ s : Rˣ, (if reduceSlot p s = (b : k) then (p : ℂ)⁻¹ else 0) * F s) =
      (p : ℂ)⁻¹ * ∑ w : k, F (geomUnitLiftDigit p b w) := by
  classical
  rw [← (geomUnitDigits p).sum_comp, Fintype.sum_prod_type]
  change (∑ a : kˣ, ∑ w : k,
    (if reduceSlot p (geomUnitLiftDigit p a w) = (b : k) then (p : ℂ)⁻¹ else 0) *
      F (geomUnitLiftDigit p a w)) = _
  simp_rw [reduceSlot, geom_reduce_unit_lift, Units.val_inj]
  rw [Finset.sum_eq_single b]
  · simp only [ite_true, ← Finset.mul_sum]
  · intro a _ hab
    simp [hab]
  · simp

/-- Right multiplication averages the column's digit fibre. -/
theorem mul_piZero_entry (A : Matrix Rˣ Rˣ ℂ) (M : Rˣ) (b : kˣ) (v : k) :
    (A * piZeroMatrix p) M (geomUnitLiftDigit p b v) =
      (p : ℂ)⁻¹ * ∑ w : k, A M (geomUnitLiftDigit p b w) := by
  rw [Matrix.mul_apply]
  calc
    _ = ∑ s : Rˣ, (if reduceSlot p s = (b : k) then (p : ℂ)⁻¹ else 0) * A M s := by
      apply Finset.sum_congr rfl
      intro s _
      have hb : reduceSlot p (geomUnitLiftDigit p b v) = (b : k) :=
        geom_reduce_unit_lift p b v
      unfold piZeroMatrix piZeroEntry
      rw [hb, mul_comm]
    _ = _ := sum_with_low_selector p b (A M)

/-- Left multiplication averages the row's digit fibre. -/
theorem piZero_mul_entry (A : Matrix Rˣ Rˣ ℂ) (a : kˣ) (u : k) (L : Rˣ) :
    (piZeroMatrix p * A) (geomUnitLiftDigit p a u) L =
      (p : ℂ)⁻¹ * ∑ w : k, A (geomUnitLiftDigit p a w) L := by
  rw [Matrix.mul_apply]
  simp_rw [piZeroMatrix, piZeroEntry, reduceSlot, geom_reduce_unit_lift]
  simpa only [reduceSlot, eq_comm] using sum_with_low_selector p a (fun S => A S L)

/-- The zero block depends only on the two low residues. -/
theorem zeroEntry_eq_low_root_sum (hp2 : p ≠ 2) (ν : k) (half : R) (t M L : Rˣ) :
    zeroEntry p ν half t M L =
      ((p : ℂ)^2)⁻¹ * ∑ r : kˣ,
        if (r : k)^2 = reduceSlot p M * reduceSlot p L then
          ZMod.stdAddChar (reduceSlot p t * (-(ν * (reduceSlot p M + reduceSlot p L) / (r : k))))
        else 0 := by
  unfold zeroEntry oppositePhase
  have h := rootSum_reduce p hp2 ((M : R) * (L : R)) (fun r =>
      ZMod.stdAddChar (reduceSlot p t * (-(ν * (reduceSlot p M + reduceSlot p L) / (r : k)))))
  simp only [map_mul, coe_lowUnit] at h
  exact congrArg (((p : ℂ)^2)⁻¹ * ·) h

/-- Constancy of the opposite-sign branch on pairs of digit fibres. -/
theorem zeroEntry_digit_const (hp2 : p ≠ 2) (ν : k) (half : R) (t : Rˣ)
    (a b : kˣ) (u v : k) :
    zeroEntry p ν half t (geomUnitLiftDigit p a u) (geomUnitLiftDigit p b v) =
      zeroEntry p ν half t (geomUnitLiftDigit p a 0) (geomUnitLiftDigit p b 0) := by
  rw [zeroEntry_eq_low_root_sum p hp2, zeroEntry_eq_low_root_sum p hp2]
  simp only [reduceSlot, geom_reduce_unit_lift]

/-- Averaging on the left fixes a matrix constant in the digit fibres. -/
theorem piZero_mul_of_digit_const (Z : Matrix Rˣ Rˣ ℂ)
    (hz : ∀ (a b : kˣ) (u v : k),
      Z (geomUnitLiftDigit p a u) (geomUnitLiftDigit p b v) =
        Z (geomUnitLiftDigit p a 0) (geomUnitLiftDigit p b 0)) :
    piZeroMatrix p * Z = Z := by
  classical
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  ext M L
  obtain ⟨⟨a,u⟩,rfl⟩ := (geomUnitDigits p).surjective M
  obtain ⟨⟨b,v⟩,rfl⟩ := (geomUnitDigits p).surjective L
  change (piZeroMatrix p * Z) (geomUnitLiftDigit p a u) (geomUnitLiftDigit p b v) =
    Z (geomUnitLiftDigit p a u) (geomUnitLiftDigit p b v)
  rw [piZero_mul_entry p, hz a b u v]
  simp only [hz, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hp0, one_mul]

/-- The zero-digit averaging matrix is idempotent. -/
theorem piZeroMatrix_idempotent : piZeroMatrix p * piZeroMatrix p = piZeroMatrix p := by
  apply piZero_mul_of_digit_const
  intro a b u v
  simp only [piZeroMatrix, piZeroEntry, reduceSlot, geom_reduce_unit_lift]

/-- The zero-digit averaging matrix is Hermitian. -/
theorem piZeroMatrix_conjTranspose : (piZeroMatrix p)ᴴ = piZeroMatrix p := by
  ext M L
  change star (piZeroEntry p L M) = piZeroEntry p M L
  by_cases h : reduceSlot p M = reduceSlot p L
  · simp [piZeroEntry, h]
  · simp [piZeroEntry, h, Ne.symm h]

/-- Algebraic compression for the two branches, using the proved fibre averages. -/
theorem piHigh_mul_split (H Z : Matrix Rˣ Rˣ ℂ)
    (hLeft : piZeroMatrix p * H = 0) (hRight : H * piZeroMatrix p = 0)
    (hZLeft : piZeroMatrix p * Z = Z) :
    piHighMatrix p * (H + Z) * piHighMatrix p = H := by
  rw [piHighMatrix, sub_mul, one_mul, mul_add, hLeft, hZLeft, zero_add,
    add_sub_cancel_right, mul_sub, mul_one, hRight, sub_zero]

/-- The ambient matrix of the shell compression. -/
def bigCellKernelMatrix (ν : k) (half : R) (g : BruhatBigCell p) : Matrix Rˣ Rˣ ℂ :=
  fun M L => bigCellEntry p ν half g M L

/-- The ambient same-sign matrix including its shell phase. -/
def bigCellHighKernelMatrix (ν : k) (half : R) (g : BruhatBigCell p) : Matrix Rˣ Rˣ ℂ :=
  fun M L => bigCellShellScalar p ν g *
    highEntry p ν half (bigCellScale p g) M L

/-- The same-sign formula is the double high projection of the big-cell matrix. -/
theorem bigCellHighProjection_eq (hp2 : p ≠ 2) (ν : k) (half : R)
    (hhalf : 2 * half = 1) (g : BruhatBigCell p) :
    piHighMatrix p * bigCellKernelMatrix p ν half g * piHighMatrix p =
      bigCellHighKernelMatrix p ν half g := by
  let C := bigCellShellScalar p ν g
  let H : Matrix Rˣ Rˣ ℂ := highEntry p ν half (bigCellScale p g)
  let Z : Matrix Rˣ Rˣ ℂ := zeroEntry p ν half (bigCellScale p g)
  have hsplit : bigCellKernelMatrix p ν half g = C • H + C • Z := by
    ext M L
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    change C * torusEntry p ν half (bigCellScale p g) M L = C * H M L + C * Z M L
    exact mul_add _ _ _
  have hhigh : bigCellHighKernelMatrix p ν half g = C • H := by
    ext M L
    change C * H M L = (C • H) M L
    rw [Matrix.smul_apply, smul_eq_mul]
  rw [hsplit, hhigh]
  obtain ⟨hRight,hLeft⟩ := highEntry_highProjection p hp2 ν half hhalf (bigCellScale p g)
  have h0H : piZeroMatrix p * H = 0 := hLeft
  have hH0 : H * piZeroMatrix p = 0 := hRight
  have h0Z : piZeroMatrix p * Z = Z :=
    piZero_mul_of_digit_const p Z (zeroEntry_digit_const p hp2 ν half (bigCellScale p g))
  apply piHigh_mul_split
  · rw [mul_smul_comm, h0H, smul_zero]
  · rw [smul_mul_assoc, hH0, smul_zero]
  · rw [mul_smul_comm, h0Z]

end
end FareyGoldbach.ModP2SeesawSupercontraction.Bruhat

namespace FareyGoldbach.ModP2SeesawSupercontraction.Bruhat

open FareyGoldbach.ModP2SeesawSupercontraction.Core
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1200000

variable (p : ℕ) [Fact p.Prime]
local notation "R" => ZMod (p ^ 2)
local notation "k" => ZMod p
local notation "eR" => (ZMod.stdAddChar : AddChar R ℂ)

/-- The split norm on the two-plane cell. -/
def bruhatCellNorm (z : SeesawCell p) : R :=
  z.1.1 * z.2.1 + z.1.2 * z.2.2


/-- The finite Weil matrix on the big cell. -/
def bigCellWeilMatrix (g : BruhatBigCell p) : Matrix (SeesawCell p) (SeesawCell p) ℂ :=
  fun z z' =>
    ((p : ℂ)^4)⁻¹ * eR
      ((bigCellScale p g : R) *
        (bigCellMatrix p g 0 0 * bruhatCellNorm p z -
         concreteSlotPolar p z z' + bigCellMatrix p g 1 1 * bruhatCellNorm p z'))

/-- The slot wall coordinates in the ambient finite cell. -/
def bigCellSlotMatrix (ν : k) : Matrix (SeesawCell p) Rˣ ℂ :=
  fun z M => unitSlotVector p (geomDigit p ν) M z

/-- The actual finite matrix product \(C^* \rho(g) C\). -/
def bigCellCompressionMatrix (ν : k) (g : BruhatBigCell p) : Matrix Rˣ Rˣ ℂ :=
  (bigCellSlotMatrix p ν)ᴴ * (bigCellWeilMatrix p g * bigCellSlotMatrix p ν)

private theorem slotNorm_eq (N : R) (M : Rˣ) (z : SeesawCell p)
    (hz : z ∈ unitSlotSupport p N M) :
    bruhatCellNorm p z = N := by
  obtain ⟨⟨x,y⟩, _, rfl⟩ := Finset.mem_map.mp hz
  change ((x : R)*((M : R)*p2UnitInverse x) +
    (y : R)*((N - (M : R))*p2UnitInverse y)) = N
  rw [mul_left_comm (x : R), mul_left_comm (y : R),
    p2_mul_unitInverse, p2_mul_unitInverse, mul_one, mul_one]
  ring

private theorem bigCell_matrix_entry (ν : k) (g : BruhatBigCell p) (M L : Rˣ) :
    let N := geomDigit p ν
    let cW := ((p : ℂ)^4)⁻¹
    bigCellCompressionMatrix p ν g M L =
      cW * ((((p * (p-1) : ℕ) : ℂ) ^ 2)⁻¹) *
      ∑ z ∈ unitSlotSupport p N M, ∑ z' ∈ unitSlotSupport p N L,
        eR ((bigCellScale p g : R) *
          (bigCellMatrix p g 0 0 * bruhatCellNorm p z -
           concreteSlotPolar p z z' + bigCellMatrix p g 1 1 * bruhatCellNorm p z')) := by
  intro N cW
  classical
  unfold bigCellCompressionMatrix
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bigCellSlotMatrix,
    bigCellWeilMatrix, unitSlotVector_star_eq]
  unfold unitSlotVector
  exact slotIndicator_bilinear _ _ _ _ _

omit [Fact p.Prime] in
private theorem planePair_mul (a b t x y : Rˣ) :
    geomPlanePair p (a*t) (b*t) x y = (t : R)*geomPlanePair p a b x y := by
  simp only [geomPlanePair, Units.val_mul]
  ring

private theorem scaled_slot_support_sum (N : R) (M L C D t : Rˣ)
    (hC : (C : R) = N - (M : R)) (hD : (D : R) = N - (L : R)) :
    (∑ z ∈ unitSlotSupport p N M, ∑ z' ∈ unitSlotSupport p N L,
        eR (-((t : R)*concreteSlotPolar p z z'))) =
      ∑ y : Rˣ, ∑ x : Rˣ, ∑ w : Rˣ, ∑ z : Rˣ,
        eR (-geomPlanePair p (M*t) (L*t) x y + -geomPlanePair p (C*t) (D*t) z w) := by
  classical
  let f (x z y w : Rˣ) :=
    eR (-geomPlanePair p (M*t) (L*t) x y + -geomPlanePair p (C*t) (D*t) z w)
  have hf (x z y w : Rˣ) :
      eR (-((t : R)*concreteSlotPolar p (slotEmbedding p N M (x,z))
        (slotEmbedding p N L (y,w)))) = f x z y w := by
    dsimp only [f]
    rw [slotEmbedding_polar p N M L C D hC hD, planePair_mul p, planePair_mul p]
    congr 1
    ring
  calc
    _ = ∑ x : Rˣ, ∑ z : Rˣ, ∑ y : Rˣ, ∑ w : Rˣ, f x z y w := by
      simp only [unitSlotSupport, Finset.sum_map, Fintype.sum_prod_type]
      simp_rw [hf]
    _ = _ := slotPairSum_reindex f

private theorem bigCell_entry_shell (ν : k) (g : BruhatBigCell p) (M L : Rˣ) :
    let N := geomDigit p ν
    let t := bigCellScale p g
    let φ : ℂ := ((p * (p-1) : ℕ) : ℂ)
    bigCellCompressionMatrix p ν g M L =
      bigCellShellScalar p ν g * (((p : ℂ)^4)⁻¹ *
        (φ^2)⁻¹ * ∑ z ∈ unitSlotSupport p N M, ∑ z' ∈ unitSlotSupport p N L,
          eR (-((t : R)*concreteSlotPolar p z z'))) := by
  intro N t φ
  classical
  have hphase (z z' : SeesawCell p) (hz : z ∈ unitSlotSupport p N M)
      (hz' : z' ∈ unitSlotSupport p N L) :
      eR ((t : R) * (bigCellMatrix p g 0 0 * bruhatCellNorm p z -
        concreteSlotPolar p z z' + bigCellMatrix p g 1 1 * bruhatCellNorm p z')) =
      bigCellShellScalar p ν g * eR (-((t : R)*concreteSlotPolar p z z')) := by
    rw [slotNorm_eq p N M z hz, slotNorm_eq p N L z' hz', bigCellShellScalar,
      ← AddChar.map_add_eq_mul]
    congr 1
    dsimp [N, t]
    ring
  have hsum :
      (∑ z ∈ unitSlotSupport p N M, ∑ z' ∈ unitSlotSupport p N L,
        eR ((t : R) * (bigCellMatrix p g 0 0 * bruhatCellNorm p z -
          concreteSlotPolar p z z' + bigCellMatrix p g 1 1 * bruhatCellNorm p z'))) =
      bigCellShellScalar p ν g * (∑ z ∈ unitSlotSupport p N M,
        ∑ z' ∈ unitSlotSupport p N L, eR (-((t : R)*concreteSlotPolar p z z'))) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun z hz =>
      Finset.sum_congr rfl (fun z' hz' => hphase z z' hz hz'))
  have H := bigCell_matrix_entry p ν g M L
  dsimp only at H
  rw [H]
  change ((p : ℂ)^4)⁻¹*(φ^2)⁻¹* _ = _
  rw [hsum]
  ring

private theorem scaled_slot_kernel_prod (ν : k) (t M L : Rˣ) :
    let N := geomDigit p ν
    let φ : ℂ := ((p * (p-1) : ℕ) : ℂ)
    ((p : ℂ)^4)⁻¹ * (φ^2)⁻¹ * ∑ z ∈ unitSlotSupport p N M, ∑ z' ∈ unitSlotSupport p N L,
      eR (-((t : R)*concreteSlotPolar p z z')) =
    ((p : ℂ)^4)⁻¹ *
      (geomKloosterman p (-(t : R)) (-((t : R)*((M : R)*(L : R)))) *
        geomKloosterman p (-(t : R)) (-((t : R)*((N-(M : R))*(N-(L : R)))))) := by
  intro N φ
  have hU (x : Rˣ) : IsUnit (N-(x : R)) := by
    apply (geom_isUnit_iff_reduce_ne_zero p _).mpr
    rw [map_sub, geom_reduce_digit, zero_sub, neg_ne_zero]
    exact (geom_isUnit_iff_reduce_ne_zero p _).mp x.isUnit
  let C := (hU M).unit
  let D := (hU L).unit
  have hC : (C : R) = N - (M : R) := IsUnit.unit_spec _
  have hD : (D : R) = N - (L : R) := IsUnit.unit_spec _
  rw [scaled_slot_support_sum p N M L C D t hC hD]
  change (((p : ℂ)^4)⁻¹ * ((((p * (p-1) : ℕ) : ℂ) ^ 2)⁻¹) *
    ∑ y : Rˣ, ∑ x : Rˣ, ∑ w : Rˣ, ∑ z : Rˣ,
      eR (-geomPlanePair p (M*t) (L*t) x y + -geomPlanePair p (C*t) (D*t) z w)) = _
  rw [geom_two_plane_kernel p (M*t) (L*t) (C*t) (D*t)]
  rw [← hC, ← hD]
  rw [scale_kloosterman p t, scale_kloosterman p t]
  simp only [Units.val_mul]
  rw [show (M : R)*(t : R)*((L : R)*(t : R))=(t : R)^2*((M : R)*(L : R)) by ring,
    show (C : R)*(t : R)*((D : R)*(t : R))=(t : R)^2*((C : R)*(D : R)) by ring]
  ring

/-- The big-cell formula is the actual compression by the orthonormal unit-slot map. -/
theorem bigCell_isCompression (hp2 : p ≠ 2) (ν : k) (half : R) (hhalf : 2*half = 1)
    (g : BruhatBigCell p) (M L : Rˣ) :
    bigCellCompressionMatrix p ν g M L =
      bigCellEntry p ν half g M L := by
  rw [bigCell_entry_shell p ν g M L, scaled_slot_kernel_prod p ν (bigCellScale p g) M L]
  unfold bigCellEntry
  rw [torusEntry_eq_kloosterman p hp2 ν half hhalf]

end
end FareyGoldbach.ModP2SeesawSupercontraction.Bruhat

open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
namespace FareyGoldbach.ModP2SeesawSupercontraction.Core

open FareyGoldbach.ModP2SeesawSupercontraction.Operator

section HighEstimate
variable (p : ℕ) [Fact p.Prime]

local notation "R" => ZMod (p ^ 2)
local notation "k" => ZMod p

/-- The exact unitary class model bounds the short class by the full root restriction. -/
theorem highClass_rootNorm (hp2 : p ≠ 2) (κ c : Rˣ) (half : R) (hhalf : 2*half = 1)
    [DecidableEq (ClassSlot p κ)] :
    ∃ freq : Rˣ, ‖highClassMatrix p hp2 κ c half‖ ≤
      ‖fourierRestriction (rootFinset p κ) freq.val (((p : ℂ)⁻¹)^2)‖ := by
  have htwo : IsUnit (2 : R) := (geom_isUnit_iff_reduce_ne_zero p _).2
    (by simpa only [map_ofNat] using geom_two_ne_zero p hp2)
  have h8 : IsUnit (-8 : R) := by
    simpa only [show (2 : R)^3 = 8 by ring] using (htwo.pow 3).neg
  let freq := h8.unit * c * κ
  have hfreq : (freq : R) = -8 * (c : R) * (κ : R) := by
    simp only [freq, Units.val_mul, IsUnit.unit_spec]
  let e := (classRootPairs p hp2 κ).trans (rootFinsetEquiv p κ)
  let B := fourierRestriction (rootFinset p κ) (freq : R) (((p : ℂ)⁻¹)^2)
  have hMat : (p : ℂ)⁻¹ • classFourier p κ c = B.submatrix e e := by
    ext i j
    change (p : ℂ)⁻¹ * ((p : ℂ)⁻¹ * ZMod.stdAddChar
      (-8*(c : R)*(κ : R)*((signedRoot p κ i).val : R)*((signedRoot p κ j).val : R))) =
      (((p : ℂ)⁻¹)^2) * ZMod.stdAddChar
        ((freq : R)*((signedRoot p κ i).val : R)*((signedRoot p κ j).val : R))
    rw [hfreq]
    ring
  have hn := highClass_operatorNorm_le p hp2 κ c half hhalf
  rw [hMat] at hn
  exact ⟨freq, hn.trans (reindex_operatorNorm_le B e)⟩

/-- The fourth trace bound for a concrete short high square-class matrix. -/
theorem highClass_fourth_norm (hp2 : p ≠ 2) (κ c : Rˣ) (half : R) (hhalf : 2*half = 1)
    [DecidableEq (ClassSlot p κ)] (D : ℝ) (hD : 0 ≤ D)
    (hov : ∀ d : R, d ≠ 0 → (overlap (rootFinset p κ) d : ℝ) ≤ D) :
    ‖highClassMatrix p hp2 κ c half‖ ^ 4 ≤
      (((p - 1 : ℕ) : ℝ)^3 + (p : ℝ)^2 * ((p - 1 : ℕ) : ℝ) * D) / (p : ℝ)^8 := by
  obtain ⟨freq, hn⟩ := highClass_rootNorm p hp2 κ c half hhalf
  exact (pow_le_pow_left₀ (norm_nonneg _) hn _).trans
    (shortHighFourth (rootFinset p κ) freq D hD (rootFinset_card p hp2 κ) hov)

/-- Lemma 2.1 bounds all concrete class root differences uniformly. -/
theorem rootFinset_overlapBound (hbox : ShortBoxLatticeInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p : ℕ) [Fact p.Prime] (_ho : Odd p) (κ : (ZMod (p^2))ˣ)
          (d : ZMod (p^2)), d ≠ 0 →
        (overlap (rootFinset p κ) d : ℝ) ≤ C * (p : ℝ) ^ (1/2+ε) := by
  obtain ⟨C,hC,h⟩ := allOverlapBound_of_boxInput hbox hε
  refine ⟨C,hC,?_⟩
  intro q hq ho κ d hd
  have hq2 : q ≠ 2 := by
    intro h'
    subst q
    exact (by decide : ¬ Odd (2 : ℕ)) ho
  exact h q hq.out ho (rootFinset q κ) κ (rootFinset_singleLift q hq2 κ)
    (rootFinset_represented q κ) d hd

/-- The lattice input controls the whole odd-short same-sign matrix uniformly. -/
theorem shortHighNorm_of_lattice (hbox : ShortBoxLatticeInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [Fact q.Prime] (_ho : Odd q) (hq2 : q ≠ 2) (c : (ZMod (q^2))ˣ)
          (half : ZMod (q^2)), 2*half = 1 →
        ‖shortHighMatrix q hq2 c half‖ ≤ C*(q : ℝ) ^ (-(9/8)+ε) := by
  obtain ⟨C,hC,h⟩ := shortHighNorm_of_boxInput hbox hε
  refine ⟨C,hC,?_⟩
  intro q hq ho hq2 c half hhalf
  refine shortHighMatrix_norm_le q hq2 c half _ (by positivity) ?_
  intro κ _
  obtain ⟨freq, hfreq⟩ := highClass_rootNorm q hq2 κ c half hhalf
  exact hfreq.trans (h q hq.out ho (rootFinset q κ) κ freq (rootFinset_card q hq2 κ)
    (rootFinset_singleLift q hq2 κ) (rootFinset_represented q κ))

end HighEstimate
end FareyGoldbach.ModP2SeesawSupercontraction.Core

open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
noncomputable section

namespace FareyGoldbach.ModP2SeesawSupercontraction

open FareyGoldbach.ModP2SeesawSupercontraction.Core
open FareyGoldbach.ModP2SeesawSupercontraction.Operator
set_option maxHeartbeats 1600000

section ConcreteShort
variable (p : ℕ) [Fact p.Prime]

local notation "R" => ZMod (p ^ 2)
local notation "k" => ZMod p
local notation "G" => (ZMod p)ˣ

def twoLowUnit (hp2 : p ≠ 2) : G := Units.mk0 2 (geom_two_ne_zero p hp2)

theorem two_isUnit (hp2 : p ≠ 2) : IsUnit (2 : R) :=
  (geom_isUnit_iff_reduce_ne_zero p _).2 (by simpa only [map_ofNat] using geom_two_ne_zero p hp2)

def twoHalf (hp2 : p ≠ 2) : R := ↑((two_isUnit p hp2).unit⁻¹)

theorem two_mul_half (hp2 : p ≠ 2) : 2 * twoHalf p hp2 = 1 := by
  simpa only [twoHalf, IsUnit.unit_spec] using (two_isUnit p hp2).unit.mul_inv

/-- Unit matrix entries of the actual four-coordinate slot/Weyl compression. -/
def ambientWeylMatrix (hp2 : p ≠ 2) : Matrix Rˣ Rˣ ℂ :=
  Arithmetic.ambientSlotTMatrix p (twoLowUnit p hp2)

/-- The short compression in the balanced low-unit index. -/
def balancedShortT (hp2 : p ≠ 2) : Matrix G G ℂ :=
  (ambientWeylMatrix p hp2).submatrix (shortSlot p hp2) (shortSlot p hp2)

def shortLowIndex (hp2 : p ≠ 2) : G ≃ G :=
  Arithmetic.shortLowEquiv p hp2

theorem shortLowIndex_eq (hp2 : p ≠ 2) (s : G) :
    shortLowIndex p hp2 s = lowUnit p (shortSlot p hp2 s) :=
  (Arithmetic.lowUnit_shortSlot_eq p hp2 s).symm

def shortZeroMatrix (hp2 : p ≠ 2) : Matrix G G ℂ :=
  fun M L => shortZeroRootKernel p (twoLowUnit p hp2) M L

theorem balancedShortT_split (hp2 : p ≠ 2) :
    balancedShortT p hp2 =
      shortHighMatrix p hp2 1 (twoHalf p hp2) +
        (shortZeroMatrix p hp2).submatrix (shortLowIndex p hp2) (shortLowIndex p hp2) := by
  classical
  ext a b
  let M := shortSlot p hp2 a
  let L := shortSlot p hp2 b
  let nu := twoLowUnit p hp2
  let half := twoHalf p hp2
  have hN : geomDigit p (nu : k) = 2 * (p : R) := by
    change geomDigit p ((2 : ℕ) : k) = _
    rw [geom_digit_natCast]
    ring
  have ht : T p nu (EuclideanSpace.single L 1) M =
      Bruhat.torusEntry p (nu : k) half 1 M L := by
    rw [concreteT_entry_kloosterman p nu M L,
      Bruhat.torusEntry_eq_kloosterman_one p hp2 (nu : k) half (two_mul_half p hp2) M L]
    ring
  have hz : Bruhat.zeroEntry p (nu : k) half 1 M L =
      shortZeroRootKernel p nu (lowUnit p M) (lowUnit p L) := by
    rw [Bruhat.zeroEntry]
    simpa only [Bruhat.oppositePhase, Bruhat.reduceSlot, Units.val_one, map_one, one_mul] using
      zeroRootPhase_eq_lowKernel p hp2 nu M L
  have hh : Bruhat.highEntry p (nu : k) half 1 M L =
      sameSignKernel p (2*(p : R)) half 1 M L := by
    simp only [Bruhat.highEntry, Bruhat.samePhase, hN, sameSignKernel]
  change T p nu (EuclideanSpace.single L 1) M =
    sameSignKernel p (2*(p : R)) half 1 M L +
      shortZeroRootKernel p nu (shortLowIndex p hp2 a) (shortLowIndex p hp2 b)
  rw [ht, Bruhat.torusEntry, hh, hz, shortLowIndex_eq, shortLowIndex_eq]

/-- Canonical arithmetic index of the same short compression. -/
def shortTMatrix (ho : Odd p) (hp2 : p ≠ 2) : Matrix (Arithmetic.ShortSlot p) (Arithmetic.ShortSlot p) ℂ :=
  (balancedShortT p hp2).submatrix
    (Arithmetic.shortIndex p ho) (Arithmetic.shortIndex p ho)

theorem shortTMatrix_concrete (ho : Odd p) (hp2 : p ≠ 2) :
    shortTMatrix p ho hp2 = Arithmetic.integerShortT p (twoLowUnit p hp2) :=
  (Arithmetic.shortRestriction_reindex p hp2 ho (ambientWeylMatrix p hp2)).symm

/-- The actual double short compression, with counting-measure input and output. -/
def T_o (ho : Odd p) (hp2 : p ≠ 2) :
    L2 (Arithmetic.ShortSlot p) →L[ℂ] L2 (Arithmetic.ShortSlot p) :=
  Matrix.toEuclideanCLM (n := Arithmetic.ShortSlot p) (𝕜 := ℂ) (shortTMatrix p ho hp2)

end ConcreteShort

/-- The full supercontraction with exactly the two named analytic inputs. -/
theorem shortOperatorBound (hbox : ShortBoxLatticeInput) (hk : KatzTwistedKloostermanInput)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (ho : Odd p) (hp2 : p ≠ 2),
      ‖T_o p ho hp2‖ ≤ C * (p : ℝ) ^ (-(9 / 8) + ε) := by
  obtain ⟨C,hC,h⟩ := shortHighNorm_of_lattice hbox hε
  refine ⟨C+2,by linarith,?_⟩
  intro p hp ho hp2
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.pos
  let Z := shortZeroMatrix p hp2
  have hZ : ‖Z‖ ≤ 2 * (p : ℝ) ^ (-(3/2) : ℝ) :=
    shortZeroRootCLM_Katz p hk ho (twoLowUnit p hp2)
  have hZ' := (reindex_operatorNorm_le Z (shortLowIndex p hp2)).trans hZ
  have hZ'' : ‖Z.submatrix (shortLowIndex p hp2) (shortLowIndex p hp2)‖ ≤
      2 * (p : ℝ) ^ (-(9/8)+ε) :=
    hZ'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)) (by norm_num))
  have hT :
      ‖balancedShortT p hp2‖ ≤ (C+2) * (p : ℝ) ^ (-(9/8)+ε) := by
    rw [balancedShortT_split p hp2]
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h p ho hp2 1 _ (two_mul_half p hp2)) hZ'')
  rw [T_o, Matrix.l2_opNorm_toEuclideanCLM]
  exact (reindex_operatorNorm_le (balancedShortT p hp2) (Arithmetic.shortIndex p ho)).trans hT

theorem weylDecay (hbox : ShortBoxLatticeInput) (hk : KatzTwistedKloostermanInput)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (ho : Odd p) (hp2 : p ≠ 2),
      ‖⟪Arithmetic.mangoldtV p, T_o p ho hp2 (Arithmetic.mangoldtA p)⟫_ℂ‖ ≤
        C * (p : ℝ) ^ (-(1/8)+ε) := by
  have hε' : 0 < ε/2 := by positivity
  obtain ⟨C,hC,h⟩ := shortOperatorBound hbox hk hε'
  let A := (Real.log 4 + 4) * 2 * (2:ℝ)^(ε/2) / (ε/2)
  have hA : 0 < A := by
    unfold A
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  refine ⟨C*A,mul_pos hC hA,?_⟩
  intro p hp ho hp2
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  let v := Arithmetic.mangoldtV p
  let a := Arithmetic.mangoldtA p
  let T := T_o p ho hp2
  calc
    _ ≤ ‖v‖ * ‖T a‖ := norm_inner_le_norm _ _
    _ ≤ ‖T‖ * (‖v‖ * ‖a‖) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (T.le_opNorm a) (norm_nonneg v)
    _ ≤ (C * (p : ℝ) ^ (-(9/8)+ε/2)) * (A * (p : ℝ) ^ (1+ε/2)) := by
      exact mul_le_mul (h p ho hp2) (Arithmetic.mangoldtNormProduct_rpow hε' hp.out.pos)
        (by positivity) (by positivity)
    _ = (C*A) * ((p : ℝ) ^ (-(9/8)+ε/2) * (p : ℝ) ^ (1+ε/2)) := by ring
    _ = _ := by rw [← Real.rpow_add hp']; congr 2; ring

theorem shortInverseBound (hbox : ShortBoxLatticeInput) (hk : KatzTwistedKloostermanInput)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (ho : Odd p) (hp2 : p ≠ 2)
      (D E L R : L2 (Arithmetic.ShortSlot p) →L[ℂ] L2 (Arithmetic.ShortSlot p))
      (B : ℂ) (ε₀ : ℝ),
      Module.finrank ℂ (LinearMap.range D.toLinearMap) < Module.finrank ℂ (L2 (Arithmetic.ShortSlot p)) →
      ‖E‖ ≤ ε₀ →
      ContinuousLinearMap.id ℂ _ - D = B • L.adjoint.comp ((T_o p ho hp2).comp R) + E →
      ((1-ε₀)/C) * (p : ℝ) ^ (9/8-ε) ≤ ‖B‖ * ‖L‖ * ‖R‖ := by
  obtain ⟨C,hC,h⟩ := shortOperatorBound hbox hk hε
  refine ⟨C,hC,?_⟩
  intro p hp ho hp2 D E L R B ε₀ hD hE hModel
  exact improvedInverseCost D E L R (T_o p ho hp2) B ε₀ p ε C (Nat.cast_pos.mpr hp.out.pos)
    hC hD hE (h p ho hp2) hModel

end FareyGoldbach.ModP2SeesawSupercontraction
