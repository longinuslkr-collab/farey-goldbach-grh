module

public import Mathlib

@[expose] public section

open scoped BigOperators ComplexConjugate
noncomputable section
namespace FareyGoldbach.ModP2Seesaw

abbrev ModP2 (p : ℕ) := ZMod (p ^ 2)
abbrev UnitP2 (p : ℕ) := (ModP2 p)ˣ
abbrev LowUnit (p : ℕ) := (ZMod p)ˣ
abbrev HighIndex (p : ℕ) := LowUnit p × LowUnit p
abbrev L2 (ι : Type*) [Fintype ι] := EuclideanSpace ℂ ι

def p2UnitInverse {p : ℕ} (u : UnitP2 p) : ModP2 p := ↑(u⁻¹)

theorem p2_mul_unitInverse {p : ℕ} (u : UnitP2 p) :
    (u : ModP2 p) * p2UnitInverse u = 1 := u.val_inv

def evenKloosterman (p : ℕ) [NeZero p] (ν : LowUnit p)
    (χ : LowUnit p →* ℂˣ) : ℂ :=
  ∑ r : LowUnit p, (χ r : ℂ) * ZMod.stdAddChar
    (-(ν : ZMod p) * ((r : ZMod p) + ((r⁻¹ : LowUnit p) : ZMod p)))

/-- The external character-sum bound, used as an explicit theorem premise. -/
def KatzEvenKloostermanBound : Prop :=
  ∀ (p : ℕ) (hp : Nat.Prime p) (_hodd : Odd p),
    letI : NeZero p := ⟨hp.ne_zero⟩
    ∀ (ν : LowUnit p) (χ : LowUnit p →* ℂˣ), χ (-1) = 1 →
      ‖evenKloosterman p ν χ‖ ≤ 2 * Real.sqrt (p : ℝ)

section DigitMonomial
variable {ι G : Type*}

/-- Low residue and nonzero frequency permutation in the same-sign block. -/
def sameSignPermutation [CommGroup G] (four negFour : G) : G × G ≃ G × G where
  toFun x := (x.1 * x.2 ^ 2 / four, negFour / x.2)
  invFun y := (y.1 * four / (negFour / y.2) ^ 2, negFour / y.2)
  left_inv x := by
    obtain ⟨a,b⟩ := x
    have hb : negFour / (negFour / b) = b := by simp
    apply Prod.ext
    · dsimp
      simp only [hb, div_mul_cancel, mul_div_cancel_right]
    · exact hb
  right_inv y := by
    obtain ⟨a,b⟩ := y
    have hb : negFour / (negFour / b) = b := by simp
    apply Prod.ext
    · dsimp
      simp only [div_mul_cancel, mul_div_cancel_right]
    · exact hb

variable [Fintype ι]

/-- Coordinate permutation with a unit phase in every output row. -/
def unitaryMonomial (perm : ι ≃ ι) (phase : ι → ℂ)
    (hphase : ∀ i, ‖phase i‖ = 1) : L2 ι ≃ₗᵢ[ℂ] L2 ι where
  toFun f := WithLp.toLp 2 (fun i => phase i * f.ofLp (perm i))
  invFun f := WithLp.toLp 2 (fun i => (phase (perm.symm i))⁻¹ * f.ofLp (perm.symm i))
  left_inv f := by
    apply WithLp.ofLp_injective 2
    funext i
    change (phase (perm.symm i))⁻¹ * (phase (perm.symm i) * f.ofLp (perm (perm.symm i))) = _
    rw [perm.apply_symm_apply, ← mul_assoc, inv_mul_cancel₀, one_mul]
    exact norm_ne_zero_iff.mp (by rw [hphase]; exact one_ne_zero)
  right_inv f := by
    apply WithLp.ofLp_injective 2
    funext i
    change phase i * ((phase (perm.symm (perm i)))⁻¹ * f.ofLp (perm.symm (perm i))) = _
    rw [perm.symm_apply_apply, ← mul_assoc, mul_inv_cancel₀, one_mul]
    exact norm_ne_zero_iff.mp (by rw [hphase]; exact one_ne_zero)
  map_add' f g := by
    apply WithLp.ofLp_injective 2
    funext i
    exact mul_add _ _ _
  map_smul' c f := by
    apply WithLp.ofLp_injective 2
    funext i
    change phase i * (c * f.ofLp (perm i)) = c * (phase i * f.ofLp (perm i))
    ring
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change (∑ i, ‖phase i * f.ofLp (perm i)‖ ^ 2) = _
    simp only [norm_mul, hphase, one_mul]
    exact Equiv.sum_comp perm (fun i => ‖f.ofLp i‖ ^ 2)

theorem unitaryMonomial_apply (perm : ι ≃ ι) (phase : ι → ℂ)
    (hphase : ∀ i, ‖phase i‖ = 1) (f : L2 ι) (i : ι) :
    (unitaryMonomial perm phase hphase f).ofLp i = phase i * f.ofLp (perm i) := rfl

end DigitMonomial
section DigitFibers
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The fiber mean for the zero digit after undoing the normalized Fourier transform. -/
def digitMean (f : ι × κ → ℂ) (a : ι) : ℂ :=
  (∑ u : κ, f (a, u)) / (Fintype.card κ : ℂ)

private theorem sq_sub_mean_sum [Nonempty κ] (g : κ → ℂ) :
    (∑ u, ‖g u - (∑ v, g v) / (Fintype.card κ : ℂ)‖ ^ 2) =
      (∑ u, ‖g u‖ ^ 2) - ‖∑ u, g u‖ ^ 2 / (Fintype.card κ : ℝ) := by
  let c : ℂ := (∑ v, g v) / (Fintype.card κ : ℂ)
  have hn : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hz : (Fintype.card κ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : ∑ v, g v = (Fintype.card κ : ℂ) * c := by
    dsimp [c]
    field_simp
  have hre : (∑ v, (g v).re) = (Fintype.card κ : ℝ) * c.re := by
    simpa [Complex.mul_re] using congrArg Complex.re hc
  have him : (∑ v, (g v).im) = (Fintype.card κ : ℝ) * c.im := by
    simpa [Complex.mul_im] using congrArg Complex.im hc
  change (∑ u, ‖g u - c‖ ^ 2) = _
  have hpt (u : κ) : ‖g u - c‖ ^ 2 =
      ‖g u‖ ^ 2 + ‖c‖ ^ 2 - (2 * c.re * (g u).re + 2 * c.im * (g u).im) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hscale : ‖∑ u, g u‖ ^ 2 / (Fintype.card κ : ℝ) =
      (Fintype.card κ : ℝ) * ‖c‖ ^ 2 := by
    rw [hc, norm_mul, norm_natCast]
    field_simp
  simp_rw [hpt]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hre, him, hscale]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- In digit coordinates, the high mass is total mass minus the fiber mean energy. -/
theorem highDigit_mass [Nonempty κ] (f : ι × κ → ℂ) :
    (∑ a : ι, ∑ u : κ, ‖f (a,u) - digitMean f a‖ ^ 2) =
      (∑ a : ι, ∑ u : κ, ‖f (a,u)‖ ^ 2) -
        (∑ a : ι, ‖∑ u : κ, f (a,u)‖ ^ 2) / (Fintype.card κ : ℝ) := by
  unfold digitMean
  calc
    _ = ∑ a : ι, ((∑ u : κ, ‖f (a,u)‖ ^ 2) -
        ‖∑ u : κ, f (a,u)‖ ^ 2 / (Fintype.card κ : ℝ)) := by
      exact Finset.sum_congr rfl (fun a _ => sq_sub_mean_sum (fun u => f (a,u)))
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_div]

/-- One occupied lift per residue gives the exact odd-support fraction of (6). -/
theorem highDigit_mass_singleLift [Nonempty κ] (f : ι × κ → ℂ)
    (lift : ι → κ) (hsupp : ∀ a u, u ≠ lift a → f (a,u) = 0) :
    (∑ a : ι, ∑ u : κ, ‖f (a,u) - digitMean f a‖ ^ 2) =
      (1 - (Fintype.card κ : ℝ)⁻¹) * (∑ a : ι, ∑ u : κ, ‖f (a,u)‖ ^ 2) := by
  classical
  have hs (a : ι) : (∑ u : κ, f (a,u)) = f (a,lift a) :=
    Finset.sum_eq_single (lift a) (fun u _ h => hsupp a u h) (by simp)
  have hn (a : ι) : (∑ u : κ, ‖f (a,u)‖ ^ 2) = ‖f (a,lift a)‖ ^ 2 :=
    Finset.sum_eq_single (lift a) (fun u _ h => by simp [hsupp a u h]) (by simp)
  rw [highDigit_mass]
  simp_rw [hs, hn]
  rw [div_eq_mul_inv]
  ring

omit [Fintype κ] in
/-- The square of the fiber Cauchy--Schwarz estimate for the zero digit. -/
theorem digitFiber_sum_norm_sq {S : Finset κ} (f : κ → ℂ) :
    ‖∑ u ∈ S, f u‖ ^ 2 ≤ (S.card : ℝ) * ∑ u ∈ S, ‖f u‖ ^ 2 := by
  calc
    _ ≤ (∑ u ∈ S, ‖f u‖) ^ 2 := by
      gcongr
      exact norm_sum_le S f
    _ ≤ (S.card : ℝ) * ∑ u ∈ S, ‖f u‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun u => ‖f u‖)

end DigitFibers

section DigitPhase
variable (p : ℕ) [NeZero p]

/-- Orthogonality of the two digit-frequency matches used in the high block. -/
theorem digitPhase_sum (k : ZMod p) :
    (∑ u : ZMod p, ZMod.stdAddChar (u * k)) = if k = 0 then (p : ℂ) else 0 := by
  simpa using AddChar.sum_mulShift (ψ := ZMod.stdAddChar) k (ZMod.isPrimitive_stdAddChar p)

end DigitPhase

section EvenConvolution
variable {G J : Type*} [CommGroup G] [Fintype G] [Fintype J]

private def ratioEquiv (s : G) : G ≃ G where
  toFun t := s / t
  invFun t := s / t
  left_inv t := by simp
  right_inv t := by simp

/-- Multiplicative convolution with the normalization used for the zero block. -/
def zeroConvolution (n : ℕ) (k f : G → ℂ) (s : G) : ℂ :=
  (n : ℂ)⁻¹ * ∑ t, k (s / t) * f t

omit [CommGroup G] in
/-- The even lift uses a square-root-of-two factor, hence preserves counting L². -/
theorem pairedEvenLift_mass (pair : J × Bool ≃ G) (f : J → ℂ) :
    (∑ t : G, ‖f (pair.symm t).1 / (Real.sqrt 2 : ℂ)‖ ^ 2) =
      ∑ j : J, ‖f j‖ ^ 2 := by
  rw [← Equiv.sum_comp pair (fun t => ‖f (pair.symm t).1 / (Real.sqrt 2 : ℂ)‖ ^ 2)]
  simp only [Equiv.symm_apply_apply, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fintype.sum_bool]
  ring

/-- The two lifts of a square coordinate contribute exactly the two opposite-sign phases. -/
theorem pairedEvenLift_convolution (n : ℕ) (pair : J × Bool ≃ G) (ε : G)
    (hpair : ∀ j, pair (j, true) = ε * pair (j, false)) (k : G → ℂ)
    (f : J → ℂ) (s : G) :
    zeroConvolution n k (fun t => f (pair.symm t).1) s =
      (n : ℂ)⁻¹ * ∑ j : J,
        (k (s / pair (j, false)) + k (s / (ε * pair (j, false)))) * f j := by
  unfold zeroConvolution
  congr 1
  rw [← Equiv.sum_comp pair (fun t => k (s / t) * f (pair.symm t).1)]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fintype.sum_bool, hpair]
  ring

/-- Inverse multiplicative characters diagonalize the zero-frequency convolution. -/
theorem zeroConvolution_character (n : ℕ) (k : G → ℂ)
    (χ : G →* ℂˣ) (s : G) :
    zeroConvolution n k (fun t => ((χ t)⁻¹ : ℂˣ)) s =
      ((n : ℂ)⁻¹ * ∑ r, (χ r : ℂ) * k r) * ((χ s)⁻¹ : ℂˣ) := by
  unfold zeroConvolution
  rw [← Equiv.sum_comp (ratioEquiv s) (fun t => k (s / t) * ((χ t)⁻¹ : ℂˣ)),
    mul_assoc, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  change k (s / (s / r)) * ((χ (s / r))⁻¹ : ℂˣ) = _
  have h1 : s / (s / r) = r := by simp
  have h2 : (χ (s / r))⁻¹ = χ r * (χ s)⁻¹ := by simp [div_eq_mul_inv]
  rw [h1, h2, Units.val_mul]
  ring

end EvenConvolution

section FrequencyRelations
variable {F : Type*} [Field F]

/-- Solving the root and two digit constraints yields the monomial row (4). -/
theorem sameSignFrequency_match (a c x α γ : F) (ha : a ≠ 0)
    (hx0 : x ≠ 0) (hα0 : α ≠ 0) (h2 : (2 : F) ≠ 0) :
    (x ^ 2 = a * c ∧ α = -2 * c / x ∧ γ = 2 * a / x) ↔
      (x = -a * α / 2 ∧ c = a * α ^ 2 / (2 : F) ^ 2 ∧ γ = -(2 : F) ^ 2 / α) := by
  constructor
  · rintro ⟨hx, hα, hγ⟩
    have hc : c = x ^ 2 / a := (eq_div_iff ha).2 (by simpa [mul_comm] using hx.symm)
    have hax : a * α = -2 * x := by
      rw [hα, hc]
      field_simp
    have hnew : x = -a * α / 2 := (eq_div_iff h2).2 (by linear_combination hax)
    refine ⟨hnew, ?_, ?_⟩
    · rw [hc, hnew]
      field_simp
    · rw [hγ, hnew]
      field_simp
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- In a square class the roots used in the zero block are the paired signs. -/
theorem squareClass_roots (a₀ s t x : F) :
    x ^ 2 = (a₀ * s ^ 2) * (a₀ * t ^ 2) ↔
      x = a₀ * s * t ∨ x = -(a₀ * s * t) := by
  constructor
  · intro hx
    have h : (x - a₀ * s * t) * (x + a₀ * s * t) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · rintro (rfl | rfl) <;> ring

end FrequencyRelations

section FiberBound
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]

/-- The zero digit loses a factor of the supported fiber size divided by the full fiber size. -/
theorem zeroDigit_energy_le (f : ι × κ → ℂ) (support : ι → Finset κ) (L : ℕ)
    (hcard : ∀ a, (support a).card ≤ L)
    (hsupp : ∀ a u, u ∉ support a → f (a,u) = 0) :
    (∑ a : ι, ∑ _u : κ, ‖digitMean f a‖ ^ 2) ≤
      (L : ℝ) / (Fintype.card κ : ℝ) * ∑ a : ι, ∑ u : κ, ‖f (a,u)‖ ^ 2 := by
  classical
  have hpos : 0 < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  have hf : (∑ u ∈ support a, f (a,u)) = ∑ u : κ, f (a,u) :=
    Finset.sum_subset (Finset.subset_univ _) (fun u _ h => hsupp a u h)
  have hn : (∑ u ∈ support a, ‖f (a,u)‖ ^ 2) = ∑ u : κ, ‖f (a,u)‖ ^ 2 :=
    Finset.sum_subset (Finset.subset_univ _) (fun u _ h => by simp [hsupp a u h])
  have h := digitFiber_sum_norm_sq (S := support a) (fun u => f (a,u))
  rw [hf, hn] at h
  have hL : ‖∑ u : κ, f (a,u)‖ ^ 2 ≤
      (L : ℝ) * ∑ u : κ, ‖f (a,u)‖ ^ 2 :=
    h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard a)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  calc
    _ = ‖∑ u : κ, f (a,u)‖ ^ 2 / (Fintype.card κ : ℝ) := by
      simp only [digitMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_div,
        Complex.norm_natCast, div_pow]
      field_simp
    _ ≤ _ := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hL hpos.le

end FiberBound

/-- Applying Katz's explicit premise to an even multiplicative character. -/
theorem evenKloosterman_bound_of_Katz (hk : KatzEvenKloostermanBound)
    (p : ℕ) (hp : Nat.Prime p) (ho : Odd p) (ν : LowUnit p)
    (χ : LowUnit p →* ℂˣ) (he : χ (-1) = 1) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    ‖evenKloosterman p ν χ‖ ≤ 2 * Real.sqrt (p : ℝ) :=
  hk p hp ho ν χ he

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

open scoped InnerProductSpace
section PrimitivePairing
variable {ι H : Type*} [Fintype ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The norm identity of (9) for a family of orthogonal self-adjoint projections. -/
theorem primitiveProjection_norm_sum (P : ι → H →L[ℂ] H)
    (hsa : ∀ b, (P b).adjoint = P b)
    (horth : ∀ b c, b ≠ c → (P b).comp (P c) = 0) (x : H) :
    (∑ b, ‖P b x‖ ^ 2) = ‖∑ b, P b x‖ ^ 2 := by
  classical
  have hcross (b c : ι) (hbc : b ≠ c) :
      ⟪P b x, P c x⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hsa]
    have h := congrArg (fun A : H →L[ℂ] H => A x) (horth b c hbc)
    change P b (P c x) = 0 at h
    simp [h]
  have hsum : ⟪∑ b, P b x, ∑ b, P b x⟫_ℂ =
      ∑ b, ⟪P b x, P b x⟫_ℂ := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro b _
    rw [inner_sum]
    exact Finset.sum_eq_single b (fun c _ hcb => hcross b c hcb.symm) (by simp)
  have hre (y : H) : (inner ℂ y y).re = ‖y‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) y).symm
  have hreal := congrArg (Complex.reCLM : ℂ →L[ℝ] ℝ) hsum
  rw [map_sum] at hreal
  simpa only [Complex.reCLM_apply, hre] using hreal.symm

/-- The pairing half of (9), with the aggregate projection displayed explicitly. -/
theorem primitiveProjection_pairing_sum (P : ι → H →L[ℂ] H) (F : H →L[ℂ] H)
    (hsa : ∀ b, (P b).adjoint = P b) (hidem : ∀ b y, P b (P b y) = P b y)
    (hcomm : ∀ b y, P b (F y) = F (P b y)) (x y : H) :
    (∑ b, ⟪P b x, F (P b y)⟫_ℂ) = ⟪x, F (∑ b, P b y)⟫_ℂ := by
  rw [map_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← ContinuousLinearMap.adjoint_inner_right, hsa, hcomm, hidem]

end PrimitivePairing

/-- An odd Fermat-form prime greater than five has exponent divisible by four. -/
theorem fermat_exponent_four {p j : ℕ} (hp : Nat.Prime p) (h5 : 5 < p)
    (hpow : p = 2 ^ j + 1) : 4 ∣ j := by
  have hodd : ¬ j % 2 = 1 := by
    intro h
    obtain ⟨k,hk⟩ : ∃ k, j = 2*k+1 := ⟨j/2, by omega⟩
    have h3 : (p : ZMod 3) = 0 := by
      rw [hpow, hk]
      push_cast
      rw [pow_add, pow_mul, show (2 : ZMod 3)^2 = 1 by decide, one_pow, one_mul]
      decide
    have hd : 3 ∣ p := (ZMod.natCast_eq_zero_iff p 3).mp h3
    rcases (Nat.dvd_prime hp).mp hd with hh | hh <;> omega
  by_contra hn
  obtain ⟨k,hk⟩ : ∃ k, j = 4*k+2 := ⟨j/4, by omega⟩
  have hmod : (p : ZMod 5) = 0 := by
    rw [hpow, hk]
    push_cast
    rw [pow_add, pow_mul, show (2 : ZMod 5)^4 = 1 by decide, one_pow, one_mul]
    decide
  have hd : 5 ∣ p := (ZMod.natCast_eq_zero_iff p 5).mp hmod
  rcases (Nat.dvd_prime hp).mp hd with hh | hh <;> omega

/-- The prime-power criterion for a double occupied odd/even fiber. -/
theorem primePower_odd_partner_only_five {p j : ℕ} (hp : Nat.Prime p) (hj : 0 < j)
    (hpow : p = 2 ^ j + 1) (hpartner : IsPrimePow (p - 2)) : p = 5 := by
  by_contra hp5
  by_cases h5 : 5 < p
  · obtain ⟨k,hk⟩ := fermat_exponent_four hp h5 hpow
    have hn : (p - 2 : ℕ) + 1 = 2 ^ j := by omega
    have h15 : ((p - 2 : ℕ) : ZMod 15) = 0 := by
      have hh := congrArg (fun n : ℕ => (n : ZMod 15)) hn
      push_cast at hh
      rw [hk, pow_mul, show (2 : ZMod 15)^4 = 1 by decide, one_pow] at hh
      exact add_right_cancel (hh.trans (zero_add 1).symm)
    have hd : 15 ∣ p-2 := (ZMod.natCast_eq_zero_iff (p-2) 15).mp h15
    obtain ⟨r,e,hr,_,he⟩ := (isPrimePow_nat_iff _).mp hpartner
    have h3 : 3 ∣ r := (show Nat.Prime 3 by decide).dvd_of_dvd_pow ((by rw [he]; exact (by decide : 3 ∣ 15).trans hd))
    have h5' : 5 ∣ r := (show Nat.Prime 5 by decide).dvd_of_dvd_pow ((by rw [he]; exact (by decide : 5 ∣ 15).trans hd))
    rcases (Nat.dvd_prime hr).mp h3 with h3 | h3 <;>
      rcases (Nat.dvd_prime hr).mp h5' with h5' | h5' <;> omega
  · have hneg : p ≠ 4 := by
      intro hh
      rw [hh] at hp
      exact (by decide : ¬ Nat.Prime 4) hp
    have h3 : p = 3 := by
      have hlt : 1 < 2 ^ j := one_lt_pow' (by decide : 1 < (2 : ℕ)) hj.ne'
      omega
    rw [h3] at hpartner
    exact (by decide : ¬ IsPrimePow (3-2 : ℕ)) hpartner

/-- The stationary same-sign digit sum has a single allowed root and column. -/
theorem sameSign_digitEntry {F : Type*} [Field F] [DecidableEq F] [Fintype Fˣ]
    (n : ℕ) (a c α γ : Fˣ) (phase : Fˣ → ℂ) (h2 : (2 : F) ≠ 0) :
    let x0 : Fˣ := Units.mk0 (-(a : F) * (α : F) / 2)
      (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr a.ne_zero) α.ne_zero) h2)
    (n : ℂ)⁻¹ * (∑ x : Fˣ,
      if (x : F) ^ 2 = (a : F) * (c : F) ∧
        (α : F) = -2 * (c : F) / (x : F) ∧ (γ : F) = 2 * (a : F) / (x : F)
      then phase x else 0) =
      if (c : F) = (a : F) * (α : F) ^ 2 / (2 : F) ^ 2 ∧
        (γ : F) = -(2 : F) ^ 2 / (α : F)
      then (n : ℂ)⁻¹ * phase x0 else 0 := by
  classical
  dsimp only
  let x0 : Fˣ := Units.mk0 (-(a : F) * (α : F) / 2)
    (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr a.ne_zero) α.ne_zero) h2)
  change _ = if _ then (n : ℂ)⁻¹ * phase x0 else 0
  have hmatch (x : Fˣ) :
      ((x : F) ^ 2 = (a : F) * (c : F) ∧
        (α : F) = -2 * (c : F) / (x : F) ∧ (γ : F) = 2 * (a : F) / (x : F)) ↔
      x = x0 ∧ (c : F) = (a : F) * (α : F) ^ 2 / (2 : F) ^ 2 ∧
        (γ : F) = -(2 : F) ^ 2 / (α : F) := by
    rw [sameSignFrequency_match _ _ _ _ _ a.ne_zero x.ne_zero α.ne_zero h2]
    constructor
    · rintro ⟨h,hc,hγ⟩
      exact ⟨Units.ext h,hc,hγ⟩
    · rintro ⟨rfl,hc,hγ⟩
      exact ⟨rfl,hc,hγ⟩
  simp_rw [hmatch]
  split_ifs with h
  · simp [h]
  · simp [h]

end FareyGoldbach.ModP2Seesaw

open scoped BigOperators

namespace FareyGoldbach.ModP2Seesaw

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

end FareyGoldbach.ModP2Seesaw

open scoped BigOperators

namespace FareyGoldbach.ModP2Seesaw

noncomputable section

section Ramanujan

variable (p : ℕ) [Fact p.Prime]

local instance besselPrimeNeZero : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
local instance besselSquareNeZero : NeZero (p * p) := ⟨mul_ne_zero (NeZero.ne p) (NeZero.ne p)⟩

/-- Reduction of a residue modulo `p²` modulo `p`. -/
def besselRed : ZMod (p * p) →+* ZMod p :=
  ZMod.castHom (dvd_mul_right p p) (ZMod p)

/-- The natural representatives of the multiples of `p` modulo `p²`. -/
def besselMulP (x : ZMod p) : ZMod (p * p) := ((p * x.val : ℕ) : ZMod (p * p))

theorem besselRed_natCast (x : ℕ) : besselRed p (x : ZMod (p * p)) = (x : ZMod p) :=
  map_natCast (besselRed p) x

theorem bessel_isUnit_iff_red_ne (x : ZMod (p * p)) : IsUnit x ↔ besselRed p x ≠ 0 := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
  simp only [besselRed_natCast, ne_eq, ZMod.natCast_eq_zero_iff, ZMod.isUnit_iff_coprime]
  calc
    _ ↔ (p * p).Coprime n := Nat.coprime_comm
    _ ↔ p.Coprime n := by rw [Nat.coprime_mul_iff_left, and_self]
    _ ↔ _ := Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)

private theorem besselMulP_val (x : ZMod p) : (besselMulP p x).val = p * x.val := by
  exact ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left x.val_lt (NeZero.pos p))

private theorem besselRed_mulP (x : ZMod p) : besselRed p (besselMulP p x) = 0 := by
  simp [besselMulP]

private theorem besselMulP_injective : Function.Injective (besselMulP p) := by
  intro a b h
  apply ZMod.val_injective p
  have hv : p * a.val = p * b.val := by simpa only [besselMulP_val] using congrArg ZMod.val h
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos p) hv

private theorem besselMulP_surj (x : ZMod (p * p)) (hx : besselRed p x = 0) :
    ∃ a, besselMulP p a = x := by
  obtain ⟨a, ha⟩ : p ∣ x.val := by
    rw [← ZMod.natCast_zmod_val x, besselRed_natCast, ZMod.natCast_eq_zero_iff] at hx
    exact hx
  have hlt : a < p := by
    have hv : p * a < p * p := ha ▸ x.val_lt
    exact (Nat.mul_lt_mul_left (NeZero.pos p)).mp hv
  refine ⟨(a : ZMod p), ?_⟩
  apply ZMod.val_injective (p * p)
  rw [besselMulP_val, ZMod.val_natCast_of_lt hlt, ← ha]

private noncomputable def besselNonunitEquiv : ZMod p ≃ { x : ZMod (p * p) // ¬ IsUnit x } :=
  Equiv.ofBijective (fun x ↦ ⟨besselMulP p x, fun h ↦
      (bessel_isUnit_iff_red_ne p _).mp h (besselRed_mulP p x)⟩)
    ⟨fun _ _ h ↦ besselMulP_injective p (congrArg Subtype.val h), fun x ↦ by
      obtain ⟨a, ha⟩ := besselMulP_surj p x.1 (not_ne_iff.mp
        (fun h ↦ x.2 ((bessel_isUnit_iff_red_ne p _).mpr h)))
      exact ⟨a, Subtype.ext ha⟩⟩

private noncomputable def besselUnitEquiv : (ZMod (p * p))ˣ ≃ { x : ZMod (p * p) // IsUnit x } :=
  Equiv.ofBijective (fun x ↦ ⟨x, x.isUnit⟩)
    ⟨fun _ _ h ↦ Units.ext (congrArg Subtype.val h), fun x ↦ by
      obtain ⟨a, ha⟩ := x.2
      exact ⟨a, Subtype.ext ha⟩⟩

theorem bessel_addChar_mulP (x : ZMod p) (t : ZMod (p * p)) :
    ZMod.stdAddChar (besselMulP p x * t) = ZMod.stdAddChar (x * besselRed p t) := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective t
  rw [besselRed_natCast]
  have hx : x * (n : ZMod p) = (x.val : ZMod p) * (n : ZMod p) := by
    rw [ZMod.natCast_zmod_val]
  rw [hx]
  unfold besselMulP
  simp only [← Nat.cast_mul]
  rw [← Int.cast_natCast (R := ZMod (p * p)), ← Int.cast_natCast (R := ZMod p),
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  field_simp

theorem bessel_sum_addChar (n : ℕ) [NeZero n] (t : ZMod n) :
    ∑ x : ZMod n, ZMod.stdAddChar (t * x) = if t = 0 then (n : ℂ) else 0 := by
  by_cases h : t = 0
  · simp [h, ZMod.card]
  · rw [ite_eq_right h]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)

/-- Ramanujan sum over the units of `ℤ / p²ℤ`. -/
def besselRamanujan (t : ZMod (p * p)) : ℂ :=
  ∑ b : (ZMod (p * p))ˣ, ZMod.stdAddChar (t * (b : ZMod (p * p)))

theorem bessel_ramanujan (t : ZMod (p * p)) :
    besselRamanujan p t = (if t = 0 then ((p * p : ℕ) : ℂ) else 0)
      - (if besselRed p t = 0 then (p : ℂ) else 0) := by
  classical
  have hu := Fintype.sum_equiv (besselUnitEquiv p)
    (fun b : (ZMod (p * p))ˣ ↦ ZMod.stdAddChar (t * (b : ZMod (p * p))))
    (fun b : {b : ZMod (p * p) // IsUnit b} ↦ ZMod.stdAddChar (t * b.1)) (fun _ ↦ rfl)
  have hnu := Fintype.sum_equiv (besselNonunitEquiv p)
    (fun x : ZMod p ↦ ZMod.stdAddChar (t * besselMulP p x))
    (fun b : {b : ZMod (p * p) // ¬ IsUnit b} ↦ ZMod.stdAddChar (t * b.1)) (fun _ ↦ rfl)
  have h := Fintype.sum_subtype_add_sum_subtype (fun b : ZMod (p * p) ↦ IsUnit b)
     (fun b ↦ ZMod.stdAddChar (t * b))
  have hn : ∑ x : ZMod p, ZMod.stdAddChar (t * besselMulP p x) =
      if besselRed p t = 0 then (p : ℂ) else 0 := by
    calc
      _ = ∑ x : ZMod p, ZMod.stdAddChar (besselRed p t * x) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [mul_comm t, bessel_addChar_mulP, mul_comm x]
      _ = _ := bessel_sum_addChar p _
  rw [← hu, ← hnu, hn, bessel_sum_addChar (p * p) t] at h
  exact eq_sub_of_add_eq h

theorem bessel_ramanujan_primitive (b t : ZMod (p * p)) (hb : IsUnit b) :
    besselRamanujan p (b * t) = (if t = 0 then ((p * p : ℕ) : ℂ) else 0)
      - (if besselRed p t = 0 then (p : ℂ) else 0) := by
  have hbt : b * t = 0 ↔ t = 0 := by
    obtain ⟨g, rfl⟩ := hb
    constructor
    · intro h
      have hg := congrArg (fun v : ZMod (p * p) ↦ (↑g⁻¹ : ZMod (p * p)) * v) h
      simpa [← mul_assoc] using hg
    · rintro rfl
      simp
  have hbr : besselRed p (b * t) = 0 ↔ besselRed p t = 0 := by
    rw [map_mul, mul_eq_zero]
    exact or_iff_right ((bessel_isUnit_iff_red_ne p b).mp hb)
  simp only [bessel_ramanujan, hbt, hbr]

theorem bessel_ramanujan_conductor_one (b t : ZMod (p * p))
    (hb : b ≠ 0) (hb0 : besselRed p b = 0) :
    besselRamanujan p (b * t) = (if besselRed p t = 0 then ((p * p : ℕ) : ℂ) else 0) - p := by
  obtain ⟨x, rfl⟩ := besselMulP_surj p b hb0
  have hx : x ≠ 0 := by
    intro h
    apply hb
    simp [h, besselMulP]
  have hbt : besselMulP p x * t = 0 ↔ besselRed p t = 0 := by
    rw [← ZMod.injective_stdAddChar.eq_iff, bessel_addChar_mulP,
      AddChar.map_zero_eq_one, ← (ZMod.stdAddChar (N := p)).map_zero_eq_one,
      ZMod.injective_stdAddChar.eq_iff, mul_eq_zero, or_iff_right hx]
  have hbr : besselRed p (besselMulP p x * t) = 0 := by rw [map_mul, hb0, zero_mul]
  simp only [bessel_ramanujan, hbt, hbr, ite_true]

theorem bessel_ramanujan_zero :
    besselRamanujan p 0 = ((p * p : ℕ) : ℂ) - p := by
  simp [bessel_ramanujan]

abbrev BesselOpen := (ZMod (p * p))ˣ × (ZMod (p * p))ˣ × ZMod (p * p)

def besselShear (r : ZMod (p * p)) (z : BesselOpen p) : BesselOpen p :=
  (z.1, z.2.1, z.2.2 + r * ((z.1 * z.2.1 : (ZMod (p * p))ˣ) : ZMod (p * p)))

/-- The Fourier projector onto the character `r ↦ e(b*r)` of the shear group. -/
def besselShearProjector (b : ZMod (p * p)) (f : BesselOpen p → ℂ) (z : BesselOpen p) : ℂ :=
  ((p * p : ℕ) : ℂ)⁻¹ * ∑ r : ZMod (p * p), ZMod.stdAddChar (-(b * r)) * f (besselShear p r z)

theorem bessel_shearProjector_character (b r : ZMod (p * p)) (f : BesselOpen p → ℂ)
    (z : BesselOpen p) :
    besselShearProjector p b f (besselShear p r z) =
      ZMod.stdAddChar (b * r) * besselShearProjector p b f z := by
  unfold besselShearProjector
  rw [mul_left_comm]
  apply congrArg (fun z : ℂ ↦ (((p * p : ℕ) : ℂ))⁻¹ * z)
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight r : ZMod (p * p) ≃ ZMod (p * p))
    (fun x ↦ ZMod.stdAddChar (-(b * x)) * f (besselShear p x (besselShear p r z)))
    (fun x ↦ ZMod.stdAddChar (b * r) *
      (ZMod.stdAddChar (-(b * x)) * f (besselShear p x z))) (fun x ↦ ?_)
  change ZMod.stdAddChar (-(b * x)) * f (besselShear p x (besselShear p r z)) =
    ZMod.stdAddChar (b * r) * (ZMod.stdAddChar (-(b * (x + r))) *
      f (besselShear p (x + r) z))
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]
  have harg : b * r + -(b * (x + r)) = -(b * x) := by ring
  have hshear : besselShear p x (besselShear p r z) = besselShear p (x + r) z := by
    rcases z with ⟨u, v, m⟩
    simp only [besselShear]
    congr 2
    ring
  rw [harg, hshear]

theorem bessel_shearProjector_comp (b c : ZMod (p * p)) (f : BesselOpen p → ℂ)
    (z : BesselOpen p) :
    besselShearProjector p b (besselShearProjector p c f) z =
      if b = c then besselShearProjector p c f z else 0 := by
  classical
  change (((p * p : ℕ) : ℂ))⁻¹ * ∑ r : ZMod (p * p),
    ZMod.stdAddChar (-(b * r)) * besselShearProjector p c f (besselShear p r z) = _
  have key (r : ZMod (p * p)) :
      ZMod.stdAddChar (-(b * r)) * besselShearProjector p c f (besselShear p r z) =
      ZMod.stdAddChar ((c - b) * r) * besselShearProjector p c f z := by
    rw [bessel_shearProjector_character, ← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [key]
  rw [← Finset.sum_mul, bessel_sum_addChar]
  have hq : (((p * p : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast NeZero.ne (p * p)
  by_cases h : b = c
  · subst c
    simp only [sub_self, ite_true]
    rw [inv_mul_cancel_left₀ hq]
  · have hcb : c - b ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp only [ite_eq_right hcb, zero_mul, mul_zero, ite_eq_right h]

theorem bessel_shearProjector_sum (f : BesselOpen p → ℂ) (z : BesselOpen p) :
    ∑ b : ZMod (p * p), besselShearProjector p b f z = f z := by
  classical
  unfold besselShearProjector
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, mul_comm _ _, ← neg_mul, bessel_sum_addChar, neg_eq_zero]
  have hq : (((p * p : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast NeZero.ne (p * p)
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [mul_comm (f _), inv_mul_cancel_left₀ hq]
  simp [besselShear]

/-- The complex-valued cardinality of the unit group modulo `p²`. -/
def besselPhi : ℂ := (p : ℂ) * ((p : ℂ) - 1)

private theorem bessel_p_sub_one_ne : (p : ℂ) - 1 ≠ 0 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hp' : p ≠ 1 := hp.ne'
  exact sub_ne_zero.mpr (by exact_mod_cast hp')

private theorem besselPhi_ne : besselPhi p ≠ 0 :=
  mul_ne_zero (by exact_mod_cast NeZero.ne p) (bessel_p_sub_one_ne p)

/-- The matrix of the compressed shear projector is the normalized Ramanujan kernel. -/
def besselRootKernel (b M M' : ZMod (p * p)) : ℂ :=
  besselRamanujan p (b * (M' - M)) / (((p * p : ℕ) : ℂ) * besselPhi p)

theorem bessel_rootKernel_primitive (b M M' : ZMod (p * p)) (hb : IsUnit b) :
    besselRootKernel p b M M' =
    ((if M' = M then ((p * p : ℕ) : ℂ) else 0) -
      (if besselRed p M' = besselRed p M then (p : ℂ) else 0)) /
      (((p * p : ℕ) : ℂ) * besselPhi p) := by
  simp only [besselRootKernel, bessel_ramanujan_primitive _ _ _ hb, map_sub, sub_eq_zero]

theorem bessel_rootKernel_conductor_one (b M M' : ZMod (p * p))
    (hb : b ≠ 0) (hb0 : besselRed p b = 0) :
    besselRootKernel p b M M' =
    ((if besselRed p M' = besselRed p M then ((p * p : ℕ) : ℂ) else 0) - (p : ℂ)) /
      (((p * p : ℕ) : ℂ) * besselPhi p) := by
  simp only [besselRootKernel, bessel_ramanujan_conductor_one _ _ _ hb hb0, map_sub, sub_eq_zero]

theorem bessel_rootKernel_trivial (M M' : ZMod (p * p)) :
    besselRootKernel p 0 M M' = (((p * p : ℕ) : ℂ))⁻¹ := by
  rw [besselRootKernel, zero_mul, bessel_ramanujan_zero, besselPhi]
  push_cast
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp [hp, bessel_p_sub_one_ne]

/-- The conductor-one projector on unit low slots, lifted constantly in the high digit. -/
def besselConductorOneLow (f : (ZMod p)ˣ → ℂ) (a : (ZMod p)ˣ) : ℂ :=
  ((p : ℂ) * f a - ∑ b : (ZMod p)ˣ, f b) / besselPhi p

theorem bessel_conductorOneLow_sum (f : (ZMod p)ˣ → ℂ) (a : (ZMod p)ˣ) :
    ∑ b : (ZMod p)ˣ, ∑ _ : ZMod p,
      (((if a = b then ((p * p : ℕ) : ℂ) else 0) - (p : ℂ)) /
        (((p * p : ℕ) : ℂ) * besselPhi p)) * f b = besselConductorOneLow p f a := by
  classical
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_mul]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have key (b : (ZMod p)ˣ) :
      (p : ℂ) * ((((if a = b then (p : ℂ) * p else 0) - (p : ℂ)) /
          ((p : ℂ) * p * besselPhi p)) * f b) =
        ((if a = b then (p : ℂ) * f b else 0) - f b) / besselPhi p := by
    by_cases h : a = b
    · simp only [h, ite_true]
      field_simp [hp, besselPhi_ne]
    · simp only [h, ite_false]
      field_simp [hp, besselPhi_ne]
      ring
  simp_rw [key, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
  simp [besselConductorOneLow, div_eq_mul_inv]

theorem bessel_conductorOneLow_constant (c : ℂ) (a : (ZMod p)ˣ) :
    besselConductorOneLow p (fun _ ↦ c) a = (besselPhi p)⁻¹ * c := by
  classical
  simp only [besselConductorOneLow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime),
    Nat.cast_sub (Nat.one_le_of_lt (Fact.out : p.Prime).one_lt), Nat.cast_one]
  ring

theorem bessel_conductorOneLow_sum_zero (f : (ZMod p)ˣ → ℂ) (a : (ZMod p)ˣ)
    (hf : ∑ b : (ZMod p)ˣ, f b = 0) :
    besselConductorOneLow p f a = ((p : ℂ) - 1)⁻¹ * f a := by
  rw [besselConductorOneLow, hf, sub_zero, besselPhi]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp [hp, bessel_p_sub_one_ne]

/-- Unnormalized coordinate indicator of a slot in the unit-coordinate shell chart. -/
def besselSlotIndicator (M : ZMod (p * p)) (z : BesselOpen p) : ℂ :=
  if z.2.2 = M then 1 else 0

theorem bessel_shearProjector_slot_value (b M M' : ZMod (p * p))
    (u v : (ZMod (p * p))ˣ) :
    besselShearProjector p b (besselSlotIndicator p M) (u, v, M') =
      (((p * p : ℕ) : ℂ))⁻¹ *
        ZMod.stdAddChar (b * (M' - M) * (↑((u * v)⁻¹) : ZMod (p * p))) := by
  classical
  let w : (ZMod (p * p))ˣ := u * v
  let a : ZMod (p * p) := (M - M') * (↑w⁻¹ : ZMod (p * p))
  have key (r : ZMod (p * p)) : M' + r * ↑w = M ↔ r = a := by
    constructor
    · intro h
      have hr : r * ↑w = M - M' := eq_sub_of_add_eq' h
      calc
        r = r * ↑w * (↑w⁻¹ : ZMod (p * p)) := by
          rw [mul_assoc, Units.mul_inv, mul_one]
        _ = a := by rw [hr]
    · rintro rfl
      simp [a, mul_assoc]
  change (((p * p : ℕ) : ℂ))⁻¹ * ∑ r : ZMod (p * p),
    ZMod.stdAddChar (-(b * r)) * (if M' + r * ↑w = M then 1 else 0) = _
  simp only [key, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have harg : -(b * a) = b * (M' - M) * (↑w⁻¹ : ZMod (p * p)) := by
    unfold a
    ring
  rw [harg]

/-- Summing the projector slot values over the two unit coordinates gives the normalized kernel. -/
theorem bessel_shearProjector_slot_matrix (b M M' : ZMod (p * p)) :
    (∑ u : (ZMod (p * p))ˣ, ∑ v : (ZMod (p * p))ˣ,
      besselShearProjector p b (besselSlotIndicator p M) (u, v, M')) / (besselPhi p) ^ 2 =
      besselRootKernel p b M M' := by
  classical
  have ht : ((Fintype.card (ZMod (p * p))ˣ : ℕ) : ℂ) = besselPhi p := by
    rw [ZMod.card_units_eq_totient, ← pow_two, Nat.totient_prime_pow (Fact.out : p.Prime)
      (by decide : 0 < 2)]
    simp [besselPhi, Nat.cast_sub (Nat.one_le_of_lt (Fact.out : p.Prime).one_lt)]
  have hsum (u : (ZMod (p * p))ˣ) :
      ∑ v : (ZMod (p * p))ˣ,
        ZMod.stdAddChar (b * (M' - M) * (↑((u * v)⁻¹) : ZMod (p * p))) =
        besselRamanujan p (b * (M' - M)) := by
    exact ((Equiv.mulLeft u).trans (Equiv.inv _)).sum_comp
      (fun v : (ZMod (p * p))ˣ ↦ ZMod.stdAddChar (b * (M' - M) * (v : ZMod (p * p))))
  simp_rw [bessel_shearProjector_slot_value, ← Finset.mul_sum, hsum]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ht]
  unfold besselRootKernel
  have hp : (((p * p : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast NeZero.ne (p * p)
  field_simp [hp, besselPhi_ne]

end Ramanujan

end

end FareyGoldbach.ModP2Seesaw

namespace FareyGoldbach.ModP2Seesaw

open scoped InnerProductSpace

section OperatorBounds

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem shortCompressionNorm_le
    (T_hi T₀ P₀ P₁ P₂ : H →L[ℂ] H) (α β A₁ A₂ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (_hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (h_hi : ‖T_hi‖ ≤ α) (h₀ : ‖T₀‖ ≤ β)
    (h₁ : ‖P₁‖ ≤ 1) (h₂ : ‖P₂‖ ≤ 1)
    (h₁₀ : ‖P₀.comp P₁‖ ≤ A₁) (h₂₀ : ‖P₀.comp P₂‖ ≤ A₂)
    (h₂sa : P₂.adjoint = P₂) (h₀sa : P₀.adjoint = P₀)
    (hBlock : P₀.comp (T₀.comp P₀) = T₀) :
    ‖P₂.comp ((T_hi + T₀).comp P₁)‖ ≤ α + β * (A₁ * A₂) := by
  have hsplit : P₂.comp ((T_hi + T₀).comp P₁) =
      P₂.comp (T_hi.comp P₁) + (P₀.comp P₂).adjoint.comp (T₀.comp (P₀.comp P₁)) := by
    rw [ContinuousLinearMap.adjoint_comp, h₂sa, h₀sa]
    ext x
    have he := congrArg (fun A : H →L[ℂ] H => A (P₁ x)) hBlock
    simp only [ContinuousLinearMap.comp_apply] at he
    simp [he]
  rw [hsplit]
  calc
    _ ≤ ‖P₂.comp (T_hi.comp P₁)‖ +
          ‖(P₀.comp P₂).adjoint.comp (T₀.comp (P₀.comp P₁))‖ := norm_add_le _ _
    _ ≤ 1 * (α * 1) + A₂ * (β * A₁) := by
      apply add_le_add
      · calc
          _ ≤ ‖P₂‖ * ‖T_hi.comp P₁‖ := P₂.opNorm_comp_le _
          _ ≤ 1 * (α * 1) := by
            gcongr
            exact (T_hi.opNorm_comp_le _).trans (by gcongr)
      · calc
          _ ≤ ‖(P₀.comp P₂).adjoint‖ * ‖T₀.comp (P₀.comp P₁)‖ :=
            (P₀.comp P₂).adjoint.opNorm_comp_le _
          _ ≤ A₂ * (β * A₁) := by
            rw [LinearIsometryEquiv.norm_map]
            gcongr
            exact (T₀.opNorm_comp_le _).trans (by gcongr)
    _ = _ := by ring

theorem modP2_shortCompression_bound
    (T_hi T₀ P₀ P₁ P₂ : H →L[ℂ] H) (p l₁ l₂ : ℝ)
    (hp : 0 < p) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂)
    (h_hi : ‖T_hi‖ ≤ 1 / p) (h₀ : ‖T₀‖ ≤ 2 / Real.sqrt p)
    (h₁ : ‖P₁‖ ≤ 1) (h₂ : ‖P₂‖ ≤ 1)
    (h₁₀ : ‖P₀.comp P₁‖ ≤ Real.sqrt (l₁ / p))
    (h₂₀ : ‖P₀.comp P₂‖ ≤ Real.sqrt (l₂ / p))
    (h₂sa : P₂.adjoint = P₂) (h₀sa : P₀.adjoint = P₀)
    (hBlock : P₀.comp (T₀.comp P₀) = T₀) :
    ‖P₂.comp ((T_hi + T₀).comp P₁)‖ ≤ 1 / p + 2 * Real.sqrt (l₁ * l₂) / (p * Real.sqrt p) := by
  refine (shortCompressionNorm_le T_hi T₀ P₀ P₁ P₂ _ _ _ _ (by positivity)
      (by positivity) (by positivity) (by positivity) h_hi h₀ h₁ h₂ h₁₀ h₂₀ h₂sa h₀sa hBlock).trans_eq ?_
  rw [Real.sqrt_div hl₁, Real.sqrt_div hl₂, Real.sqrt_mul hl₁]
  have hs : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp.le
  have hfac : Real.sqrt l₁ / Real.sqrt p * (Real.sqrt l₂ / Real.sqrt p) =
      (Real.sqrt l₁ * Real.sqrt l₂) / p := by rw [div_mul_div_comm, hs]
  rw [hfac]
  ring

theorem modP2_elementary_shortCompression_bound
    (T_hi T₀ P₀ P : H →L[ℂ] H) (p : ℝ) (hp : 0 < p)
    (h_hi : ‖T_hi‖ ≤ 1 / p) (h₀ : ‖T₀‖ ≤ 1) (hP : ‖P‖ ≤ 1)
    (h₀P : ‖P₀.comp P‖ ≤ Real.sqrt (2 / p))
    (hPsa : P.adjoint = P) (h₀sa : P₀.adjoint = P₀)
    (hBlock : P₀.comp (T₀.comp P₀) = T₀) :
    ‖P.comp ((T_hi + T₀).comp P)‖ ≤ 3 / p := by
  refine (shortCompressionNorm_le T_hi T₀ P₀ P P _ _ _ _ (by positivity)
      (by positivity) (by positivity) (by positivity) h_hi h₀ hP hP h₀P h₀P hPsa h₀sa hBlock).trans_eq ?_
  rw [Real.mul_self_sqrt (by positivity : 0 ≤ 2 / p)]
  ring

omit [CompleteSpace H] in
theorem diagonalNorm_le_ofEigenvalueBound {ι : Type*} [Fintype ι]
    (T : H →L[ℂ] H) (U : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (μ : ι → ℂ) (β : ℝ)
    (hβ : 0 ≤ β) (hμ : ∀ i, ‖μ i‖ ≤ β)
    (hD : ∀ x i, (U (T x)) i = μ i * (U x) i) : ‖T‖ ≤ β := by
  apply T.opNorm_le_bound hβ
  intro x
  have hsq : ‖T x‖ ^ 2 ≤ (β * ‖x‖) ^ 2 := by
    calc
      ‖T x‖ ^ 2 = ∑ i, ‖(U (T x)) i‖ ^ 2 := by
        rw [← U.norm_map (T x), PiLp.norm_sq_eq_of_L2]
      _ ≤ ∑ i, β ^ 2 * ‖(U x) i‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [hD, norm_mul, mul_pow]
        gcongr
        exact hμ i
      _ = (β * ‖x‖) ^ 2 := by
        rw [← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2, U.norm_map, mul_pow]
  nlinarith [norm_nonneg (T x), mul_nonneg hβ (norm_nonneg x)]

omit [CompleteSpace H] in
theorem diagonalNorm_le_ofKatzBound {ι : Type*} [Fintype ι]
    (T : H →L[ℂ] H) (U : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (Ksum : ι → ℂ) (p : ℝ)
    (hp : 0 < p) (hKatz : ∀ i, ‖Ksum i‖ ≤ 2 * Real.sqrt p)
    (hD : ∀ x i, (U (T x)) i = (Ksum i / (p : ℂ)) * (U x) i) :
    ‖T‖ ≤ 2 / Real.sqrt p := by
  apply diagonalNorm_le_ofEigenvalueBound T U (fun i => Ksum i / (p : ℂ))
    (2 / Real.sqrt p) (by positivity) ?_ hD
  intro i
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  apply (div_le_div_of_nonneg_right (hKatz i) hp.le).trans
  have hs := Real.sq_sqrt hp.le
  have hsp := Real.sqrt_pos.2 hp
  rw [div_le_div_iff₀ hp hsp]
  nlinarith

theorem inversionCost_ge [FiniteDimensional ℂ H]
    (D E : H →L[ℂ] H) (L R : H →L[ℂ] K) (T : K →L[ℂ] K)
    (B : ℂ) (ε τ : ℝ) (hτ : 0 < τ)
    (hD : Module.finrank ℂ (LinearMap.range D.toLinearMap) < Module.finrank ℂ H)
    (hE : ‖E‖ ≤ ε) (hT : ‖T‖ ≤ τ)
    (hModel : ContinuousLinearMap.id ℂ H - D = B • L.adjoint.comp (T.comp R) + E) :
    (1 - ε) / τ ≤ ‖B‖ * ‖L‖ * ‖R‖ := by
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
    exact (lt_irrefl _ hD)
  obtain ⟨x, hx, hDx⟩ := hker
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hEq : x = B • L.adjoint (T (R x)) + E x := by
    have h := congrArg (fun f : H →L[ℂ] H => f x) hModel
    simpa [hDx] using h
  have hLE : ‖L.adjoint (T (R x))‖ ≤ ‖L‖ * (τ * (‖R‖ * ‖x‖)) := by
    calc
      _ ≤ ‖L.adjoint‖ * ‖T (R x)‖ := L.adjoint.le_opNorm _
      _ ≤ ‖L‖ * (τ * (‖R‖ * ‖x‖)) := by
        rw [LinearIsometryEquiv.norm_map]
        gcongr
        exact (T.le_opNorm _).trans (by gcongr; exact R.le_opNorm _)
  have hUpper : ‖x‖ ≤ (‖B‖ * ‖L‖ * ‖R‖ * τ + ε) * ‖x‖ := by
    conv_lhs => rw [hEq]
    calc
      _ ≤ ‖B • L.adjoint (T (R x))‖ + ‖E x‖ := norm_add_le _ _
      _ ≤ ‖B‖ * (‖L‖ * (τ * (‖R‖ * ‖x‖))) + ε * ‖x‖ := by
        rw [norm_smul]
        exact add_le_add (mul_le_mul_of_nonneg_left hLE (norm_nonneg _))
          ((E.le_opNorm x).trans (mul_le_mul_of_nonneg_right hE hxp.le))
      _ = _ := by ring
  have hCancel : 1 ≤ ‖B‖ * ‖L‖ * ‖R‖ * τ + ε := by
    apply (mul_le_mul_iff_right₀ hxp).mp
    simpa only [one_mul, mul_one, mul_comm ‖x‖] using hUpper
  apply (div_le_iff₀ hτ).mpr
  linarith

omit [CompleteSpace H] [CompleteSpace K] in
theorem highInversion_exact
    (P : H →L[ℂ] H) (S : H →ₗᵢ[ℂ] K)
    (W : H →L[ℂ] K) (b a : H) (p : ℂ) (hp : p ≠ 0) (hp1 : p ≠ 1)
    (hW : W (P a) = p⁻¹ • S (P a))
    (hP : ⟪P b, P a⟫_ℂ = (1 - p⁻¹) * ⟪b, a⟫_ℂ) :
    ⟪b, a⟫_ℂ = (p / (1 - p⁻¹)) * ⟪S (P b), W (P a)⟫_ℂ := by
  rw [hW, inner_smul_right, S.inner_map_map, hP]
  have hden : 1 - p⁻¹ ≠ 0 := by
    intro h
    have h' : p⁻¹ = 1 := (sub_eq_zero.mp h).symm
    have := congrArg (· * p) h'
    rw [inv_mul_cancel₀ hp, one_mul] at this
    exact hp1 this.symm
  field_simp

omit [CompleteSpace H] [CompleteSpace K] in
theorem scaledIsometry_norm [NontrivialTopology H]
    (W : H →L[ℂ] K) (S : H →ₗᵢ[ℂ] K) (r : ℂ)
    (hW : ∀ x, W x = r • S x) : ‖W‖ = ‖r‖ := by
  apply W.homothety_norm
  intro x
  rw [hW, norm_smul, S.norm_map]

end OperatorBounds

theorem eigenvalueNorm_le_diagonalNorm {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι] (T : H →L[ℂ] H)
    (U : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (μ : ι → ℂ)
    (hD : ∀ x i, (U (T x)) i = μ i * (U x) i) (i : ι) : ‖μ i‖ ≤ ‖T‖ := by
  classical
  let w : EuclideanSpace ℂ ι := PiLp.single 2 i 1
  let x := U.symm w
  have hUx : U x = w := U.apply_symm_apply _
  have hTx : U (T x) = (PiLp.single 2 i (μ i) : EuclideanSpace ℂ ι) := by
    apply PiLp.ext
    intro j
    rw [hD, hUx]
    by_cases hij : j = i
    · subst j
      simp [w]
    · simp [w, hij]
  have hn : ‖x‖ = 1 := by
    rw [← U.norm_map x, hUx]
    simp [w, PiLp.norm_single]
  have ho : ‖T x‖ = ‖μ i‖ := by
    rw [← U.norm_map (T x), hTx, PiLp.norm_single]
  simpa only [hn, ho, mul_one] using T.le_opNorm x

end FareyGoldbach.ModP2Seesaw

namespace FareyGoldbach.ModP2Seesaw

open scoped InnerProductSpace
open Finset

section DigitFourier

variable (n : ℕ) [NeZero n]

theorem digitCharConj (u : ZMod n) :
    (starRingEnd ℂ) (ZMod.stdAddChar u) = ZMod.stdAddChar (-u) := by
  rw [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv,
    ZMod.stdAddChar_apply]

theorem digitCharSum (u : ZMod n) :
    ∑ t : ZMod n, ZMod.stdAddChar (u * t) = if u = 0 then (n : ℂ) else 0 := by
  by_cases hu : u = 0
  · simp [hu, ZMod.card]
  · simpa [hu] using AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n hu)

noncomputable def digitCoefficient : ℂ := ((Real.sqrt (n : ℝ))⁻¹ : ℝ)

theorem digitCoefficient_sq_mul : digitCoefficient n * digitCoefficient n * (n : ℂ) = 1 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hsq := Real.mul_self_sqrt hn.le
  have h : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ * n = 1 := by
    rw [← mul_inv, hsq, inv_mul_cancel₀ hn.ne']
  unfold digitCoefficient
  exact_mod_cast h

noncomputable def digitFourierVector (k : ZMod n) : EuclideanSpace ℂ (ZMod n) :=
  WithLp.toLp 2 (fun u ↦ digitCoefficient n * ZMod.stdAddChar (k * u))

@[simp] theorem digitFourierVector_apply (k u : ZMod n) :
    digitFourierVector n k u = digitCoefficient n * ZMod.stdAddChar (k * u) := rfl

theorem digitFourierVector_orthonormal : Orthonormal ℂ (digitFourierVector n) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [PiLp.inner_apply]
  have hc : (starRingEnd ℂ) (digitCoefficient n) = digitCoefficient n := by
    simp [digitCoefficient]
  calc
    _ = digitCoefficient n * digitCoefficient n *
        (∑ u : ZMod n, ZMod.stdAddChar ((j - i) * u)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      simp only [digitFourierVector_apply, RCLike.inner_apply', map_mul, hc, digitCharConj]
      rw [sub_mul, sub_eq_neg_add, AddChar.map_add_eq_mul]
      ring
    _ = _ := by
      rw [digitCharSum]
      by_cases hij : i = j
      · simp [hij, digitCoefficient_sq_mul]
      · have hji : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
        simp [hij, hji]

noncomputable def digitFourierBasis : OrthonormalBasis (ZMod n) ℂ (EuclideanSpace ℂ (ZMod n)) := by
  let h := digitFourierVector_orthonormal n
  let b := basisOfOrthonormalOfCardEqFinrank h (finrank_euclideanSpace (𝕜 := ℂ) (ι := ZMod n)).symm
  apply b.toOrthonormalBasis
  simpa only [b, coe_basisOfOrthonormalOfCardEqFinrank] using h

@[simp] theorem digitFourierBasis_apply (i : ZMod n) :
    digitFourierBasis n i = digitFourierVector n i := by
  simp [digitFourierBasis]

noncomputable def digitFourierIsometry :
    EuclideanSpace ℂ (ZMod n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod n) :=
  (digitFourierBasis n).repr

theorem digitFourierIsometry_apply (x : EuclideanSpace ℂ (ZMod n)) (k : ZMod n) :
    digitFourierIsometry n x k = digitCoefficient n *
      ∑ u : ZMod n, ZMod.stdAddChar (-(k * u)) * x u := by
  rw [digitFourierIsometry, OrthonormalBasis.repr_apply_apply, digitFourierBasis_apply,
    PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have hc : (starRingEnd ℂ) (digitCoefficient n) = digitCoefficient n := by
    simp [digitCoefficient]
  simp only [digitFourierVector_apply, RCLike.inner_apply', map_mul, hc, digitCharConj]
  ring

theorem digitFourierIsometry_symm_apply (x : EuclideanSpace ℂ (ZMod n)) (u : ZMod n) :
    (digitFourierIsometry n).symm x u = digitCoefficient n *
      ∑ k : ZMod n, ZMod.stdAddChar (k * u) * x k := by
  rw [digitFourierIsometry, ← OrthonormalBasis.sum_repr_symm]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, digitFourierBasis_apply,
    digitFourierVector_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem digitFourierIsometry_vector (k : ZMod n) :
    digitFourierIsometry n (digitFourierVector n k) = EuclideanSpace.single k 1 := by
  rw [digitFourierIsometry, ← digitFourierBasis_apply n k, OrthonormalBasis.repr_self]

theorem digitFourier_parseval (x : EuclideanSpace ℂ (ZMod n)) :
    ∑ k : ZMod n, ‖digitCoefficient n *
      (∑ u : ZMod n, ZMod.stdAddChar (-(k * u)) * x u)‖ ^ 2 = ∑ u : ZMod n, ‖x u‖ ^ 2 := by
  simp_rw [← digitFourierIsometry_apply]
  rw [← PiLp.norm_sq_eq_of_L2, ← PiLp.norm_sq_eq_of_L2, (digitFourierIsometry n).norm_map]

noncomputable def digitFibreDecompose {κ : Type*} [Fintype κ] :
    EuclideanSpace ℂ (κ × ZMod n) ≃ₗᵢ[ℂ]
      PiLp 2 (fun _ : κ => EuclideanSpace ℂ (ZMod n)) where
  toFun f := WithLp.toLp 2 (fun a ↦ WithLp.toLp 2 (fun u ↦ f (a, u)))
  invFun g := WithLp.toLp 2 (fun z ↦ g z.1 z.2)
  left_inv f := by apply PiLp.ext; rintro ⟨a, u⟩; rfl
  right_inv g := by apply PiLp.ext; intro a; apply PiLp.ext; intro u; rfl
  map_add' f g := by apply PiLp.ext; intro a; apply PiLp.ext; intro u; rfl
  map_smul' a f := by apply PiLp.ext; intro i; apply PiLp.ext; intro u; rfl
  norm_map' f := by
    change ‖WithLp.toLp 2 (fun a : κ ↦
        (WithLp.toLp 2 (fun u : ZMod n ↦ f (a, u)) : EuclideanSpace ℂ (ZMod n)))‖ = ‖f‖
    have hs : ‖WithLp.toLp 2 (fun a : κ ↦
        (WithLp.toLp 2 (fun u : ZMod n ↦ f (a, u)) : EuclideanSpace ℂ (ZMod n)))‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      exact PiLp.norm_sq_eq_of_L2 _ _
    nlinarith [norm_nonneg f, norm_nonneg (WithLp.toLp 2 (fun a : κ ↦
      (WithLp.toLp 2 (fun u : ZMod n ↦ f (a, u)) : EuclideanSpace ℂ (ZMod n))))]

@[simp] theorem digitFibreDecompose_apply {κ : Type*} [Fintype κ]
    (f : EuclideanSpace ℂ (κ × ZMod n)) (a : κ) (u : ZMod n) :
    digitFibreDecompose n f a u = f (a, u) := rfl

@[simp] theorem digitFibreDecompose_symm_apply {κ : Type*} [Fintype κ]
    (g : PiLp 2 (fun _ : κ => EuclideanSpace ℂ (ZMod n))) (a : κ) (u : ZMod n) :
    (digitFibreDecompose n).symm g (a, u) = g a u := rfl

noncomputable def digitFourierOnFibres {κ : Type*} [Fintype κ] :
    EuclideanSpace ℂ (κ × ZMod n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (κ × ZMod n) :=
  (digitFibreDecompose n).trans <|
    (LinearIsometryEquiv.piLpCongrRight 2 (fun _ : κ => digitFourierIsometry n)).trans
      (digitFibreDecompose n).symm

theorem digitFourierOnFibres_apply {κ : Type*} [Fintype κ]
    (x : EuclideanSpace ℂ (κ × ZMod n)) (a : κ) (k : ZMod n) :
    digitFourierOnFibres n x (a, k) = digitCoefficient n *
      ∑ u : ZMod n, ZMod.stdAddChar (-(k * u)) * x (a, u) := by
  change digitFourierIsometry n (digitFibreDecompose n x a) k = _
  simp [digitFourierIsometry_apply]

end DigitFourier

end FareyGoldbach.ModP2Seesaw

open scoped BigOperators

namespace FareyGoldbach.ModP2Seesaw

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

end FareyGoldbach.ModP2Seesaw

open scoped BigOperators

namespace FareyGoldbach.ModP2Seesaw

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

end FareyGoldbach.ModP2Seesaw

namespace FareyGoldbach.ModP2Seesaw

noncomputable section
open scoped BigOperators InnerProductSpace

/-- The exact finite Fourier equivalence on unit slots in their two digit coordinates. -/
def unitDigitFourier (p : ℕ) [Fact p.Prime] :
    L2 (UnitP2 p) ≃ₗᵢ[ℂ] L2 (LowUnit p × ZMod p) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (geomUnitDigits p).symm).trans
    (digitFourierOnFibres p)

theorem unitDigitFourier_apply (p : ℕ) [Fact p.Prime] (f : L2 (UnitP2 p))
    (a : LowUnit p) (k : ZMod p) :
    unitDigitFourier p f (a,k) = digitCoefficient p *
      ∑ u : ZMod p, ZMod.stdAddChar (-(k*u)) * f (geomUnitLiftDigit p a u) := by
  change digitFourierOnFibres p
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (geomUnitDigits p).symm f) (a,k) = _
  rw [digitFourierOnFibres_apply]
  rfl

/-- The counting-measure slot embedding into the whole Schrödinger cell. -/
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

/-- The projection onto zero digit frequencies, in the original unit-slot coordinates. -/
def Pi_0 (p : ℕ) [Fact p.Prime] : L2 (UnitP2 p) →L[ℂ] L2 (UnitP2 p) :=
  let U := unitDigitFourier p
  let Q : L2 (LowUnit p × ZMod p) →L[ℂ] L2 (LowUnit p × ZMod p) :=
    (Matrix.toEuclideanLin (Matrix.diagonal
      (fun j : LowUnit p × ZMod p => if j.2 = 0 then (1:ℂ) else 0))).toContinuousLinearMap
  U.symm.toLinearIsometry.toContinuousLinearMap.comp (Q.comp U.toLinearIsometry.toContinuousLinearMap)

/-- The complementary high digit projection. -/
def Pi_hi (p : ℕ) [Fact p.Prime] : L2 (UnitP2 p) →L[ℂ] L2 (UnitP2 p) :=
  ContinuousLinearMap.id ℂ _ - Pi_0 p

def T_hi (p : ℕ) [Fact p.Prime] (ν : LowUnit p) :
    L2 (UnitP2 p) →L[ℂ] L2 (UnitP2 p) :=
  (Pi_hi p).comp ((T p ν).comp (Pi_hi p))

def T_0 (p : ℕ) [Fact p.Prime] (ν : LowUnit p) :
    L2 (UnitP2 p) →L[ℂ] L2 (UnitP2 p) :=
  (Pi_0 p).comp ((T p ν).comp (Pi_0 p))

/-- The adjoint rank obstruction with the short odd-support cap of (15). -/
theorem oddSupport_inversionCost {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (D E : H →L[ℂ] H) (L R : H →L[ℂ] K) (T : K →L[ℂ] K)
    (B : ℂ) (ε p : ℝ) (hp : 0 < p)
    (hD : Module.finrank ℂ (LinearMap.range D.toLinearMap) < Module.finrank ℂ H)
    (hE : ‖E‖ ≤ ε) (hT : ‖T‖ ≤ 1 / p + 2 / (p * Real.sqrt p))
    (hModel : ContinuousLinearMap.id ℂ H - D = B • L.adjoint.comp (T.comp R) + E) :
    (1 - ε) / (1 / p + 2 / (p * Real.sqrt p)) ≤ ‖B‖ * ‖L‖ * ‖R‖ :=
  inversionCost_ge D E L R T B ε _ (by positivity) hD hE hT hModel

end
end FareyGoldbach.ModP2Seesaw

namespace FareyGoldbach.ModP2Seesaw

open scoped BigOperators InnerProductSpace

noncomputable section

/-- The coordinate mask associated with a decidable support predicate. -/
def coordinateMask {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Prop) [DecidablePred S] : L2 ι →L[ℂ] L2 ι :=
  (Matrix.toEuclideanLin (Matrix.diagonal (fun j => if S j then (1 : ℂ) else 0))).toContinuousLinearMap

theorem coordinateMask_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Prop) [DecidablePred S] (x : L2 ι) (j : ι) :
    coordinateMask S x j = if S j then x j else 0 := by
  change ((Matrix.diagonal (fun j => if S j then (1 : ℂ) else 0)).mulVec x.ofLp) j = _
  rw [Matrix.mulVec_diagonal]
  by_cases hj : S j <;> simp [hj]

theorem coordinateMask_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Prop) [DecidablePred S] : ‖coordinateMask S‖ ≤ 1 := by
  apply (coordinateMask S).opNorm_le_bound zero_le_one
  intro x
  rw [one_mul]
  have hs : ‖coordinateMask S x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_le_sum
    intro j _
    rw [coordinateMask_apply]
    by_cases hj : S j
    · simp [hj]
    · simp [hj]
  nlinarith [norm_nonneg (coordinateMask S x), norm_nonneg x]

theorem coordinateMask_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Prop) [DecidablePred S] : (coordinateMask S).adjoint = coordinateMask S := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [coordinateMask_apply]
  by_cases hj : S j <;> simp [hj]

theorem coordinateMask_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Prop) [DecidablePred S] : (coordinateMask S).comp (coordinateMask S) = coordinateMask S := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro j
  simp only [ContinuousLinearMap.comp_apply, coordinateMask_apply]
  by_cases hj : S j <;> simp [hj]

/-- The coordinate projection onto the indicated unit slots. -/
def slotSupportProjection (p : ℕ) [Fact p.Prime] (I : Finset (UnitP2 p)) :
    L2 (UnitP2 p) →L[ℂ] L2 (UnitP2 p) := coordinateMask (fun z => z ∈ I)

/-- Digits of the indicated slots in the fibre above `a`. -/
def slotSupportFibre (p : ℕ) [Fact p.Prime] (I : Finset (UnitP2 p)) (a : LowUnit p) : Finset (ZMod p) :=
  Finset.univ.filter (fun u => geomUnitLiftDigit p a u ∈ I)

theorem digitCoefficient_norm_sq (p : ℕ) : ‖digitCoefficient p‖ ^ 2 = (p : ℝ)⁻¹ := by
  rw [digitCoefficient, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [inv_pow, Real.sq_sqrt (by positivity)]

theorem zeroDigit_slot_norm_sq (p : ℕ) [Fact p.Prime] (f : L2 (UnitP2 p)) :
    ‖Pi_0 p f‖ ^ 2 =
      ∑ a : LowUnit p, ∑ _u : ZMod p, ‖digitMean (fun j : LowUnit p × ZMod p =>
        f (geomUnitLiftDigit p j.1 j.2)) a‖ ^ 2 := by
  let U := unitDigitFourier p
  let Q : L2 (LowUnit p × ZMod p) →L[ℂ] L2 (LowUnit p × ZMod p) := coordinateMask (fun j => j.2 = 0)
  have h : Pi_0 p f = U.symm (Q (U f)) := rfl
  rw [h, U.symm.norm_map, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Q, coordinateMask_apply]
  have hzero (i : ZMod p) : ‖(if i = 0 then U f (a,i) else 0)‖ ^ 2 =
      if i = 0 then ‖U f (a,0)‖ ^ 2 else 0 := by split <;> simp_all
  simp_rw [hzero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  change ‖unitDigitFourier p f (a,0)‖ ^ 2 = _
  rw [unitDigitFourier_apply]
  simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul, norm_mul, mul_pow,
    digitCoefficient_norm_sq, digitMean, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, norm_div, Complex.norm_natCast, div_pow]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  field_simp

theorem concrete_Pi_0_adjoint (p : ℕ) [Fact p.Prime] : (Pi_0 p).adjoint = Pi_0 p := by
  let U := unitDigitFourier p
  let A : L2 (UnitP2 p) →L[ℂ] L2 (LowUnit p × ZMod p) := U
  let Ainv : L2 (LowUnit p × ZMod p) →L[ℂ] L2 (UnitP2 p) := U.symm
  let Q : L2 (LowUnit p × ZMod p) →L[ℂ] L2 (LowUnit p × ZMod p) := coordinateMask (fun j => j.2 = 0)
  have hA : A.adjoint = Ainv := U.adjoint_eq_symm
  have hAi : Ainv.adjoint = A := U.symm.adjoint_eq_symm
  have hQ : Q.adjoint = Q := coordinateMask_adjoint _
  change (Ainv.comp (Q.comp A)).adjoint = Ainv.comp (Q.comp A)
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hA, hAi, hQ]
  rfl

theorem concrete_Pi_0_idempotent (p : ℕ) [Fact p.Prime] : (Pi_0 p).comp (Pi_0 p) = Pi_0 p := by
  let U := unitDigitFourier p
  let Q : L2 (LowUnit p × ZMod p) →L[ℂ] L2 (LowUnit p × ZMod p) := coordinateMask (fun j => j.2 = 0)
  apply ContinuousLinearMap.ext
  intro f
  change U.symm (Q (U (U.symm (Q (U f))))) = U.symm (Q (U f))
  rw [U.apply_symm_apply]
  have hQ : Q.comp Q = Q := coordinateMask_idempotent _
  exact congrArg U.symm (congrArg (fun F : L2 (LowUnit p × ZMod p) →L[ℂ] L2 (LowUnit p × ZMod p) => F (U f)) hQ)

theorem Pi_0_slotSupportProjection_norm_le (p : ℕ) [Fact p.Prime]
    (I : Finset (UnitP2 p)) (L : ℕ) (hcard : ∀ a, (slotSupportFibre p I a).card ≤ L) :
    ‖(Pi_0 p).comp (slotSupportProjection p I)‖ ≤ Real.sqrt ((L : ℝ) / (p : ℝ)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  let y := slotSupportProjection p I x
  let f : LowUnit p × ZMod p → ℂ := fun j => y (geomUnitLiftDigit p j.1 j.2)
  have hy : ‖y‖ ≤ ‖x‖ := by
    have hmask : ‖slotSupportProjection p I‖ ≤ 1 := coordinateMask_norm_le (fun z : UnitP2 p => z ∈ I)
    calc
      ‖y‖ ≤ ‖slotSupportProjection p I‖ * ‖x‖ := (slotSupportProjection p I).le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hmask (norm_nonneg x)
      _ = _ := one_mul _
  have hsupp (a : LowUnit p) (u : ZMod p) (hu : u ∉ slotSupportFibre p I a) : f (a,u) = 0 := by
    have h : geomUnitLiftDigit p a u ∉ I := by simpa [slotSupportFibre] using hu
    change (coordinateMask (fun z => z ∈ I) x) _ = _
    simp [coordinateMask_apply, h]
  have henergy := zeroDigit_energy_le f (slotSupportFibre p I) L hcard hsupp
  have htotal : (∑ a : LowUnit p, ∑ u : ZMod p, ‖f (a,u)‖ ^ 2) = ‖y‖ ^ 2 := by
    rw [← Fintype.sum_prod_type', PiLp.norm_sq_eq_of_L2]
    exact (Fintype.sum_equiv (geomUnitDigits p) _ _ (fun j => rfl))
  rw [← zeroDigit_slot_norm_sq p y, ZMod.card, htotal] at henergy
  change ‖Pi_0 p y‖ ≤ _
  have hnonneg : 0 ≤ (L : ℝ) / (p : ℝ) := by positivity
  have hkey : ‖Pi_0 p y‖ ^ 2 ≤ (L : ℝ) / (p : ℝ) * ‖x‖ ^ 2 := by
    apply henergy.trans
    gcongr
  have hkey' := Real.sqrt_le_sqrt hkey
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hnonneg, Real.sqrt_sq (norm_nonneg _)] at hkey'

end

end FareyGoldbach.ModP2Seesaw

namespace FareyGoldbach.ModP2Seesaw

open scoped BigOperators InnerProductSpace
noncomputable section

section ConcreteKernel

set_option maxHeartbeats 800000

variable (p : ℕ) [Fact p.Prime]

private def concreteSlotPolar (z z' : SeesawCell p) : ModP2 p :=
  z.1.1 * z'.2.1 + z.1.2 * z'.2.2 + z'.1.1 * z.2.1 + z'.1.2 * z.2.2

private theorem slotEmbed_single_value (N : ModP2 p) (M : UnitP2 p) (z : SeesawCell p) :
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

private theorem unitSlotVector_star_eq (N : ModP2 p) (a : UnitP2 p) (z : SeesawCell p) :
    star (unitSlotVector p N a z) = unitSlotVector p N a z := by
  unfold unitSlotVector
  split_ifs <;> simp

private theorem slotIndicator_bilinear {ι κ : Type*} [Fintype ι] [Fintype κ]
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
private theorem slotEmbedding_polar (N : ModP2 p) (a b c d : UnitP2 p)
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

private theorem slotPairSum_reindex {κ : Type*} [Fintype κ] (h : κ → κ → κ → κ → ℂ) :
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
end
end FareyGoldbach.ModP2Seesaw

namespace FareyGoldbach.ModP2Seesaw

noncomputable section
open scoped BigOperators InnerProductSpace Matrix

section PrimitiveDigitBridge

variable (p : ℕ) [Fact p.Prime]

private theorem bridge_prime_ne_zero : (p : ℂ) ≠ 0 := by
  exact_mod_cast (Fact.out : Nat.Prime p).ne_zero

private theorem bridge_phi_ne_zero : besselPhi p ≠ 0 := by
  have hp1 : (p : ℂ) ≠ 1 := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt.ne'
  exact mul_ne_zero (bridge_prime_ne_zero p) (sub_ne_zero.mpr hp1)

theorem unitDigitFourier_symm_apply (w : L2 (LowUnit p × ZMod p))
    (a : LowUnit p) (u : ZMod p) :
    (unitDigitFourier p).symm w (geomUnitLiftDigit p a u) = digitCoefficient p *
      ∑ k : ZMod p, ZMod.stdAddChar (k * u) * w (a,k) := by
  have huv : (geomUnitDigits p).symm (geomUnitLiftDigit p a u) = (a, u) :=
    (geomUnitDigits p).symm_apply_apply (a,u)
  unfold unitDigitFourier
  rw [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_symm]
  change (digitFourierOnFibres p).symm w ((geomUnitDigits p).symm (geomUnitLiftDigit p a u)) = _
  rw [huv]
  change (digitFourierIsometry p).symm (digitFibreDecompose p w a) u = _
  simpa only [digitFibreDecompose_apply] using
    digitFourierIsometry_symm_apply p (digitFibreDecompose p w a) u

theorem Pi_0_digit_apply (f : L2 (UnitP2 p)) (a : LowUnit p) (u : ZMod p) :
    Pi_0 p f (geomUnitLiftDigit p a u) = (p : ℂ)⁻¹ *
      ∑ v : ZMod p, f (geomUnitLiftDigit p a v) := by
  let U := unitDigitFourier p
  let d : LowUnit p × ZMod p → ℂ := fun j => if j.2 = 0 then 1 else 0
  let w : L2 (LowUnit p × ZMod p) := WithLp.toLp 2
    (fun j => if j.2 = 0 then U f j else 0)
  have hw : (Matrix.toEuclideanLin (Matrix.diagonal d)) (U f) = w := by
    apply PiLp.ext
    intro j
    change (Matrix.diagonal d *ᵥ (U f).ofLp) j = _
    rw [Matrix.mulVec_diagonal]
    change (if j.2 = 0 then (1 : ℂ) else 0) * U f j = (if j.2 = 0 then U f j else 0)
    split_ifs <;> simp
  change U.symm ((Matrix.toEuclideanLin (Matrix.diagonal d)) (U f))
    (geomUnitLiftDigit p a u) = _
  rw [hw, unitDigitFourier_symm_apply]
  simp only [w, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, zero_mul, AddChar.map_zero_eq_one, one_mul]
  change digitCoefficient p * unitDigitFourier p f (a, 0) = _
  rw [unitDigitFourier_apply]
  simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul, ← mul_assoc]
  have hscale : digitCoefficient p * digitCoefficient p = (p : ℂ)⁻¹ := by
    calc
      _ = (digitCoefficient p * digitCoefficient p) * ((p : ℂ) * (p : ℂ)⁻¹) := by
        rw [mul_inv_cancel₀ (bridge_prime_ne_zero p), mul_one]
      _ = _ := by rw [← mul_assoc, digitCoefficient_sq_mul, one_mul]
  rw [hscale]

/-- The nonzero digit projection subtracts the uniform mean of the digit fibre. -/
theorem Pi_hi_digit_apply (f : L2 (UnitP2 p)) (a : LowUnit p) (u : ZMod p) :
    Pi_hi p f (geomUnitLiftDigit p a u) = f (geomUnitLiftDigit p a u) -
      (p : ℂ)⁻¹ * ∑ v : ZMod p, f (geomUnitLiftDigit p a v) := by
  unfold Pi_hi
  simp [Pi_0_digit_apply]

def bridgeResidue : ModP2 p ≃+* ZMod (p * p) := ZMod.ringEquivCongr (pow_two p)

private theorem bridge_red (x : ModP2 p) :
    besselRed p (bridgeResidue p x) = geomReduce p x := by
  exact DFunLike.congr_fun (Subsingleton.elim
    ((besselRed p).comp (bridgeResidue p).toRingHom) (geomReduce p)) x

/-- Ramanujan compression transferred to the unit-slot Hilbert space. -/
def besselSlotCompression (b : ModP2 p) : L2 (UnitP2 p) →L[ℂ] L2 (UnitP2 p) :=
  (Matrix.toEuclideanLin (fun M' M : UnitP2 p =>
    besselRootKernel p (bridgeResidue p b) (bridgeResidue p (M : ModP2 p))
      (bridgeResidue p (M' : ModP2 p)))).toContinuousLinearMap

private theorem bessel_primitive_digit_entries (b : ModP2 p) (hb : IsUnit b)
    (a c : LowUnit p) (u v : ZMod p) :
    besselRootKernel p (bridgeResidue p b)
      (bridgeResidue p (geomUnitLiftDigit p c v : ModP2 p))
      (bridgeResidue p (geomUnitLiftDigit p a u : ModP2 p)) =
      (if (a,u) = (c,v) then (besselPhi p)⁻¹ else 0) -
      (if a = c then ((p : ℂ) * besselPhi p)⁻¹ else 0) := by
  have hb' : IsUnit (bridgeResidue p b) := hb.map (bridgeResidue p).toRingHom
  rw [bessel_rootKernel_primitive p _ _ _ hb']
  have hdiag : bridgeResidue p (geomUnitLiftDigit p a u : ModP2 p) =
      bridgeResidue p (geomUnitLiftDigit p c v : ModP2 p) ↔ (a,u) = (c,v) := by
    rw [(bridgeResidue p).injective.eq_iff, Units.val_inj]
    change (geomUnitDigits p) (a,u) = (geomUnitDigits p) (c,v) ↔ (a,u) = (c,v)
    exact (geomUnitDigits p).injective.eq_iff
  have hlow : besselRed p (bridgeResidue p (geomUnitLiftDigit p a u : ModP2 p)) =
      besselRed p (bridgeResidue p (geomUnitLiftDigit p c v : ModP2 p)) ↔ a = c := by
    rw [bridge_red, bridge_red, geom_reduce_unit_lift, geom_reduce_unit_lift, Units.val_inj]
  simp only [hdiag, hlow, Nat.cast_mul]
  have hp := bridge_prime_ne_zero p
  have hphi := bridge_phi_ne_zero p
  rw [sub_div]
  congr 1
  · by_cases h : (a,u) = (c,v)
    · simp only [h, ite_true]
      field_simp [hp, hphi]
    · simp [h]
  · by_cases h : a = c
    · simp only [h, ite_true]
      field_simp [hp, hphi]
    · simp [h]

theorem bessel_primitive_compression_digit_apply (b : ModP2 p) (hb : IsUnit b)
    (f : L2 (UnitP2 p)) (a : LowUnit p) (u : ZMod p) :
    besselSlotCompression p b f (geomUnitLiftDigit p a u) =
      (besselPhi p)⁻¹ * Pi_hi p f (geomUnitLiftDigit p a u) := by
  classical
  change (∑ M : UnitP2 p, besselRootKernel p (bridgeResidue p b)
    (bridgeResidue p (M : ModP2 p))
    (bridgeResidue p (geomUnitLiftDigit p a u : ModP2 p)) * f M) = _
  rw [← (geomUnitDigits p).sum_comp (fun M : UnitP2 p => besselRootKernel p (bridgeResidue p b)
    (bridgeResidue p (M : ModP2 p))
    (bridgeResidue p (geomUnitLiftDigit p a u : ModP2 p)) * f M)]
  change (∑ z : LowUnit p × ZMod p, besselRootKernel p (bridgeResidue p b)
    (bridgeResidue p (geomUnitLiftDigit p z.1 z.2 : ModP2 p))
    (bridgeResidue p (geomUnitLiftDigit p a u : ModP2 p)) * f (geomUnitLiftDigit p z.1 z.2)) = _
  simp only [bessel_primitive_digit_entries p b hb, sub_mul, Finset.sum_sub_distrib, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_ite_irrel]
  simp only [Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
  rw [Pi_hi_digit_apply, mul_inv]
  ring

/-- The actual primitive Bessel slot compression is `φ(p²)⁻¹ Π_hi`. -/
theorem bessel_primitive_compression_eq_Pi_hi (b : ModP2 p) (hb : IsUnit b) :
    besselSlotCompression p b = (besselPhi p)⁻¹ • Pi_hi p := by
  apply ContinuousLinearMap.ext
  intro f
  apply PiLp.ext
  intro M
  obtain ⟨⟨a,u⟩, rfl⟩ := (geomUnitDigits p).surjective M
  exact bessel_primitive_compression_digit_apply p b hb f a u

end PrimitiveDigitBridge
end
end FareyGoldbach.ModP2Seesaw

open scoped BigOperators InnerProductSpace
noncomputable section
namespace FareyGoldbach.ModP2Seesaw

theorem concrete_T0_supported (p : ℕ) [Fact p.Prime] (ν : LowUnit p) :
    (Pi_0 p).comp ((T_0 p ν).comp (Pi_0 p)) = T_0 p ν := by
  have hidem (x : L2 (UnitP2 p)) : Pi_0 p (Pi_0 p x) = Pi_0 p x :=
    congrArg (fun A : L2 (UnitP2 p) →L[ℂ] L2 (UnitP2 p) => A x) (concrete_Pi_0_idempotent p)
  apply ContinuousLinearMap.ext
  intro x
  simp only [T_0, ContinuousLinearMap.comp_apply, hidem]

/-- The short-support estimate once the concrete block and even spectral identities are supplied. -/
theorem concrete_short_of_evenSpectrum (p : ℕ) [Fact p.Prime] (ho : Odd p) (ν : LowUnit p)
    (hk : KatzEvenKloostermanBound)
    (I₁ I₂ : Finset (UnitP2 p)) (L₁ L₂ : ℕ)
    (hI₁ : ∀ a, (slotSupportFibre p I₁ a).card ≤ L₁)
    (hI₂ : ∀ a, (slotSupportFibre p I₂ a).card ≤ L₂)
    (hSplit : T p ν = T_hi p ν + T_0 p ν)
    (hhi : ‖T_hi p ν‖ ≤ 1 / (p : ℝ))
    {ι : Type*} [Fintype ι] (U : L2 (UnitP2 p) ≃ₗᵢ[ℂ] L2 ι)
    (Ksum : ι → ℂ)
    (hSpectrum : ∀ i, Ksum i = 0 ∨ ∃ χ : LowUnit p →* ℂˣ,
      χ (-1) = 1 ∧ Ksum i = evenKloosterman p ν χ)
    (hD : ∀ x i, U (T_0 p ν x) i = (Ksum i / (p : ℂ)) * U x i) :
    ‖(slotSupportProjection p I₂).comp ((T p ν).comp (slotSupportProjection p I₁))‖ ≤
      1 / (p : ℝ) + 2 * Real.sqrt ((L₁ : ℝ) * (L₂ : ℝ)) / ((p : ℝ) * Real.sqrt p) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hK (i : ι) : ‖Ksum i‖ ≤ 2 * Real.sqrt p := by
    rcases hSpectrum i with h | ⟨χ, he, h⟩
    · rw [h, norm_zero]
      positivity
    · rw [h]
      exact evenKloosterman_bound_of_Katz hk p Fact.out ho ν χ he
  have h₀ : ‖T_0 p ν‖ ≤ 2 / Real.sqrt p :=
    diagonalNorm_le_ofKatzBound (T_0 p ν) U Ksum p hp hK
      (fun x i => by simpa only [Complex.ofReal_natCast] using hD x i)
  rw [hSplit]
  exact modP2_shortCompression_bound (T_hi p ν) (T_0 p ν) (Pi_0 p)
    (slotSupportProjection p I₁) (slotSupportProjection p I₂) p L₁ L₂ hp
    (by positivity) (by positivity) hhi h₀
    (coordinateMask_norm_le _) (coordinateMask_norm_le _)
    (Pi_0_slotSupportProjection_norm_le p I₁ L₁ hI₁)
    (Pi_0_slotSupportProjection_norm_le p I₂ L₂ hI₂)
    (coordinateMask_adjoint _) (concrete_Pi_0_adjoint p) (concrete_T0_supported p ν)

end FareyGoldbach.ModP2Seesaw


open scoped BigOperators
noncomputable section
namespace FareyGoldbach.ModP2Seesaw

section KernelFourier
variable (p : ℕ) [NeZero p]
local notation "e" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)

/-- Raw two-fiber Fourier sums pick exactly the row and column frequencies of a phase. -/
theorem digitPlaneWave_transform (α γ κ δ : ZMod p) (A : ℂ) :
    (∑ u : ZMod p, ∑ v : ZMod p,
      e (-(α*u)) * (A * e (κ*u) * e (δ*v)) * e (γ*v)) =
      if α = κ ∧ γ = -δ then (p : ℂ)^2 * A else 0 := by
  have h (u v : ZMod p) :
      e (-(α*u)) * (A * e (κ*u) * e (δ*v)) * e (γ*v) =
        A * (e (u * (κ - α)) * e (v * (δ + γ))) := by
    calc
      _ = A * ((e (-(α*u)) * e (κ*u)) * (e (δ*v) * e (γ*v))) := by ring
      _ = _ := by
        simp only [← AddChar.map_add_eq_mul]
        congr 2
        ring
  have hsum :
      (∑ u : ZMod p, ∑ v : ZMod p, A * (e (u * (κ - α)) * e (v * (δ + γ)))) =
        A * ((∑ u : ZMod p, e (u * (κ - α))) * ∑ v : ZMod p, e (v * (δ + γ))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [h]
  rw [hsum, digitPhase_sum, digitPhase_sum]
  by_cases ha : α = κ <;> by_cases hg : γ = -δ
  · subst κ
    subst γ
    simp
    ring
  · subst κ
    have hh : δ + γ ≠ 0 := by intro hh; exact hg (eq_neg_of_add_eq_zero_right hh)
    simp [hh, hg]
  · have hh : κ - α ≠ 0 := sub_ne_zero.mpr (fun h => ha h.symm)
    simp [hh, ha]
  · have hh : κ - α ≠ 0 := sub_ne_zero.mpr (fun h => ha h.symm)
    simp [hh, ha]

end KernelFourier
end FareyGoldbach.ModP2Seesaw

namespace FareyGoldbach.ModP2Seesaw
noncomputable section

/-- The full short set, represented by the ordinary residues below (2p). -/
def shortUnitSlots (p : ℕ) [Fact p.Prime] : Finset (UnitP2 p) :=
  Finset.univ.filter (fun M : UnitP2 p => (M : ModP2 p).val < 2 * p)

/-- The odd half of the short set. -/
def oddShortUnitSlots (p : ℕ) [Fact p.Prime] : Finset (UnitP2 p) :=
  (shortUnitSlots p).filter (fun M : UnitP2 p => Odd (M : ModP2 p).val)

private theorem shortDigit_val_le_one (p : ℕ) [Fact p.Prime] (a : LowUnit p)
    (u : ZMod p) (h : ((geomUnitLiftDigit p a u : UnitP2 p) : ModP2 p).val < 2*p) :
    u.val ≤ 1 := by
  rw [geom_unit_lift_val, geom_val_digits] at h
  by_contra hn
  have hm : p * 2 ≤ p * u.val := Nat.mul_le_mul_left p (by omega)
  omega

theorem shortUnitSlots_fibre_card_le (p : ℕ) [Fact p.Prime] (a : LowUnit p) :
    (slotSupportFibre p (shortUnitSlots p) a).card ≤ 2 := by
  classical
  have hsubset : slotSupportFibre p (shortUnitSlots p) a ⊆ {0,1} := by
    intro u hu
    have hu' := (Finset.mem_filter.mp hu).2
    have hlt := (Finset.mem_filter.mp hu').2
    have hval := shortDigit_val_le_one p a u hlt
    have h1 : (1 : ZMod p).val = 1 := by
      exact ZMod.val_one'' (Fact.out : p.Prime).one_lt.ne'
    obtain h0 | h1u : u.val = 0 ∨ u.val = 1 := by omega
    · have h : u = 0 := ZMod.val_injective p (by rw [ZMod.val_zero]; exact h0)
      simp [h]
    · have h : u = 1 := ZMod.val_injective p (h1u.trans h1.symm)
      simp [h]
  exact (Finset.card_le_card hsubset).trans (by simp)

theorem oddShortUnitSlots_fibre_card_le (p : ℕ) [Fact p.Prime] (hp : Odd p) (a : LowUnit p) :
    (slotSupportFibre p (oddShortUnitSlots p) a).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun u hu v hv => ?_
  have hu' := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).2)
  have hv' := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2)
  have huval := shortDigit_val_le_one p a u (Finset.mem_filter.mp hu'.1).2
  have hvval := shortDigit_val_le_one p a v (Finset.mem_filter.mp hv'.1).2
  have huo := hu'.2
  have hvo := hv'.2
  rw [geom_unit_lift_val, geom_val_digits] at huo hvo
  obtain ⟨r, hr⟩ := hp
  obtain h0 | h1 : u.val = 0 ∨ u.val = 1 := by omega
  · obtain h2 | h3 : v.val = 0 ∨ v.val = 1 := by omega
    · exact ZMod.val_injective p (h0.trans h2.symm)
    · simp only [h0, h3, mul_zero, add_zero, mul_one] at huo hvo
      obtain ⟨s, hs⟩ := huo
      obtain ⟨t, ht⟩ := hvo
      omega
  · obtain h2 | h3 : v.val = 0 ∨ v.val = 1 := by omega
    · simp only [h1, h2, mul_zero, add_zero, mul_one] at huo hvo
      obtain ⟨s, hs⟩ := huo
      obtain ⟨t, ht⟩ := hvo
      omega
    · exact ZMod.val_injective p (h1.trans h3.symm)

end
end FareyGoldbach.ModP2Seesaw

namespace FareyGoldbach.ModP2Seesaw

noncomputable section
open scoped BigOperators InnerProductSpace

/-- Coordinate evaluation commutes with finite sums in counting Euclidean space. -/
theorem digitL2_sum_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → L2 κ) (k : κ) : (∑ i, f i) k = ∑ i, f i k :=
  map_sum (EuclideanSpace.projₗ k) _ _

/-- A finite Euclidean vector is its sum of coordinate vectors. -/
theorem digitL2_expand {ι : Type*} [Fintype ι] [DecidableEq ι] (f : L2 ι) :
    f = ∑ i, f i • EuclideanSpace.single i (1 : ℂ) := by
  apply PiLp.ext
  intro i
  rw [digitL2_sum_apply]
  simp [PiLp.single_apply]

/-- A linear map between counting Euclidean spaces is determined by its columns. -/
theorem digitCLM_ext_single {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {A B : L2 ι →L[ℂ] L2 κ}
    (h : ∀ i, A (EuclideanSpace.single i (1 : ℂ)) = B (EuclideanSpace.single i (1 : ℂ))) :
    A = B := by
  apply ContinuousLinearMap.ext
  intro f
  conv_lhs => rw [digitL2_expand f]
  conv_rhs => rw [digitL2_expand f]
  simp only [map_sum, map_smul, h]

section Assembly
variable (p : ℕ) [Fact p.Prime]
local notation "DIdx" => LowUnit p × ZMod p
local notation "DH" => L2 DIdx

/-- The concrete compression expressed in the two digit Fourier coordinates. -/
def digitConjugate (ν : LowUnit p) : DH →L[ℂ] DH :=
  let U := unitDigitFourier p
  U.toLinearIsometry.toContinuousLinearMap.comp
    ((T p ν).comp U.symm.toLinearIsometry.toContinuousLinearMap)

private theorem inverse_single_at (c : LowUnit p) (γ : ZMod p)
    (a : LowUnit p) (u : ZMod p) :
    (unitDigitFourier p).symm (EuclideanSpace.single (c,γ) (1 : ℂ))
      (geomUnitLiftDigit p a u) =
      if a = c then digitCoefficient p * ZMod.stdAddChar (γ * u) else 0 := by
  classical
  rw [unitDigitFourier_symm_apply]
  by_cases h : a = c
  · subst a
    simp [PiLp.single_apply, eq_comm]
  · simp [h]

private theorem inverse_single_sum (c : LowUnit p) (γ : ZMod p) :
    (unitDigitFourier p).symm (EuclideanSpace.single (c,γ) (1 : ℂ)) =
      ∑ v : ZMod p, (digitCoefficient p * ZMod.stdAddChar (γ*v)) •
        EuclideanSpace.single (geomUnitLiftDigit p c v) (1 : ℂ) := by
  classical
  apply PiLp.ext
  intro m'
  obtain ⟨⟨a,u⟩, rfl⟩ := (geomUnitDigits p).surjective m'
  change (unitDigitFourier p).symm (EuclideanSpace.single (c,γ) (1 : ℂ))
      (geomUnitLiftDigit p a u) = _
  rw [inverse_single_at]
  have h (v : ZMod p) :
      geomUnitLiftDigit p a u = geomUnitLiftDigit p c v ↔ a = c ∧ u = v := by
    change (geomUnitDigits p) (a,u) = (geomUnitDigits p) (c,v) ↔ _
    rw [(geomUnitDigits p).injective.eq_iff, Prod.mk.injEq]
  simp only [digitL2_sum_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  change (if a = c then digitCoefficient p * ZMod.stdAddChar (γ*u) else 0) =
    ∑ v : ZMod p, (digitCoefficient p * ZMod.stdAddChar (γ*v)) *
      (if geomUnitLiftDigit p a u = geomUnitLiftDigit p c v then 1 else 0)
  simp only [h, mul_ite, mul_one, mul_zero]
  by_cases hca : a = c
  · subst a
    simp
  · simp [hca]

/-- Matrix entries of the compression in digit Fourier coordinates. -/
theorem digitConjugate_entry (ν : LowUnit p) (a c : LowUnit p) (α γ : ZMod p) :
    (digitConjugate p ν (EuclideanSpace.single (c,γ) (1 : ℂ))) (a,α) =
    (digitCoefficient p)^2 * ∑ u : ZMod p, ∑ v : ZMod p,
      ZMod.stdAddChar (-(α*u)) *
        (T p ν (EuclideanSpace.single (geomUnitLiftDigit p c v) (1 : ℂ)))
          (geomUnitLiftDigit p a u) * ZMod.stdAddChar (γ*v) := by
  change unitDigitFourier p (T p ν ((unitDigitFourier p).symm
    (EuclideanSpace.single (c,γ) (1:ℂ)))) (a,α) = _
  rw [unitDigitFourier_apply, inverse_single_sum]
  simp only [map_sum, map_smul, digitL2_sum_apply, PiLp.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

end Assembly
end
end FareyGoldbach.ModP2Seesaw

namespace FareyGoldbach.ModP2Seesaw

noncomputable section
open scoped BigOperators InnerProductSpace

section Coordinates
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Coordinate extension by zero is isometric for counting measure. -/
abbrev digitPush (e : ι ↪ κ) : L2 ι →ₗᵢ[ℂ] L2 κ :=
  LinearIsometry.piLpExtendByZero 2 ℂ ℂ e

/-- Coordinate restriction for the indicated embedding. -/
def digitPull (e : ι ↪ κ) : L2 κ →L[ℂ] L2 ι :=
  ({ toFun := fun x => WithLp.toLp 2 (fun i => x (e i))
     map_add' := by intros; rfl
     map_smul' := by intros; rfl } : L2 κ →ₗ[ℂ] L2 ι).toContinuousLinearMap

@[simp] theorem digitPull_apply (e : ι ↪ κ) (x : L2 κ) (i : ι) :
    digitPull e x i = x (e i) := rfl

@[simp] theorem digitPush_apply_image (e : ι ↪ κ) (x : L2 ι) (i : ι) :
    digitPush e x (e i) = x i := by
  change Function.extend e x.ofLp 0 (e i) = x i
  exact Function.Injective.extend_apply e.injective x.ofLp 0 i

@[simp] theorem digitPull_push (e : ι ↪ κ) (x : L2 ι) :
    digitPull e (digitPush e x) = x := by
  apply PiLp.ext
  intro i
  exact digitPush_apply_image e x i

theorem digitPull_norm_le (e : ι ↪ κ) : ‖digitPull e‖ ≤ 1 := by
  classical
  apply (digitPull e).opNorm_le_bound zero_le_one
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq, digitPull_apply]
  calc
    _ = ∑ k ∈ Finset.univ.map e, ‖x k‖^2 := (Finset.sum_map _ e _).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem digitPush_pull_apply [DecidableEq κ] (e : ι ↪ κ) (x : L2 κ) (j : κ) :
    digitPush e (digitPull e x) j = if j ∈ Set.range e then x j else 0 := by
  classical
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    rw [digitPush_apply_image, digitPull_apply]
    simp
  · rw [LinearIsometry.piLpExtendByZero_apply_eq_zero hj]
    simp [hj]

end Coordinates

section ConcreteIndices
variable (p : ℕ) [Fact p.Prime]

/-- Nonzero and zero digit indices embedded in the full Fourier coordinates. -/
def highDigitIndex : HighIndex p ↪ (LowUnit p × ZMod p) where
  toFun a := (a.1, (a.2 : ZMod p))
  inj' := by
    intro x y h
    change (x.1, (x.2 : ZMod p)) = (y.1, (y.2 : ZMod p)) at h
    exact Prod.ext (congrArg (Prod.fst : LowUnit p × ZMod p → LowUnit p) h)
      (Units.ext (congrArg (Prod.snd : LowUnit p × ZMod p → ZMod p) h))

def zeroDigitIndex : LowUnit p ↪ (LowUnit p × ZMod p) where
  toFun a := (a, 0)
  inj' := by
    intro a c h
    exact congrArg (Prod.fst : LowUnit p × ZMod p → LowUnit p) h

theorem mem_highDigitIndex (j : LowUnit p × ZMod p) :
    j ∈ Set.range (highDigitIndex p) ↔ j.2 ≠ 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact a.2.ne_zero
  · intro h
    exact ⟨(j.1, Units.mk0 j.2 h), by cases j; rfl⟩

theorem mem_zeroDigitIndex (j : LowUnit p × ZMod p) :
    j ∈ Set.range (zeroDigitIndex p) ↔ j.2 = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    rfl
  · intro h
    exact ⟨j.1, Prod.ext rfl h.symm⟩

/-- Extract the concrete zero block in its zero-frequency coordinates. -/
def zeroDigitModel (ν : LowUnit p) : L2 (LowUnit p) →L[ℂ] L2 (LowUnit p) :=
  (digitPull (zeroDigitIndex p)).comp
    ((digitConjugate p ν).comp (digitPush (zeroDigitIndex p)).toContinuousLinearMap)

/-- Extract the concrete high block in its nonzero-frequency coordinates. -/
def highDigitModel (ν : LowUnit p) : L2 (HighIndex p) →L[ℂ] L2 (HighIndex p) :=
  (digitPull (highDigitIndex p)).comp
    ((digitConjugate p ν).comp (digitPush (highDigitIndex p)).toContinuousLinearMap)

theorem highDigitIndex_card : Fintype.card (HighIndex p) = (p - 1)^2 := by
  rw [Fintype.card_prod, ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
  ring

end ConcreteIndices
end
end FareyGoldbach.ModP2Seesaw

namespace FareyGoldbach.ModP2Seesaw

noncomputable section
open scoped BigOperators InnerProductSpace

section DigitModels
variable (p : ℕ) [Fact p.Prime]
local notation "DIdx" => LowUnit p × ZMod p
local notation "DH" => L2 DIdx

/-- Zero-frequency mask in Fourier coordinates. -/
abbrev digitLowMask : DH →L[ℂ] DH := coordinateMask (fun j : DIdx => j.2 = 0)

/-- Nonzero-frequency mask in Fourier coordinates. -/
abbrev digitHighMask : DH →L[ℂ] DH := coordinateMask (fun j : DIdx => j.2 ≠ 0)

theorem digitConjugate_onFourier (ν : LowUnit p) (f : L2 (UnitP2 p)) :
    digitConjugate p ν (unitDigitFourier p f) = unitDigitFourier p (T p ν f) := by
  change unitDigitFourier p (T p ν ((unitDigitFourier p).symm (unitDigitFourier p f))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem unitDigitFourier_Pi0 (f : L2 (UnitP2 p)) :
    unitDigitFourier p (Pi_0 p f) = digitLowMask p (unitDigitFourier p f) := by
  change unitDigitFourier p ((unitDigitFourier p).symm (digitLowMask p (unitDigitFourier p f))) = _
  exact (unitDigitFourier p).apply_symm_apply _

theorem unitDigitFourier_Pihi (f : L2 (UnitP2 p)) :
    unitDigitFourier p (Pi_hi p f) = digitHighMask p (unitDigitFourier p f) := by
  change unitDigitFourier p (f - Pi_0 p f) = _
  rw [map_sub, unitDigitFourier_Pi0]
  apply PiLp.ext
  intro j
  by_cases hj : j.2 = 0 <;> simp [coordinateMask_apply, hj]

theorem digitLowMask_as_push (x : DH) :
    digitLowMask p x = digitPush (zeroDigitIndex p) (digitPull (zeroDigitIndex p) x) := by
  apply PiLp.ext
  intro j
  simp only [coordinateMask_apply, digitPush_pull_apply, mem_zeroDigitIndex]

theorem digitHighMask_as_push (x : DH) :
    digitHighMask p x = digitPush (highDigitIndex p) (digitPull (highDigitIndex p) x) := by
  apply PiLp.ext
  intro j
  simp only [coordinateMask_apply, digitPush_pull_apply, mem_highDigitIndex]

theorem concrete_T0_in_digits (ν : LowUnit p) (f : L2 (UnitP2 p)) :
    unitDigitFourier p (T_0 p ν f) =
      digitPush (zeroDigitIndex p) (zeroDigitModel p ν (digitPull (zeroDigitIndex p)
        (unitDigitFourier p f))) := by
  change unitDigitFourier p (Pi_0 p (T p ν (Pi_0 p f))) = _
  rw [unitDigitFourier_Pi0, ← digitConjugate_onFourier,
    unitDigitFourier_Pi0, digitLowMask_as_push, digitLowMask_as_push]
  rfl

theorem concrete_Thi_in_digits (ν : LowUnit p) (f : L2 (UnitP2 p)) :
    unitDigitFourier p (T_hi p ν f) =
      digitPush (highDigitIndex p) (highDigitModel p ν (digitPull (highDigitIndex p)
        (unitDigitFourier p f))) := by
  change unitDigitFourier p (Pi_hi p (T p ν (Pi_hi p f))) = _
  rw [unitDigitFourier_Pihi, ← digitConjugate_onFourier,
    unitDigitFourier_Pihi, digitHighMask_as_push, digitHighMask_as_push]
  rfl

theorem concrete_T0_norm_le_model (ν : LowUnit p) :
    ‖T_0 p ν‖ ≤ ‖zeroDigitModel p ν‖ := by
  apply (T_0 p ν).opNorm_le_bound (norm_nonneg _)
  intro f
  rw [← (unitDigitFourier p).norm_map (T_0 p ν f), concrete_T0_in_digits,
    (digitPush (zeroDigitIndex p)).norm_map]
  apply ((zeroDigitModel p ν).le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ‖digitPull (zeroDigitIndex p)‖ * ‖unitDigitFourier p f‖ := (digitPull (zeroDigitIndex p)).le_opNorm _
    _ ≤ _ := by rw [(unitDigitFourier p).norm_map]; simpa using
      (mul_le_mul_of_nonneg_right (digitPull_norm_le (zeroDigitIndex p)) (norm_nonneg f))

theorem concrete_Thi_norm_le_model (ν : LowUnit p) :
    ‖T_hi p ν‖ ≤ ‖highDigitModel p ν‖ := by
  apply (T_hi p ν).opNorm_le_bound (norm_nonneg _)
  intro f
  rw [← (unitDigitFourier p).norm_map (T_hi p ν f), concrete_Thi_in_digits,
    (digitPush (highDigitIndex p)).norm_map]
  apply ((highDigitModel p ν).le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ‖digitPull (highDigitIndex p)‖ * ‖unitDigitFourier p f‖ := (digitPull (highDigitIndex p)).le_opNorm _
    _ ≤ _ := by rw [(unitDigitFourier p).norm_map]; simpa using
      (mul_le_mul_of_nonneg_right (digitPull_norm_le (highDigitIndex p)) (norm_nonneg f))

end DigitModels

private theorem digitMask_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Prop) [DecidablePred S] (j : ι) :
    coordinateMask S (EuclideanSpace.single j (1:ℂ)) =
      if S j then EuclideanSpace.single j (1:ℂ) else 0 := by
  apply PiLp.ext
  intro i
  by_cases hi : i = j
  · subst i
    by_cases hj : S j <;> simp [coordinateMask_apply, hj]
  · by_cases hj : S j <;> simp [coordinateMask_apply, hi, hj]

section Split
variable (p : ℕ) [Fact p.Prime]
local notation "DIdx" => LowUnit p × ZMod p
local notation "DH" => L2 DIdx

/-- Vanishing of the mixed Fourier entries determines the entire operator decomposition. -/
theorem concrete_T_split_of_mixed (ν : LowUnit p)
    (hMixed : ∀ a c : LowUnit p, ∀ α γ : ZMod p,
      ((α = 0 ∧ γ ≠ 0) ∨ (α ≠ 0 ∧ γ = 0)) →
      (digitConjugate p ν (EuclideanSpace.single (c,γ) (1:ℂ))) (a,α) = 0) :
    T p ν = T_hi p ν + T_0 p ν := by
  let A := digitConjugate p ν
  let H := digitHighMask p
  let Z := digitLowMask p
  have hs : A = H.comp (A.comp H) + Z.comp (A.comp Z) := by
    apply digitCLM_ext_single
    rintro ⟨c, γ⟩
    apply PiLp.ext
    rintro ⟨a, α⟩
    change A (EuclideanSpace.single (c,γ) (1:ℂ)) (a,α) =
      (H (A (H (EuclideanSpace.single (c,γ) (1:ℂ)))) (a,α)) +
        Z (A (Z (EuclideanSpace.single (c,γ) (1:ℂ)))) (a,α)
    dsimp [H,Z]
    simp only [digitMask_single]
    by_cases ha : α = 0 <;> by_cases hg : γ = 0
    · simp [coordinateMask_apply, ha, hg]
    · simpa [A, coordinateMask_apply, ha, hg] using hMixed a c α γ (Or.inl ⟨ha,hg⟩)
    · simpa [A, coordinateMask_apply, ha, hg] using hMixed a c α γ (Or.inr ⟨ha,hg⟩)
    · simp [coordinateMask_apply, ha, hg]
  apply ContinuousLinearMap.ext
  intro f
  apply (unitDigitFourier p).injective
  change unitDigitFourier p (T p ν f) =
    unitDigitFourier p (Pi_hi p (T p ν (Pi_hi p f)) + Pi_0 p (T p ν (Pi_0 p f)))
  simp only [map_add, unitDigitFourier_Pihi, unitDigitFourier_Pi0, ← digitConjugate_onFourier]
  have hf := congrArg (fun A : DH →L[ℂ] DH => A (unitDigitFourier p f)) hs
  exact hf

theorem concrete_T_blocks_orthogonal (ν : LowUnit p) (f g : L2 (UnitP2 p)) :
    ⟪T_hi p ν f, T_0 p ν g⟫_ℂ = 0 := by
  rw [← (unitDigitFourier p).inner_map_map, concrete_Thi_in_digits, concrete_T0_in_digits,
    PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : j.2 = 0
  · have hn : j ∉ Set.range (highDigitIndex p) := (mem_highDigitIndex p j).not.mpr (fun ne => ne h)
    rw [LinearIsometry.piLpExtendByZero_apply_eq_zero hn]
    exact inner_zero_left _
  · have hn : j ∉ Set.range (zeroDigitIndex p) := (mem_zeroDigitIndex p j).not.mpr h
    rw [LinearIsometry.piLpExtendByZero_apply_eq_zero hn]
    exact inner_zero_right _

end Split
end
end FareyGoldbach.ModP2Seesaw

namespace FareyGoldbach.ModP2Seesaw

open scoped BigOperators
noncomputable section
section ConcreteDigitKernel

variable (p : ℕ) [Fact p.Prime]

local notation "G" => ModP2 p
local notation "k" => ZMod p
local notation "eG" => (ZMod.stdAddChar : AddChar G ℂ)
local notation "ek" => (ZMod.stdAddChar : AddChar k ℂ)

private theorem kernel_prime_ne_zero : (p : ℂ) ≠ 0 := by
  exact_mod_cast (Fact.out : Nat.Prime p).ne_zero

private theorem kernel_two_inv (hp2 : p ≠ 2) : (2 : G) * (2 : G)⁻¹ = 1 := by
  apply ZMod.mul_inv_of_unit
  apply (geom_isUnit_iff_reduce_ne_zero p _).mpr
  have h : geomReduce p (2 : G) = (2 : k) := map_natCast (geomReduce p) 2
  rw [h]
  exact geom_two_ne_zero p hp2

theorem kernel_base_digit_exists (hp2 : p ≠ 2) (a c x : LowUnit p)
    (hcrit : (x : k)^2 = (a : k) * (c : k)) :
    ∃ u : k, ((geomUnitLiftDigit p x u : G)) ^ 2 =
      geomLift p (a : k) * geomLift p (c : k) := by
  have hm : (geomReduce p (geomLift p (x : k))) ^ 2 =
      geomReduce p (geomLift p (a : k) * geomLift p (c : k)) := by
    rw [map_mul, geom_reduce_lift, geom_reduce_lift, geom_reduce_lift]
    exact hcrit
  have h2 : (2 : k) * geomReduce p (geomLift p (x : k)) ≠ 0 := by
    rw [geom_reduce_lift]
    exact mul_ne_zero (geom_two_ne_zero p hp2) x.ne_zero
  obtain ⟨u, hu, -⟩ := geom_square_root_unique_digit p _ _ hm h2
  refine ⟨u, ?_⟩
  simpa only [geom_unit_lift_val] using hu

/-- The high digit of the unique depth-two square root of the low-lift product at a critical residue. -/
def kernelBaseRootDigit (hp2 : p ≠ 2) (a c x : LowUnit p) : k :=
  if h : (x : k)^2 = (a : k) * (c : k) then
    Classical.choose (kernel_base_digit_exists p hp2 a c x h) else 0

def kernelBaseRoot (hp2 : p ≠ 2) (a c x : LowUnit p) : UnitP2 p :=
  geomUnitLiftDigit p x (kernelBaseRootDigit p hp2 a c x)

theorem kernelBaseRoot_spec (hp2 : p ≠ 2) (a c x : LowUnit p)
    (hcrit : (x : k)^2 = (a : k) * (c : k)) :
    (kernelBaseRoot p hp2 a c x : G) ^ 2 =
      geomLift p (a : k) * geomLift p (c : k) := by
  unfold kernelBaseRoot kernelBaseRootDigit
  rw [dite_eq_left hcrit]
  exact Classical.choose_spec (kernel_base_digit_exists p hp2 a c x hcrit)

/-- The phase factor multiplying the two high-digit plane waves. -/
def sameSignKernelPhase (hp2 : p ≠ 2) (ν a c x : LowUnit p) : ℂ :=
  eG (-4 * (kernelBaseRoot p hp2 a c x : G)) *
    ek ((ν : k) * ((a : k) + (c : k)) / (x : k))

/-- The opposite-sign phase for a critical low residue. -/
def oppositeSignKernelPhase (ν a c x : LowUnit p) : ℂ :=
  ek (-((ν : k) * ((a : k) + (c : k)) / (x : k)))

theorem sameSignKernelPhase_norm (hp2 : p ≠ 2) (ν a c x : LowUnit p) :
    ‖sameSignKernelPhase p hp2 ν a c x‖ = 1 := by
  simp only [sameSignKernelPhase, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]

private theorem concreteT_entry_stationary_sum (hp2 : p ≠ 2) (ν : LowUnit p)
    (M M' : UnitP2 p) :
    let N := geomDigit p (ν : k)
    let half := (2 : G)⁻¹
    (T p ν (EuclideanSpace.single M' (1 : ℂ))) M =
      ((p : ℂ)^2)⁻¹ * ∑ x : UnitP2 p, if (x : G)^2 = (M : G) * (M' : G) then
        eG (-2 * ((x : G) + geomShiftedRoot p N (M : G) (M' : G) half x)) +
        eG (-2 * ((x : G) - geomShiftedRoot p N (M : G) (M' : G) half x)) else 0 := by
  dsimp only
  rw [concreteT_entry_kloosterman]
  rw [mul_assoc, geom_two_plane_stationary_product p hp2 _
    (M : G) (M' : G) (2 : G)⁻¹ (geom_reduce_digit p (ν : k)) (kernel_two_inv p hp2)]
  rw [← mul_assoc]
  congr 1
  have hp0 := kernel_prime_ne_zero p
  field_simp

private theorem concrete_perturbed_root (hp2 : p ≠ 2) (a c x : LowUnit p)
    (u v : k) (hcrit : (x : k)^2 = (a : k) * (c : k)) :
    let w := kernelBaseRootDigit p hp2 a c x +
      ((c : k) * u + (a : k) * v) / (2 * (x : k))
    (geomUnitLiftDigit p x w : G) ^ 2 =
      (geomUnitLiftDigit p a u : G) * (geomUnitLiftDigit p c v : G) := by
  dsimp only
  have hb := geom_perturbed_root p hp2 (a : k) (c : k) u v
    (kernelBaseRoot p hp2 a c x) (kernelBaseRoot_spec p hp2 a c x hcrit)
  have hred : geomReduce p (kernelBaseRoot p hp2 a c x : G) = (x : k) :=
    geom_reduce_unit_lift p x (kernelBaseRootDigit p hp2 a c x)
  rw [hred] at hb
  unfold kernelBaseRoot at hb
  simp only [geom_unit_lift_val] at hb ⊢
  rw [geom_digit_add, ← add_assoc]
  exact hb

private theorem concrete_shifted_phase_at_perturbed (hp2 : p ≠ 2) (ν a c x : LowUnit p)
    (u v : k) :
    let M := (geomUnitLiftDigit p a u : G)
    let M' := (geomUnitLiftDigit p c v : G)
    let N := geomDigit p (ν : k)
    let half := (2 : G)⁻¹
    let w := kernelBaseRootDigit p hp2 a c x +
      ((c : k) * u + (a : k) * v) / (2 * (x : k))
    let r := geomUnitLiftDigit p x w
    eG (-2 * ((r : G) + geomShiftedRoot p N M M' half r)) +
      eG (-2 * ((r : G) - geomShiftedRoot p N M M' half r)) =
    sameSignKernelPhase p hp2 ν a c x *
       ek ((-2 * (c : k) / (x : k)) * u) *
       ek ((-2 * (a : k) / (x : k)) * v) +
      oppositeSignKernelPhase p ν a c x := by
  dsimp only
  let M := (geomUnitLiftDigit p a u : G)
  let M' := (geomUnitLiftDigit p c v : G)
  let N := geomDigit p (ν : k)
  let half := (2 : G)⁻¹
  let w := kernelBaseRootDigit p hp2 a c x +
    ((c : k) * u + (a : k) * v) / (2 * (x : k))
  let r := geomUnitLiftDigit p x w
  change eG (-2 * ((r : G) + geomShiftedRoot p N M M' half r)) +
    eG (-2 * ((r : G) - geomShiftedRoot p N M M' half r)) = _
  obtain ⟨hplus, hminus⟩ := geom_shifted_root_phases p M M' half r (ν : k) (kernel_two_inv p hp2)
  change -2 * ((r : G) + geomShiftedRoot p N M M' half r) = _ at hplus
  change -2 * ((r : G) - geomShiftedRoot p N M M' half r) = _ at hminus
  rw [hplus, hminus]
  have hr : geomReduce p (r : G) = (x : k) := geom_reduce_unit_lift p x w
  have hM : geomReduce p M = (a : k) := geom_reduce_unit_lift p a u
  have hM' : geomReduce p M' = (c : k) := geom_reduce_unit_lift p c v
  rw [hr, hM, hM']
  have hrealroot : (r : G) = (kernelBaseRoot p hp2 a c x : G) +
      geomDigit p (((c : k) * u + (a : k) * v) / (2 * (x : k))) := by
    dsimp [r, w, kernelBaseRoot]
    rw [geom_unit_lift_val, geom_unit_lift_val, geom_digit_add, add_assoc]
  rw [hrealroot]
  rw [geom_expand_same_sign_digits p hp2 (a : k) (c : k) u v (ν : k) (x : k)
    (kernelBaseRoot p hp2 a c x : G) x.ne_zero]
  simp only [sameSignKernelPhase, oppositeSignKernelPhase,
    AddChar.map_add_eq_mul, geom_digit_stdChar, mul_assoc]

private theorem concrete_digit_root_fibre_sum (hp2 : p ≠ 2) (ν a c x : LowUnit p)
    (u v : k) :
    let M := (geomUnitLiftDigit p a u : G)
    let M' := (geomUnitLiftDigit p c v : G)
    let N := geomDigit p (ν : k)
    let half := (2 : G)⁻¹
    (∑ w : k, let r := geomUnitLiftDigit p x w
      if (r : G)^2 = M*M' then
        eG (-2 * ((r : G) + geomShiftedRoot p N M M' half r)) +
        eG (-2 * ((r : G) - geomShiftedRoot p N M M' half r)) else 0) =
    if (x : k)^2 = (a : k)*(c : k) then
      sameSignKernelPhase p hp2 ν a c x *
        ek ((-2 * (c : k) / (x : k)) * u) *
        ek ((-2 * (a : k) / (x : k)) * v) +
      oppositeSignKernelPhase p ν a c x else 0 := by
  classical
  dsimp only
  let M := (geomUnitLiftDigit p a u : G)
  let M' := (geomUnitLiftDigit p c v : G)
  let N := geomDigit p (ν : k)
  let half := (2 : G)⁻¹
  let F (w : k) : ℂ :=
    let r := geomUnitLiftDigit p x w
    if (r : G)^2 = M*M' then
      eG (-2 * ((r : G) + geomShiftedRoot p N M M' half r)) +
      eG (-2 * ((r : G) - geomShiftedRoot p N M M' half r)) else 0
  change (∑ w : k, F w) = _
  by_cases hcrit : (x : k)^2 = (a : k)*(c : k)
  · rw [ite_eq_left hcrit]
    let w := kernelBaseRootDigit p hp2 a c x +
      ((c : k) * u + (a : k) * v) / (2 * (x : k))
    have hw : (geomUnitLiftDigit p x w : G)^2 = M*M' :=
      concrete_perturbed_root p hp2 a c x u v hcrit
    rw [Finset.sum_eq_single w]
    · dsimp only [F]
      rw [ite_eq_left hw]
      exact concrete_shifted_phase_at_perturbed p hp2 ν a c x u v
    · intro z _ hne
      dsimp only [F]
      refine ite_eq_right fun hz => hne ?_
      have ht : (geomUnitLiftDigit p x z : G) = (geomUnitLiftDigit p x w : G) := by
        apply geom_roots_eq_of_reduce_eq p hp2 _ _ (geomUnitLiftDigit p x w).isUnit
        · exact hz.trans hw.symm
        · rw [geom_reduce_unit_lift, geom_reduce_unit_lift]
      have hh : geomUnitDigits p (x, z) = geomUnitDigits p (x, w) := by
        change geomUnitLiftDigit p x z = geomUnitLiftDigit p x w
        exact Units.ext ht
      exact congrArg Prod.snd ((geomUnitDigits p).injective hh)
    · simp
  · rw [ite_eq_right hcrit]
    apply Finset.sum_eq_zero
    intro z _
    dsimp only [F]
    refine ite_eq_right fun hz => hcrit ?_
    have hr := congrArg (geomReduce p) hz
    simpa only [M, M', map_pow, map_mul, geom_reduce_unit_lift] using hr

/-- The actual finite compression in low and high digit coordinates, after resolving the two roots. -/
theorem concreteT_digit_kernel_phase (hp2 : p ≠ 2) (ν a c : LowUnit p) (u v : k) :
    (T p ν (EuclideanSpace.single (geomUnitLiftDigit p c v) (1 : ℂ)))
      (geomUnitLiftDigit p a u) =
      ((p : ℂ)^2)⁻¹ * ∑ x : LowUnit p,
        if (x : k)^2 = (a : k) * (c : k) then
          sameSignKernelPhase p hp2 ν a c x *
            ek ((-2 * (c : k) / (x : k)) * u) *
            ek ((-2 * (a : k) / (x : k)) * v) +
          oppositeSignKernelPhase p ν a c x else 0 := by
  rw [concreteT_entry_stationary_sum p hp2]
  dsimp only
  rw [← (geomUnitDigits p).sum_comp, Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact concrete_digit_root_fibre_sum p hp2 ν a c x u v

/-- The raw conjugated coefficient, evaluated using additive orthogonality at both digits. -/
theorem concreteT_raw_digit_transform (hp2 : p ≠ 2) (ν a c : LowUnit p) (α γ : k) :
    (digitCoefficient p)^2 * (∑ u : k, ∑ v : k,
      ek (-(α*u)) *
        (T p ν (EuclideanSpace.single (geomUnitLiftDigit p c v) (1 : ℂ)))
          (geomUnitLiftDigit p a u) * ek (γ*v)) =
    (p : ℂ)⁻¹ * ∑ x : LowUnit p, if (x : k)^2 = (a : k) * (c : k) then
      (if α = -2 * (c : k) / (x : k) ∧ γ = 2 * (a : k) / (x : k) then
        sameSignKernelPhase p hp2 ν a c x else 0) +
      (if α = 0 ∧ γ = 0 then oppositeSignKernelPhase p ν a c x else 0) else 0 := by
  classical
  let K (x : LowUnit p) (u v : k) :=
    if (x : k)^2 = (a : k)*(c : k) then
      sameSignKernelPhase p hp2 ν a c x * ek ((-2 * (c : k) / (x : k)) * u) *
        ek ((-2 * (a : k) / (x : k)) * v) +
      oppositeSignKernelPhase p ν a c x else 0
  let H (x : LowUnit p) :=
    if (x : k)^2 = (a : k)*(c : k) then
      (if α = -2 * (c : k) / (x : k) ∧ γ = 2 * (a : k) / (x : k) then
        sameSignKernelPhase p hp2 ν a c x else 0) +
      (if α = 0 ∧ γ = 0 then oppositeSignKernelPhase p ν a c x else 0) else 0
  let S (x : LowUnit p) (u v : k) := ek (-(α*u)) * K x u v * ek (γ*v)
  let A := ((p : ℂ)^2)⁻¹
  have hentry (u v : k) :
      (T p ν (EuclideanSpace.single (geomUnitLiftDigit p c v) (1 : ℂ)))
        (geomUnitLiftDigit p a u) = A * ∑ x, K x u v :=
    concreteT_digit_kernel_phase p hp2 ν a c u v
  have hpull (u v : k) :
      ek (-(α*u)) * (A * ∑ x, K x u v) * ek (γ*v) = A * ∑ x, S x u v := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [S]
    ring
  have hswap :
      (∑ u : k, ∑ v : k, ∑ x : LowUnit p, S x u v) =
      ∑ x : LowUnit p, ∑ u : k, ∑ v : k, S x u v := by
    calc
      _ = ∑ u : k, ∑ x : LowUnit p, ∑ v : k, S x u v := by
        apply Finset.sum_congr rfl
        intro u _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hlocal (x : LowUnit p) : (∑ u : k, ∑ v : k, S x u v) = (p : ℂ)^2 * H x := by
    by_cases hcrit : (x : k)^2 = (a : k)*(c : k)
    · simp only [S, K, H, hcrit, ite_true]
      let κ := -2 * (c : k) / (x : k)
      let δ := -2 * (a : k) / (x : k)
      let h := sameSignKernelPhase p hp2 ν a c x
      let h0 := oppositeSignKernelPhase p ν a c x
      have hterm (u v : k) :
          ek (-(α*u)) * (h * ek (κ*u) * ek (δ*v) + h0) * ek (γ*v) =
          ek (-(α*u)) * (h * ek (κ*u) * ek (δ*v)) * ek (γ*v) +
          ek (-(α*u)) * (h0 * ek ((0 : k)*u) * ek ((0 : k)*v)) * ek (γ*v) := by
        simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
        ring
      change (∑ u : k, ∑ v : k,
        ek (-(α*u)) * (h * ek (κ*u) * ek (δ*v) + h0) * ek (γ*v)) = _
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [digitPlaneWave_transform p α γ κ δ h, digitPlaneWave_transform p α γ 0 0 h0]
      change
        (if α = κ ∧ γ = -δ then (p : ℂ)^2 * h else 0) +
          (if α = 0 ∧ γ = -(0 : k) then (p : ℂ)^2 * h0 else 0) =
        (p : ℂ)^2 * ((if α = κ ∧ γ = 2 * (a : k) / (x : k) then h else 0) +
          (if α = 0 ∧ γ = 0 then h0 else 0))
      have hδ : -δ = 2 * (a : k) / (x : k) := by dsimp [δ]; ring
      simp only [hδ, neg_zero, mul_add, mul_ite, mul_zero]
    · simp [S, K, H, hcrit]
  have hscale : (digitCoefficient p)^2 = (p : ℂ)⁻¹ := by
    have hp0 := kernel_prime_ne_zero p
    calc
      _ = (digitCoefficient p * digitCoefficient p) * ((p : ℂ) * (p : ℂ)⁻¹) := by
        rw [mul_inv_cancel₀ hp0, mul_one, pow_two]
      _ = _ := by rw [← mul_assoc, digitCoefficient_sq_mul, one_mul]
  change _ = (p : ℂ)⁻¹ * ∑ x, H x
  simp_rw [hentry, hpull]
  have hpullsum : (∑ u : k, ∑ v : k, A * ∑ x : LowUnit p, S x u v) =
      A * ∑ u : k, ∑ v : k, ∑ x : LowUnit p, S x u v := by
    simp only [Finset.mul_sum]
  rw [hpullsum, hswap]
  simp_rw [hlocal]
  rw [← Finset.mul_sum, hscale]
  dsimp only [A]
  rw [← mul_assoc (((p : ℂ)^2)⁻¹), inv_mul_cancel₀ (pow_ne_zero 2 (kernel_prime_ne_zero p)), one_mul]

/-- Entry of the concrete compression in the digit Fourier coordinates, expressed as a raw sum. -/
def rawConcreteDigitPair (ν a c : LowUnit p) (α γ : k) : ℂ :=
  (digitCoefficient p)^2 * ∑ u : k, ∑ v : k,
    ek (-(α*u)) *
      (T p ν (EuclideanSpace.single (geomUnitLiftDigit p c v) (1 : ℂ)))
        (geomUnitLiftDigit p a u) * ek (γ*v)

private theorem concrete_nonzero_alpha (hp2 : p ≠ 2) (c x : LowUnit p) :
    -2 * (c : k) / (x : k) ≠ 0 :=
  div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (geom_two_ne_zero p hp2)) c.ne_zero) x.ne_zero

private theorem concrete_nonzero_gamma (hp2 : p ≠ 2) (a x : LowUnit p) :
    2 * (a : k) / (x : k) ≠ 0 :=
  div_ne_zero (mul_ne_zero (geom_two_ne_zero p hp2) a.ne_zero) x.ne_zero

/-- Each mixed zero/nonzero block vanishes exactly. -/
theorem rawConcreteDigitPair_mixed_eq_zero (hp2 : p ≠ 2) (ν a c : LowUnit p) (α γ : k)
    (hmixed : (α = 0 ∧ γ ≠ 0) ∨ (α ≠ 0 ∧ γ = 0)) :
    rawConcreteDigitPair p ν a c α γ = 0 := by
  unfold rawConcreteDigitPair
  rw [concreteT_raw_digit_transform p hp2]
  have hhi (x : LowUnit p) :
      ¬(α = -2 * (c : k) / (x : k) ∧ γ = 2 * (a : k) / (x : k)) := by
    intro ⟨ha,hg⟩
    rcases hmixed with ⟨ha0,_⟩ | ⟨_,hg0⟩
    · exact concrete_nonzero_alpha p hp2 c x (ha.symm.trans ha0)
    · exact concrete_nonzero_gamma p hp2 a x (hg.symm.trans hg0)
  have hlo : ¬(α = 0 ∧ γ = 0) := by
    intro ⟨ha,hg⟩
    rcases hmixed with ⟨_,hne⟩ | ⟨hne,_⟩
    · exact hne hg
    · exact hne ha
  trans (p : ℂ)⁻¹ * (0 : ℂ)
  · congr 1
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : (x : k)^2 = (a : k) * (c : k)
    · rw [ite_eq_left hx, ite_eq_right (hhi x), ite_eq_right hlo, add_zero]
    · exact ite_eq_right hx
  · exact mul_zero _

/-- The zero-frequency matrix entry of the actual compression. -/
theorem rawConcreteDigitPair_zero_zero (hp2 : p ≠ 2) (ν a c : LowUnit p) :
    rawConcreteDigitPair p ν a c 0 0 =
      (p : ℂ)⁻¹ * ∑ x : LowUnit p, if (x : k)^2 = (a : k)*(c : k) then
        oppositeSignKernelPhase p ν a c x else 0 := by
  unfold rawConcreteDigitPair
  rw [concreteT_raw_digit_transform p hp2]
  have hhi (x : LowUnit p) :
      0 ≠ -2 * (c : k) / (x : k) := (concrete_nonzero_alpha p hp2 c x).symm
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : (x : k)^2 = (a : k) * (c : k)
  · have hh : ¬((0 : k) = -2 * (c : k) / (x : k) ∧
        (0 : k) = 2 * (a : k) / (x : k)) := fun h => hhi x h.1
    have hz : (0 : k) = 0 ∧ (0 : k) = 0 := ⟨rfl, rfl⟩
    rw [ite_eq_left hx, ite_eq_left hx, ite_eq_right hh, ite_eq_left hz, zero_add]
  · simp only [hx, ite_false]

/-- The exact high-frequency matrix entry of the actual compression, with its canonical root lift. -/
theorem rawConcreteDigitPair_high_high (hp2 : p ≠ 2) (ν a c α γ : LowUnit p) :
    let x₀ : LowUnit p := Units.mk0 (-(a : k) * (α : k) / 2)
      (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr a.ne_zero) α.ne_zero) (geom_two_ne_zero p hp2))
    rawConcreteDigitPair p ν a c (α : k) (γ : k) =
      if (c : k) = (a : k)*(α : k)^2/(2 : k)^2 ∧ (γ : k) = -(2 : k)^2/(α : k)
      then (p : ℂ)⁻¹ * sameSignKernelPhase p hp2 ν a c x₀ else 0 := by
  classical
  dsimp only
  unfold rawConcreteDigitPair
  rw [concreteT_raw_digit_transform p hp2]
  have hsum :
      (∑ x : LowUnit p, if (x : k)^2 = (a : k) * (c : k) then
        (if (α : k) = -2 * (c : k) / (x : k) ∧
          (γ : k) = 2 * (a : k) / (x : k) then sameSignKernelPhase p hp2 ν a c x else 0) +
        (if (α : k) = 0 ∧ (γ : k) = 0 then oppositeSignKernelPhase p ν a c x else 0) else 0) =
      ∑ x : LowUnit p, if (x : k)^2 = (a : k) * (c : k) ∧
        (α : k) = -2 * (c : k) / (x : k) ∧ (γ : k) = 2 * (a : k) / (x : k)
        then sameSignKernelPhase p hp2 ν a c x else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : (x : k)^2 = (a : k) * (c : k) <;> simp [h, α.ne_zero]
  rw [hsum]
  exact sameSign_digitEntry p a c α γ (sameSignKernelPhase p hp2 ν a c) (geom_two_ne_zero p hp2)

end ConcreteDigitKernel
end
end FareyGoldbach.ModP2Seesaw

namespace FareyGoldbach.ModP2Seesaw

open scoped BigOperators InnerProductSpace
noncomputable section

section MulFourier
variable {G : Type*} [CommGroup G] [Fintype G]

abbrev ConvDual (G : Type*) [CommGroup G] := AddChar (Additive G) ℂ

omit [Fintype G] in
def convCharUnits (ψ : ConvDual G) : G →* ℂˣ := ψ.toMonoidHom.toHomUnits

omit [Fintype G] in
@[simp] theorem convCharUnits_apply (ψ : ConvDual G) (s : G) :
    (convCharUnits ψ s : ℂ) = ψ (Additive.ofMul s) := rfl

def convScale (G : Type*) [Fintype G] : ℂ := ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ)

theorem convScale_sq_mul : convScale G * convScale G * (Fintype.card G : ℂ) = 1 := by
  have h : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hr : (Real.sqrt (Fintype.card G : ℝ))⁻¹ * (Real.sqrt (Fintype.card G : ℝ))⁻¹ *
      (Fintype.card G : ℝ) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt h.le, inv_mul_cancel₀ h.ne']
  unfold convScale
  exact_mod_cast hr

def convCharacterVector (ψ : ConvDual G) : L2 G :=
  WithLp.toLp 2 (fun s : G => convScale G * (-ψ) (Additive.ofMul s))

@[simp] theorem convCharacterVector_apply (ψ : ConvDual G) (s : G) :
    convCharacterVector ψ s = convScale G * (-ψ) (Additive.ofMul s) := rfl

theorem convCharacterVector_orthonormal : Orthonormal ℂ (convCharacterVector (G := G)) := by
  classical
  rw [orthonormal_iff_ite]
  intro ψ χ
  rw [PiLp.inner_apply]
  have hc : (starRingEnd ℂ) (convScale G) = convScale G := by simp [convScale]
  have hχ := AddChar.wInner_cWeight_eq_boole (-ψ) (-χ)
  rw [RCLike.wInner_cWeight_eq_expect, Fintype.expect_eq_sum_div_card] at hχ
  have hcard : (Fintype.card (Additive G) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hq := (div_eq_iff hcard).mp hχ
  simp only [neg_inj, Fintype.card_additive] at hq
  calc
    _ = convScale G * convScale G * ∑ s : Additive G, ⟪(-ψ) s, (-χ) s⟫_ℂ := by
      rw [← (Additive.ofMul : G ≃ Additive G).sum_comp
        (fun s => ⟪(-ψ) s, (-χ) s⟫_ℂ), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      simp only [convCharacterVector_apply, RCLike.inner_apply', map_mul, hc]
      ring
    _ = _ := by
      rw [hq]
      change convScale G * convScale G * ((if ψ = χ then (1 : ℂ) else 0) *
        (Fintype.card G : ℂ)) = _
      by_cases h : ψ = χ <;> simp [h, convScale_sq_mul]

def convCharacterBasis : OrthonormalBasis (ConvDual G) ℂ (L2 G) := by
  let h := convCharacterVector_orthonormal (G := G)
  have hd : Fintype.card (ConvDual G) = Module.finrank ℂ (L2 G) := by
    rw [AddChar.card_eq, finrank_euclideanSpace, Fintype.card_additive]
  let b := basisOfOrthonormalOfCardEqFinrank h hd
  apply b.toOrthonormalBasis
  simpa only [b, coe_basisOfOrthonormalOfCardEqFinrank] using h

@[simp] theorem convCharacterBasis_apply (ψ : ConvDual G) :
    convCharacterBasis ψ = convCharacterVector ψ := by simp [convCharacterBasis]

theorem convCharacterBasis_repr (f : L2 G) (ψ : ConvDual G) :
    convCharacterBasis.repr f ψ = convScale G * ∑ t : G, (convCharUnits ψ t : ℂ) * f t := by
  rw [OrthonormalBasis.repr_apply_apply, convCharacterBasis_apply, PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have hc : (starRingEnd ℂ) (convScale G) = convScale G := by simp [convScale]
  have hψ : (starRingEnd ℂ) ((-ψ) (Additive.ofMul t)) = ψ (Additive.ofMul t) := by
    rw [← AddChar.inv_apply_eq_conj, AddChar.neg_apply', inv_inv]
  simp only [RCLike.inner_apply', convCharacterVector_apply, map_mul, hc, hψ, convCharUnits_apply]
  ring

/-- The normalized finite multiplicative convolution as a Hilbert-space operator. -/
def zeroConvolutionCLM (n : ℕ) (k : G → ℂ) : L2 G →L[ℂ] L2 G := by
  classical
  exact (Matrix.toEuclideanLin (fun s t => (n : ℂ)⁻¹ * k (s / t))).toContinuousLinearMap

theorem zeroConvolutionCLM_apply (n : ℕ) (k : G → ℂ) (f : L2 G) (s : G) :
    zeroConvolutionCLM n k f s = zeroConvolution n k f s := by
  classical
  change (∑ t : G, ((n : ℂ)⁻¹ * k (s / t)) * f t) = _
  simp [zeroConvolution, Finset.mul_sum, mul_assoc]

def zeroConvolutionEigenvalue (n : ℕ) (k : G → ℂ) (ψ : ConvDual G) : ℂ :=
  (n : ℂ)⁻¹ * ∑ r, (convCharUnits ψ r : ℂ) * k r

theorem zeroConvolutionCLM_basis (n : ℕ) (k : G → ℂ) (ψ : ConvDual G) :
    zeroConvolutionCLM n k (convCharacterBasis ψ) =
      zeroConvolutionEigenvalue n k ψ • convCharacterBasis ψ := by
  apply PiLp.ext
  intro s
  rw [zeroConvolutionCLM_apply]
  simp only [convCharacterBasis_apply, convCharacterVector_apply, PiLp.smul_apply, smul_eq_mul]
  have hc (t : G) : ((convCharUnits ψ t)⁻¹ : ℂˣ) = (-ψ) (Additive.ofMul t) := by
    rw [Units.val_inv_eq_inv_val, convCharUnits_apply, AddChar.neg_apply']
  simp_rw [← hc]
  have hx : zeroConvolution n k (fun t : G => convScale G * ((convCharUnits ψ t)⁻¹ : ℂˣ)) s =
      convScale G * zeroConvolution n k (fun t : G => ((convCharUnits ψ t)⁻¹ : ℂˣ)) s := by
    simp only [zeroConvolution, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring
  change zeroConvolution n k (fun t : G => convScale G * ((convCharUnits ψ t)⁻¹ : ℂˣ)) s = _
  rw [hx, zeroConvolution_character]
  unfold zeroConvolutionEigenvalue
  ring

theorem zeroConvolutionCLM_repr (n : ℕ) (k : G → ℂ) (f : L2 G) (ψ : ConvDual G) :
    convCharacterBasis.repr (zeroConvolutionCLM n k f) ψ =
      zeroConvolutionEigenvalue n k ψ * convCharacterBasis.repr f ψ := by
  classical
  let B := convCharacterBasis (G := G)
  let T := zeroConvolutionCLM n k
  change B.repr (T f) ψ = _
  nth_rw 1 [← B.sum_repr f]
  simp only [map_sum, map_smul, zeroConvolutionCLM_basis, B, T, PiLp.smul_apply, smul_eq_mul,
    OrthonormalBasis.repr_self, WithLp.ofLp_sum, Finset.sum_apply, PiLp.single_apply]
  simp [mul_comm]

theorem convCharacterBasis_repr_eq_zero_of_even (f : L2 G) (ε : G) (ψ : ConvDual G)
    (he : ∀ s, f (ε * s) = f s) (hψ : convCharUnits ψ ε ≠ 1) :
    convCharacterBasis.repr f ψ = 0 := by
  rw [convCharacterBasis_repr]
  let S := ∑ t : G, (convCharUnits ψ t : ℂ) * f t
  have hS : S = (convCharUnits ψ ε : ℂ) * S := by
    calc
      S = ∑ t : G, (convCharUnits ψ (ε * t) : ℂ) * f (ε * t) :=
        (Equiv.sum_comp (Equiv.mulLeft ε) (fun t => (convCharUnits ψ t : ℂ) * f t)).symm
      _ = _ := by
        simp only [map_mul, Units.val_mul, he, mul_assoc, ← Finset.mul_sum, S]
  have hn : (convCharUnits ψ ε : ℂ) ≠ 1 := by
    intro h
    apply hψ
    exact Units.ext h
  have hz : S = 0 := by
    have h := sub_eq_zero.mpr hS
    rw [← one_sub_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hn.symm)
  rw [show (∑ t : G, (convCharUnits ψ t : ℂ) * f t) = S by rfl, hz, mul_zero]

theorem evenConvolution_norm_le (n : ℕ) (k : G → ℂ) (ε : G) (β : ℝ)
    (hβ : 0 ≤ β) (hSpectrum : ∀ ψ : ConvDual G, convCharUnits ψ ε = 1 →
      ‖zeroConvolutionEigenvalue n k ψ‖ ≤ β)
    (f : L2 G) (he : ∀ s, f (ε * s) = f s) :
    ‖zeroConvolutionCLM n k f‖ ≤ β * ‖f‖ := by
  let B := convCharacterBasis (G := G)
  let T := zeroConvolutionCLM n k
  have hsq : ‖T f‖ ^ 2 ≤ (β * ‖f‖) ^ 2 := by
    calc
      _ = ∑ ψ, ‖B.repr (T f) ψ‖ ^ 2 := by rw [← B.repr.norm_map (T f), PiLp.norm_sq_eq_of_L2]
      _ ≤ ∑ ψ, β ^ 2 * ‖B.repr f ψ‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro ψ _
        change ‖convCharacterBasis.repr (zeroConvolutionCLM n k f) ψ‖ ^ 2 ≤ _
        rw [zeroConvolutionCLM_repr]
        by_cases hψ : convCharUnits ψ ε = 1
        · rw [norm_mul, mul_pow]
          gcongr
          exact hSpectrum ψ hψ
        · rw [convCharacterBasis_repr_eq_zero_of_even f ε ψ he hψ]
          simp
      _ = _ := by rw [← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2, B.repr.norm_map, mul_pow]
  have hn : 0 ≤ β * ‖f‖ := mul_nonneg hβ (norm_nonneg _)
  nlinarith [norm_nonneg (T f)]

end MulFourier

section PrimeConv

variable (p : ℕ) [Fact p.Prime]

def zeroUnitKernel (ν : LowUnit p) (r : LowUnit p) : ℂ :=
  ZMod.stdAddChar (-(ν : ZMod p) * ((r : ZMod p) + ((r⁻¹ : LowUnit p) : ZMod p)))

theorem zeroUnitConvolution_Katz (ν : LowUnit p) (ho : Odd p)
    (hk : KatzEvenKloostermanBound) (f : L2 (LowUnit p))
    (he : ∀ r : LowUnit p, f ((-1) * r) = f r) :
    ‖zeroConvolutionCLM p (zeroUnitKernel p ν) f‖ ≤ (2 / Real.sqrt p) * ‖f‖ := by
  apply evenConvolution_norm_le p _ (-1 : LowUnit p) _ (by positivity) ?_ f he
  intro ψ hψ
  have hK := evenKloosterman_bound_of_Katz hk p Fact.out ho ν (convCharUnits ψ) hψ
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  change ‖(p : ℂ)⁻¹ * evenKloosterman p ν (convCharUnits ψ)‖ ≤ 2 / Real.sqrt p
  rw [norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
  apply (div_le_div_of_nonneg_right hK hp.le).trans
  have hs := Real.sq_sqrt hp.le
  have hsp := Real.sqrt_pos.2 hp
  rw [div_le_div_iff₀ hp hsp]
  nlinarith

theorem zeroUnitConvolution_trivial (ν : LowUnit p) (f : L2 (LowUnit p))
    (he : ∀ r : LowUnit p, f ((-1) * r) = f r) :
    ‖zeroConvolutionCLM p (zeroUnitKernel p ν) f‖ ≤ ‖f‖ := by
  rw [← one_mul ‖f‖]
  apply evenConvolution_norm_le p _ (-1 : LowUnit p) 1 zero_le_one ?_ f he
  intro ψ _
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  rw [zeroConvolutionEigenvalue, norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
  apply (div_le_iff₀ hp).mpr
  rw [one_mul]
  calc
    _ ≤ ∑ r : LowUnit p, ‖(convCharUnits ψ r : ℂ) * zeroUnitKernel p ν r‖ := norm_sum_le _ _
    _ = (Fintype.card (LowUnit p) : ℝ) := by
      have h (r : LowUnit p) : ‖(convCharUnits ψ r : ℂ) * zeroUnitKernel p ν r‖ = 1 := by
        rw [norm_mul, convCharUnits_apply, AddChar.norm_apply, zeroUnitKernel, ZMod.stdAddChar_apply,
          Circle.norm_coe, one_mul]
      simp_rw [h]
      simp
    _ ≤ (p : ℝ) := by exact_mod_cast (ZMod.card_units p ▸ Nat.sub_le p 1)

end PrimeConv

end
end FareyGoldbach.ModP2Seesaw

namespace FareyGoldbach.ModP2Seesaw

open scoped BigOperators
noncomputable section

section ActualLowKernel

variable (p : ℕ) [Fact p.Prime]
local notation "G" => LowUnit p
local notation "k" => ZMod p
local notation "e" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)

def lowRootKernel (ν : G) (a c : G) : ℂ :=
  ∑ r : G, if (r : k) ^ 2 = (a : k) * (c : k) then
    e (-(ν : k) * ((a : k) + (c : k)) / (r : k)) else 0

def lowRootCLM (ν : G) : L2 G →L[ℂ] L2 G := by
  classical
  exact (Matrix.toEuclideanLin (fun a c => (p : ℂ)⁻¹ * lowRootKernel p ν a c)).toContinuousLinearMap

theorem lowRootCLM_apply (ν : G) (f : L2 G) (a : G) :
    lowRootCLM p ν f a = (p : ℂ)⁻¹ * ∑ c : G, lowRootKernel p ν a c * f c := by
  classical
  change (∑ c : G, ((p : ℂ)⁻¹ * lowRootKernel p ν a c) * f c) = _
  simp [Finset.mul_sum, mul_assoc]

theorem lowRoot_unique_col (r a c : G) :
    (r : k) ^ 2 = (a : k) * (c : k) ↔ c = r ^ 2 / a := by
  change ((r ^ 2 : G) : k) = ((a * c : G) : k) ↔ c = r ^ 2 / a
  rw [Units.val_inj, eq_div_iff_mul_eq'']
  exact eq_comm

theorem lowRootCLM_apply_single_root_sum (ν : G) (f : L2 G) (a : G) :
    lowRootCLM p ν f a = (p : ℂ)⁻¹ * ∑ r : G,
      e (-(ν : k) * ((a : k) + ((r ^ 2 / a : G) : k)) / (r : k)) * f (r ^ 2 / a) := by
  classical
  rw [lowRootCLM_apply]
  congr 1
  simp only [lowRootKernel, Finset.sum_mul, ite_mul, zero_mul, lowRoot_unique_col]
  rw [Finset.sum_comm]
  simp

def squareFibrePull (a₀ : G) (f : L2 G) : L2 G := WithLp.toLp 2 (fun s => f (a₀ * s ^ 2))

@[simp] theorem squareFibrePull_apply (a₀ : G) (f : L2 G) (s : G) :
    squareFibrePull p a₀ f s = f (a₀ * s ^ 2) := rfl

theorem squareFibrePull_even (a₀ : G) (f : L2 G) (s : G) :
    squareFibrePull p a₀ f ((-1) * s) = squareFibrePull p a₀ f s := by
  have hs : ((-1 : G) * s) ^ 2 = s ^ 2 := by
    apply Units.ext
    simp
  simp only [squareFibrePull_apply, hs]

omit [Fact p.Prime] in
private theorem rootOrbit_col (a₀ s t : G) : (a₀ * s * t) ^ 2 / (a₀ * s ^ 2) = a₀ * t ^ 2 := by
  apply (div_eq_iff_eq_mul').mpr
  simp [pow_two, mul_comm, mul_left_comm]

private theorem rootOrbit_phase (ν a₀ s t : G) :
    -(ν : k) * (((a₀ * s ^ 2 : G) : k) + ((a₀ * t ^ 2 : G) : k)) /
        ((a₀ * s * t : G) : k) =
      -(ν : k) * (((s / t : G) : k) + (((s / t)⁻¹ : G) : k)) := by
  simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val, inv_div]
  field_simp [a₀.ne_zero, s.ne_zero, t.ne_zero]

theorem lowRootCLM_squareFibrePull (ν a₀ : G) (f : L2 G) :
    squareFibrePull p a₀ (lowRootCLM p ν f) =
      zeroConvolutionCLM p (zeroUnitKernel p ν) (squareFibrePull p a₀ f) := by
  apply PiLp.ext
  intro s
  rw [squareFibrePull_apply, lowRootCLM_apply_single_root_sum, zeroConvolutionCLM_apply]
  unfold zeroConvolution
  let g : G → ℂ := fun r =>
    e (-(ν : k) * (((a₀ * s ^ 2 : G) : k) + ((r ^ 2 / (a₀ * s ^ 2) : G) : k)) / (r : k)) *
      f (r ^ 2 / (a₀ * s ^ 2))
  have hsum : (∑ r : G, g r) =
      ∑ t : G, zeroUnitKernel p ν (s / t) * squareFibrePull p a₀ f t := by
    refine (Equiv.sum_comp (Equiv.mulLeft (a₀ * s)) g).symm.trans ?_
    apply Finset.sum_congr rfl
    intro t _
    change g (a₀ * s * t) = _
    have hcol := rootOrbit_col p a₀ s t
    have hphase := rootOrbit_phase p ν a₀ s t
    simp only [g, hcol, hphase, squareFibrePull_apply, zeroUnitKernel]
  exact congrArg (((p : ℂ)⁻¹) * ·) hsum

theorem squareFibrePull_sum_norm_sq (f : L2 G) :
    (∑ a₀ : G, ‖squareFibrePull p a₀ f‖ ^ 2) = (Fintype.card G : ℝ) * ‖f‖ ^ 2 := by
  simp_rw [PiLp.norm_sq_eq_of_L2, squareFibrePull_apply]
  rw [Finset.sum_comm]
  have h (s : G) : (∑ a₀ : G, ‖f (a₀ * s ^ 2)‖ ^ 2) = ∑ a₀ : G, ‖f a₀‖ ^ 2 :=
    Equiv.sum_comp (Equiv.mulRight (s ^ 2)) (fun a₀ => ‖f a₀‖ ^ 2)
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem lowRootCLM_norm_le_of_even (ν : G) (β : ℝ) (hβ : 0 ≤ β)
    (he : ∀ f : L2 G, (∀ s : G, f ((-1) * s) = f s) →
      ‖zeroConvolutionCLM p (zeroUnitKernel p ν) f‖ ≤ β * ‖f‖) :
    ‖lowRootCLM p ν‖ ≤ β := by
  apply ContinuousLinearMap.opNorm_le_bound _ hβ
  intro f
  have hs (a₀ : G) : ‖squareFibrePull p a₀ (lowRootCLM p ν f)‖ ^ 2 ≤
      β ^ 2 * ‖squareFibrePull p a₀ f‖ ^ 2 := by
    rw [lowRootCLM_squareFibrePull p ν a₀, ← mul_pow]
    have h := he (squareFibrePull p a₀ f) (squareFibrePull_even p a₀ f)
    gcongr
  have hm : (∑ a₀ : G, ‖squareFibrePull p a₀ (lowRootCLM p ν f)‖ ^ 2) ≤
      ∑ a₀ : G, β ^ 2 * ‖squareFibrePull p a₀ f‖ ^ 2 := Finset.sum_le_sum (fun a₀ _ => hs a₀)
  rw [← Finset.mul_sum, squareFibrePull_sum_norm_sq, squareFibrePull_sum_norm_sq] at hm
  have hcard : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsq : ‖lowRootCLM p ν f‖ ^ 2 ≤ (β * ‖f‖) ^ 2 := by
    apply (mul_le_mul_iff_left₀ hcard).mp
    convert hm using 1 <;> ring
  nlinarith [norm_nonneg (lowRootCLM p ν f), mul_nonneg hβ (norm_nonneg f)]

theorem lowRootCLM_norm_le_of_Katz (ν : G) (ho : Odd p) (hk : KatzEvenKloostermanBound) :
    ‖lowRootCLM p ν‖ ≤ 2 / Real.sqrt p :=
  lowRootCLM_norm_le_of_even p ν _ (by positivity) (zeroUnitConvolution_Katz p ν ho hk)

theorem lowRootCLM_norm_le_trivial (ν : G) : ‖lowRootCLM p ν‖ ≤ 1 :=
  lowRootCLM_norm_le_of_even p ν 1 zero_le_one (fun f he => by
    simpa only [one_mul] using zeroUnitConvolution_trivial p ν f he)

end ActualLowKernel
end
end FareyGoldbach.ModP2Seesaw

namespace FareyGoldbach.ModP2Seesaw

open scoped BigOperators InnerProductSpace
noncomputable section

section Identification
variable (p : ℕ) [Fact p.Prime]
local notation "k" => ZMod p

/-- The two off-diagonal digit blocks vanish for the concrete compression. -/
theorem concrete_T_split (hp2 : p ≠ 2) (ν : LowUnit p) :
    T p ν = T_hi p ν + T_0 p ν := by
  apply concrete_T_split_of_mixed p ν
  intro a c α γ h
  rw [digitConjugate_entry]
  exact rawConcreteDigitPair_mixed_eq_zero p hp2 ν a c α γ h

def concreteFour (hp2 : p ≠ 2) : LowUnit p :=
  Units.mk0 ((2 : k)^2) (pow_ne_zero _ (geom_two_ne_zero p hp2))

def concreteNegFour (hp2 : p ≠ 2) : LowUnit p :=
  Units.mk0 (-((2 : k)^2)) (neg_ne_zero.mpr (pow_ne_zero _ (geom_two_ne_zero p hp2)))

/-- The map from each high-frequency output row to its unique input column. -/
def concreteHighPermutation (hp2 : p ≠ 2) : HighIndex p ≃ HighIndex p :=
  sameSignPermutation (concreteFour p hp2) (concreteNegFour p hp2)

def concreteHighRoot (hp2 : p ≠ 2) (i : HighIndex p) : LowUnit p :=
  Units.mk0 (-(i.1 : k) * (i.2 : k) / 2)
    (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr i.1.ne_zero) i.2.ne_zero) (geom_two_ne_zero p hp2))

/-- The unit phase of the critical same-sign lift in a high-frequency row. -/
def concreteHighPhase (hp2 : p ≠ 2) (ν : LowUnit p) (i : HighIndex p) : ℂ :=
  sameSignKernelPhase p hp2 ν i.1 (concreteHighPermutation p hp2 i).1 (concreteHighRoot p hp2 i)

/-- The exact unitary permutation and phases for the concrete high block. -/
def concreteHighUnitary (hp2 : p ≠ 2) (ν : LowUnit p) :
    L2 (HighIndex p) ≃ₗᵢ[ℂ] L2 (HighIndex p) :=
  unitaryMonomial (concreteHighPermutation p hp2) (concreteHighPhase p hp2 ν)
    (fun i => show ‖concreteHighPhase p hp2 ν i‖ = 1 from
      sameSignKernelPhase_norm p hp2 ν i.1 _ _)

private theorem concreteHighPermutation_eq_iff (hp2 : p ≠ 2) (i j : HighIndex p) :
    j = concreteHighPermutation p hp2 i ↔
      (j.1 : k) = (i.1 : k)*(i.2 : k)^2/(2 : k)^2 ∧ (j.2 : k) = -(2 : k)^2/(i.2 : k) := by
  rw [Prod.ext_iff]
  change (j.1 = i.1 * i.2 ^ 2 / concreteFour p hp2 ∧
      j.2 = concreteNegFour p hp2 / i.2) ↔ _
  rw [← Units.val_inj, ← Units.val_inj]
  simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val,
    concreteFour, concreteNegFour, Units.val_mk0]

/-- The concrete high block has exactly one coefficient of modulus p⁻¹ in each row and column. -/
theorem concrete_highDigitModel_eq_scaled_unitary (hp2 : p ≠ 2) (ν : LowUnit p) :
    highDigitModel p ν = (p : ℂ)⁻¹ • (concreteHighUnitary p hp2 ν).toLinearIsometry.toContinuousLinearMap := by
  classical
  apply digitCLM_ext_single
  intro j
  apply PiLp.ext
  intro i
  change (digitConjugate p ν
    (digitPush (highDigitIndex p) (EuclideanSpace.single j (1:ℂ)))) (highDigitIndex p i) =
    (p : ℂ)⁻¹ * (concreteHighPhase p hp2 ν i *
      (EuclideanSpace.single j (1:ℂ)) (concreteHighPermutation p hp2 i))
  rw [LinearIsometry.piLpExtendByZero_apply_single, digitConjugate_entry]
  change rawConcreteDigitPair p ν i.1 j.1 (i.2 : k) (j.2 : k) =
    (p : ℂ)⁻¹ * (concreteHighPhase p hp2 ν i *
      (EuclideanSpace.single j (1:ℂ)) (concreteHighPermutation p hp2 i))
  rw [rawConcreteDigitPair_high_high p hp2 ν i.1 j.1 i.2 j.2]
  by_cases h : j = concreteHighPermutation p hp2 i
  · rw [ite_eq_left ((concreteHighPermutation_eq_iff p hp2 i j).mp h)]
    subst j
    simp [concreteHighPhase, concreteHighRoot]
  · rw [ite_eq_right (fun hmatch => h ((concreteHighPermutation_eq_iff p hp2 i j).mpr hmatch))]
    simp [Ne.symm h]

set_option maxHeartbeats 1500000 in
/-- The zero-frequency extraction of the concrete compression is the root kernel. -/
theorem concrete_zeroDigitModel_eq_lowRoot (hp2 : p ≠ 2) (ν : LowUnit p) :
    zeroDigitModel p ν = lowRootCLM p ν := by
  classical
  apply digitCLM_ext_single
  intro c
  apply PiLp.ext
  intro a
  change (digitConjugate p ν
    (digitPush (zeroDigitIndex p) (EuclideanSpace.single c (1:ℂ)))) (zeroDigitIndex p a) =
    lowRootCLM p ν (EuclideanSpace.single c (1:ℂ)) a
  rw [LinearIsometry.piLpExtendByZero_apply_single, digitConjugate_entry]
  change rawConcreteDigitPair p ν a c 0 0 = _
  have hentry : lowRootCLM p ν (EuclideanSpace.single c (1:ℂ)) a =
      (p : ℂ)⁻¹ * lowRootKernel p ν a c := by
    rw [lowRootCLM_apply]
    apply congrArg (((p : ℂ)⁻¹) * ·)
    rw [Finset.sum_eq_single c]
    · simp
    · intro d _ hdc
      simp [hdc]
    · simp
  rw [hentry, rawConcreteDigitPair_zero_zero p hp2 ν a c]
  unfold lowRootKernel
  apply congrArg (((p : ℂ)⁻¹) * ·)
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : (x : k)^2 = (a : k) * (c : k)
  · rw [ite_eq_left hx, ite_eq_left hx]
    simp only [oppositeSignKernelPhase, neg_mul, neg_div]
  · rw [ite_eq_right hx, ite_eq_right hx]

/-- The singular-value statement on the (p−1)²-dimensional high block. -/
theorem concrete_T_hi_singular (hp2 : p ≠ 2) (ν : LowUnit p) :
    Fintype.card (HighIndex p) = (p-1)^2 ∧
      ∀ f : L2 (HighIndex p), ‖highDigitModel p ν f‖ = (p : ℝ)⁻¹ * ‖f‖ := by
  refine ⟨highDigitIndex_card p, ?_⟩
  intro f
  rw [concrete_highDigitModel_eq_scaled_unitary p hp2, smul_apply, norm_smul,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.norm_map, norm_inv, Complex.norm_natCast]

/-- The explicit inverse to the concrete high block. -/
def concreteHighInverse (hp2 : p ≠ 2) (ν : LowUnit p) :
    L2 (HighIndex p) →L[ℂ] L2 (HighIndex p) :=
  (p : ℂ) • (concreteHighUnitary p hp2 ν).symm.toLinearIsometry.toContinuousLinearMap

/-- Both inverse identities and the exact inverse singular value. -/
theorem concrete_T_hi_inverse_singular (hp2 : p ≠ 2) (ν : LowUnit p) :
    (concreteHighInverse p hp2 ν).comp (highDigitModel p ν) = ContinuousLinearMap.id ℂ _ ∧
    (highDigitModel p ν).comp (concreteHighInverse p hp2 ν) = ContinuousLinearMap.id ℂ _ ∧
    ∀ f : L2 (HighIndex p), ‖concreteHighInverse p hp2 ν f‖ = (p : ℝ) * ‖f‖ := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [concrete_highDigitModel_eq_scaled_unitary p hp2]
  refine ⟨?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro f
    change (p : ℂ) • (concreteHighUnitary p hp2 ν).symm
      ((p : ℂ)⁻¹ • concreteHighUnitary p hp2 ν f) = f
    rw [map_smul, smul_smul, mul_inv_cancel₀ hp, one_smul, LinearIsometryEquiv.symm_apply_apply]
  · apply ContinuousLinearMap.ext
    intro f
    change (p : ℂ)⁻¹ • concreteHighUnitary p hp2 ν
      ((p : ℂ) • (concreteHighUnitary p hp2 ν).symm f) = f
    rw [map_smul, smul_smul, inv_mul_cancel₀ hp, one_smul, LinearIsometryEquiv.apply_symm_apply]
  · intro f
    change ‖(p : ℂ) • (concreteHighUnitary p hp2 ν).symm f‖ = _
    rw [norm_smul, LinearIsometryEquiv.norm_map, Complex.norm_natCast]

theorem concrete_T_hi_norm_le (hp2 : p ≠ 2) (ν : LowUnit p) :
    ‖T_hi p ν‖ ≤ 1 / (p : ℝ) := by
  refine (concrete_Thi_norm_le_model p ν).trans
    ((highDigitModel p ν).opNorm_le_bound (by positivity) (fun f => ?_))
  rw [(concrete_T_hi_singular p hp2 ν).2, one_div]

theorem concrete_T_0_norm_le_of_Katz (ho : Odd p) (ν : LowUnit p)
    (hk : KatzEvenKloostermanBound) : ‖T_0 p ν‖ ≤ 2 / Real.sqrt p := by
  have hp2 : p ≠ 2 := by intro h; subst p; exact (by decide : ¬Odd 2) ho
  exact (concrete_T0_norm_le_model p ν).trans
    (by rw [concrete_zeroDigitModel_eq_lowRoot p hp2]; exact lowRootCLM_norm_le_of_Katz p ν ho hk)

theorem concrete_T_0_norm_le_trivial (hp2 : p ≠ 2) (ν : LowUnit p) : ‖T_0 p ν‖ ≤ 1 := by
  exact (concrete_T0_norm_le_model p ν).trans
    (by rw [concrete_zeroDigitModel_eq_lowRoot p hp2]; exact lowRootCLM_norm_le_trivial p ν)

end Identification
end
end FareyGoldbach.ModP2Seesaw

namespace FareyGoldbach.ModP2Seesaw

open scoped BigOperators InnerProductSpace
noncomputable section
section OddPairing

variable (p : ℕ) [Fact p.Prime]

/-- On a support with at most one lift in each fibre, the compressed zero mode is (1/p) times identity. -/
theorem Pi_0_inner_singleLift (I : Finset (UnitP2 p))
    (hI : ∀ b, (slotSupportFibre p I b).card ≤ 1)
    (v a : L2 (UnitP2 p))
    (hv : ∀ M : UnitP2 p, M ∉ I → v M = 0)
    (ha : ∀ M : UnitP2 p, M ∉ I → a M = 0) :
    ⟪v, Pi_0 p a⟫_ℂ = (p : ℂ)⁻¹ * ⟪v, a⟫_ℂ := by
  classical
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro M _
  by_cases hM : M ∈ I
  · obtain ⟨⟨b,u⟩, rfl⟩ := (geomUnitDigits p).surjective M
    have hMu : geomUnitLiftDigit p b u ∈ I := hM
    have hu : u ∈ slotSupportFibre p I b := by simp [slotSupportFibre, hMu]
    have hsum : (∑ w : ZMod p, a (geomUnitLiftDigit p b w)) = a (geomUnitLiftDigit p b u) := by
      apply Finset.sum_eq_single u
      · intro w _ hw
        apply ha
        intro hwin
        have hws : w ∈ slotSupportFibre p I b := by simp [slotSupportFibre, hwin]
        exact hw (Finset.card_le_one.mp (hI b) w hws u hu)
      · simp
    change ⟪v (geomUnitLiftDigit p b u), Pi_0 p a (geomUnitLiftDigit p b u)⟫_ℂ =
      (p : ℂ)⁻¹ * ⟪v (geomUnitLiftDigit p b u), a (geomUnitLiftDigit p b u)⟫_ℂ
    simp only [Pi_0_digit_apply, hsum, RCLike.inner_apply']
    ring
  · simp [hv M hM]

/-- The high-frequency pairing retains exactly (1-1/p) of the weighted odd-support pairing. -/
theorem Pi_hi_odd_support_inner (hp : Odd p) (v a : L2 (UnitP2 p))
    (hv : ∀ M : UnitP2 p, M ∉ oddShortUnitSlots p → v M = 0)
    (ha : ∀ M : UnitP2 p, M ∉ oddShortUnitSlots p → a M = 0) :
    ⟪Pi_hi p v, Pi_hi p a⟫_ℂ = (1 - (p : ℂ)⁻¹) * ⟪v,a⟫_ℂ := by
  have hinner := Pi_0_inner_singleLift p (oddShortUnitSlots p)
    (oddShortUnitSlots_fibre_card_le p hp) v a hv ha
  have hself (x y : L2 (UnitP2 p)) : ⟪Pi_0 p x,y⟫_ℂ = ⟪x,Pi_0 p y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, concrete_Pi_0_adjoint]
  have hidem (x : L2 (UnitP2 p)) : Pi_0 p (Pi_0 p x) = Pi_0 p x :=
    congrArg (fun A : L2 (UnitP2 p) →L[ℂ] L2 (UnitP2 p) => A x) (concrete_Pi_0_idempotent p)
  have hdouble : ⟪Pi_0 p v,Pi_0 p a⟫_ℂ = ⟪v,Pi_0 p a⟫_ℂ := by rw [hself, hidem]
  change ⟪v - Pi_0 p v, a - Pi_0 p a⟫_ℂ = _
  simp only [inner_sub_left, inner_sub_right, hdouble, hself v a, hinner]
  ring

/-- The same pairing on the actual coordinate-projected odd-slot vectors. -/
theorem Pi_hi_odd_projected_inner (hp : Odd p) (v a : L2 (UnitP2 p)) :
    let Pv := slotSupportProjection p (oddShortUnitSlots p) v
    let Pa := slotSupportProjection p (oddShortUnitSlots p) a
    ⟪Pi_hi p Pv, Pi_hi p Pa⟫_ℂ = (1 - (p : ℂ)⁻¹) * ⟪Pv,Pa⟫_ℂ := by
  refine Pi_hi_odd_support_inner p hp _ _ ?_ ?_
  · intro M h
    simp only [slotSupportProjection, coordinateMask_apply, h, ite_false]
  · intro M h
    simp only [slotSupportProjection, coordinateMask_apply, h, ite_false]

end OddPairing
end
end FareyGoldbach.ModP2Seesaw

namespace FareyGoldbach.ModP2Seesaw

open scoped BigOperators InnerProductSpace
noncomputable section

section OddReconstruction
variable (p : ℕ) [Fact p.Prime]

/-- Read the nonzero Fourier coordinates of a slot vector. -/
def highDigitCoordinates (f : L2 (UnitP2 p)) : L2 (HighIndex p) :=
  digitPull (highDigitIndex p) (unitDigitFourier p f)

/-- The nonzero coordinates preserve the pairing of the projected slot vectors. -/
theorem highDigitCoordinates_inner (v a : L2 (UnitP2 p)) :
    ⟪highDigitCoordinates p v, highDigitCoordinates p a⟫_ℂ =
      ⟪Pi_hi p v, Pi_hi p a⟫_ℂ := by
  rw [← (unitDigitFourier p).inner_map_map, unitDigitFourier_Pihi, unitDigitFourier_Pihi,
    digitHighMask_as_push, digitHighMask_as_push, (digitPush (highDigitIndex p)).inner_map_map]
  rfl

/-- Equation (16) with the actual high block and actual same-sign permutation. -/
theorem concrete_highInversion_exact (ho : Odd p) (hp2 : p ≠ 2) (ν : LowUnit p)
    (v a : L2 (UnitP2 p))
    (hv : ∀ M : UnitP2 p, M ∉ oddShortUnitSlots p → v M = 0)
    (ha : ∀ M : UnitP2 p, M ∉ oddShortUnitSlots p → a M = 0) :
    ⟪v,a⟫_ℂ = ((p : ℂ) / (1 - (p : ℂ)⁻¹)) *
      ⟪concreteHighUnitary p hp2 ν (highDigitCoordinates p v),
        highDigitModel p ν (highDigitCoordinates p a)⟫_ℂ := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : 1 - (p : ℂ)⁻¹ ≠ 0 := by
    intro h
    have h' : (p : ℂ)⁻¹ = 1 := (sub_eq_zero.mp h).symm
    have hc : (p : ℂ) = 1 := by simpa only [inv_inv, inv_one] using congrArg Inv.inv h'
    exact (Fact.out : p.Prime).ne_one (by exact_mod_cast hc)
  rw [concrete_highDigitModel_eq_scaled_unitary p hp2]
  change ⟪v,a⟫_ℂ = ((p : ℂ) / (1 - (p : ℂ)⁻¹)) *
    ⟪concreteHighUnitary p hp2 ν (highDigitCoordinates p v),
      (p : ℂ)⁻¹ • concreteHighUnitary p hp2 ν (highDigitCoordinates p a)⟫_ℂ
  rw [inner_smul_right, (concreteHighUnitary p hp2 ν).inner_map_map,
    highDigitCoordinates_inner, Pi_hi_odd_support_inner p ho v a hv ha]
  set d : ℂ := 1 - (p : ℂ)⁻¹
  have hc : ((p : ℂ) / d) * (p : ℂ)⁻¹ * d = 1 := by
    calc
      _ = ((p : ℂ) * (p : ℂ)⁻¹) * (d⁻¹ * d) := by simp only [div_eq_mul_inv]; ring
      _ = 1 := by rw [mul_inv_cancel₀ hp, inv_mul_cancel₀ hp1, one_mul]
  symm
  calc
    _ = (((p : ℂ) / d) * (p : ℂ)⁻¹ * d) * ⟪v,a⟫_ℂ := by ring
    _ = _ := by rw [hc, one_mul]

end OddReconstruction
end
end FareyGoldbach.ModP2Seesaw

namespace FareyGoldbach.ModP2Seesaw

open scoped InnerProductSpace
noncomputable section

section HighIntertwining
variable (p : ℕ) [Fact p.Prime]

theorem concrete_Pi_hi_idempotent_apply (f : L2 (UnitP2 p)) :
    Pi_hi p (Pi_hi p f) = Pi_hi p f := by
  have h₀ (x : L2 (UnitP2 p)) : Pi_0 p (Pi_0 p x) = Pi_0 p x :=
    DFunLike.congr_fun (concrete_Pi_0_idempotent p) x
  change (f - Pi_0 p f) - Pi_0 p (f - Pi_0 p f) = f - Pi_0 p f
  rw [map_sub, h₀, sub_self, sub_zero]

theorem concrete_Pi_0_Pi_hi_apply (f : L2 (UnitP2 p)) :
    Pi_0 p (Pi_hi p f) = 0 := by
  change Pi_0 p (f - Pi_0 p f) = 0
  rw [map_sub, show Pi_0 p (Pi_0 p f) = Pi_0 p f from
    DFunLike.congr_fun (concrete_Pi_0_idempotent p) f, sub_self]

/-- Restricting the concrete compression to high-frequency input selects its high block. -/
theorem concrete_T_comp_Pi_hi (hp2 : p ≠ 2) (ν : LowUnit p) :
    (T p ν).comp (Pi_hi p) = T_hi p ν := by
  apply ContinuousLinearMap.ext
  intro f
  calc
    T p ν (Pi_hi p f) = (T_hi p ν + T_0 p ν) (Pi_hi p f) :=
      DFunLike.congr_fun (concrete_T_split p hp2 ν) _
    _ = T_hi p ν f := by
      change Pi_hi p (T p ν (Pi_hi p (Pi_hi p f))) +
        Pi_0 p (T p ν (Pi_0 p (Pi_hi p f))) = Pi_hi p (T p ν (Pi_hi p f))
      rw [concrete_Pi_hi_idempotent_apply, concrete_Pi_0_Pi_hi_apply, map_zero, map_zero, add_zero]

end HighIntertwining
end
end FareyGoldbach.ModP2Seesaw

namespace FareyGoldbach.ModP2Seesaw

open scoped InnerProductSpace
noncomputable section

section ConcreteCompression
variable (p : ℕ) [Fact p.Prime]

private theorem odd_ne_two (ho : Odd p) : p ≠ 2 := by
  intro h
  subst p
  exact (by decide : ¬ Odd 2) ho

/-- The two-sided short-support bound for the actual compression C* F C. -/
theorem concrete_shortCompression_bound (ho : Odd p) (ν : LowUnit p)
    (hk : KatzEvenKloostermanBound) (I₁ I₂ : Finset (UnitP2 p)) (L₁ L₂ : ℕ)
    (hI₁ : ∀ a, (slotSupportFibre p I₁ a).card ≤ L₁)
    (hI₂ : ∀ a, (slotSupportFibre p I₂ a).card ≤ L₂) :
    ‖(slotSupportProjection p I₂).comp ((T p ν).comp (slotSupportProjection p I₁))‖ ≤
      1 / (p : ℝ) + 2 * Real.sqrt ((L₁ : ℝ) * (L₂ : ℝ)) / ((p : ℝ) * Real.sqrt p) := by
  have hp2 := odd_ne_two p ho
  rw [concrete_T_split p hp2]
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  exact modP2_shortCompression_bound (T_hi p ν) (T_0 p ν) (Pi_0 p)
    (slotSupportProjection p I₁) (slotSupportProjection p I₂) p L₁ L₂ hp
    (by positivity) (by positivity) (concrete_T_hi_norm_le p hp2 ν)
    (concrete_T_0_norm_le_of_Katz p ho ν hk)
    (coordinateMask_norm_le _) (coordinateMask_norm_le _)
    (Pi_0_slotSupportProjection_norm_le p I₁ L₁ hI₁)
    (Pi_0_slotSupportProjection_norm_le p I₂ L₂ hI₂)
    (coordinateMask_adjoint _) (concrete_Pi_0_adjoint p) (concrete_T0_supported p ν)

def concreteFullShortCompression (ν : LowUnit p) : L2 (UnitP2 p) →L[ℂ] L2 (UnitP2 p) :=
  let P := slotSupportProjection p (shortUnitSlots p)
  P.comp ((T p ν).comp P)

def concreteOddShortCompression (ν : LowUnit p) : L2 (UnitP2 p) →L[ℂ] L2 (UnitP2 p) :=
  let P := slotSupportProjection p (oddShortUnitSlots p)
  P.comp ((T p ν).comp P)

theorem concrete_fullShortCompression_bound (ho : Odd p) (ν : LowUnit p)
    (hk : KatzEvenKloostermanBound) :
    ‖concreteFullShortCompression p ν‖ ≤ 1 / (p : ℝ) + 4 / ((p : ℝ) * Real.sqrt p) := by
  unfold concreteFullShortCompression
  convert concrete_shortCompression_bound p ho ν hk _ _ 2 2
    (shortUnitSlots_fibre_card_le p) (shortUnitSlots_fibre_card_le p) using 1
  norm_num

theorem concrete_oddShortCompression_bound (ho : Odd p) (ν : LowUnit p)
    (hk : KatzEvenKloostermanBound) :
    ‖concreteOddShortCompression p ν‖ ≤ 1 / (p : ℝ) + 2 / ((p : ℝ) * Real.sqrt p) := by
  unfold concreteOddShortCompression
  simpa using concrete_shortCompression_bound p ho ν hk _ _ 1 1
    (oddShortUnitSlots_fibre_card_le p ho) (oddShortUnitSlots_fibre_card_le p ho)

/-- The elementary full short-support compression bound uses no character-sum hypothesis. -/
theorem concrete_elementary_shortCompression_bound (ho : Odd p) (ν : LowUnit p) :
    ‖concreteFullShortCompression p ν‖ ≤ 3 / (p : ℝ) := by
  let P := slotSupportProjection p (shortUnitSlots p)
  change ‖P.comp ((T p ν).comp P)‖ ≤ _
  have hp2 := odd_ne_two p ho
  rw [concrete_T_split p hp2]
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  exact modP2_elementary_shortCompression_bound (T_hi p ν) (T_0 p ν)
    (Pi_0 p) P p hp (concrete_T_hi_norm_le p hp2 ν) (concrete_T_0_norm_le_trivial p hp2 ν)
    (coordinateMask_norm_le _)
    (Pi_0_slotSupportProjection_norm_le p (shortUnitSlots p) 2 (shortUnitSlots_fibre_card_le p))
    (coordinateMask_adjoint _) (concrete_Pi_0_adjoint p) (concrete_T0_supported p ν)

end ConcreteCompression
end
end FareyGoldbach.ModP2Seesaw

namespace FareyGoldbach.ModP2Seesaw

open scoped BigOperators InnerProductSpace
noncomputable section

section Restriction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Extension by zero from the subtype of selected unit slots. -/
def slotSubtypeInclude (I : Finset ι) : L2 (↥I) →ₗᵢ[ℂ] L2 ι :=
  LinearIsometry.piLpExtendByZero 2 ℂ ℂ (Function.Embedding.subtype (fun i => i ∈ I))

omit [DecidableEq ι] in
theorem slotSubtypeInclude_off (I : Finset ι) (f : L2 (↥I)) (i : ι) (hi : i ∉ I) :
    slotSubtypeInclude I f i = 0 := by
  change LinearIsometry.piLpExtendByZero 2 ℂ ℂ (Function.Embedding.subtype (fun j => j ∈ I)) f i = 0
  apply LinearIsometry.piLpExtendByZero_apply_eq_zero
  rintro ⟨j, rfl⟩
  exact hi j.2

theorem slotSubtypeInclude_mask (I : Finset ι) :
    (coordinateMask (fun z => z ∈ I)).comp (slotSubtypeInclude I).toContinuousLinearMap =
      (slotSubtypeInclude I).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro f
  apply PiLp.ext
  intro i
  rw [ContinuousLinearMap.comp_apply, coordinateMask_apply]
  by_cases hi : i ∈ I
  · simp [hi]
  · simp [hi, slotSubtypeInclude_off I f i hi]

/-- The honest restricted operator on the short-slot Hilbert space, not a padded matrix. -/
def restrictedSlotCompression (I : Finset ι) (T : L2 ι →L[ℂ] L2 ι) : L2 (↥I) →L[ℂ] L2 (↥I) :=
  let E := (slotSubtypeInclude I).toContinuousLinearMap
  E.adjoint.comp (T.comp E)

theorem restrictedSlotCompression_norm_le (I : Finset ι) (T : L2 ι →L[ℂ] L2 ι) :
    ‖restrictedSlotCompression I T‖ ≤
      ‖(coordinateMask (fun z => z ∈ I)).comp (T.comp (coordinateMask (fun z => z ∈ I)))‖ := by
  let E := (slotSubtypeInclude I).toContinuousLinearMap
  let P := coordinateMask (fun z => z ∈ I)
  let A := P.comp (T.comp P)
  have hPE : P.comp E = E := slotSubtypeInclude_mask I
  have hEP : E.adjoint.comp P = E.adjoint := by
    have h := congrArg (fun F : L2 (↥I) →L[ℂ] L2 ι => F.adjoint) hPE
    simpa only [ContinuousLinearMap.adjoint_comp, P, coordinateMask_adjoint] using h
  have hre : restrictedSlotCompression I T = E.adjoint.comp (A.comp E) := by
    apply ContinuousLinearMap.ext
    intro f
    have he := congrArg (fun F : L2 (↥I) →L[ℂ] L2 ι => F f) hPE
    have hp := congrArg (fun F : L2 ι →L[ℂ] L2 (↥I) => F (T (E f))) hEP
    simp only [ContinuousLinearMap.comp_apply] at he hp
    change E.adjoint (T (E f)) = E.adjoint (P (T (P (E f))))
    rw [he, hp]
  have hE : ‖E‖ ≤ 1 := (slotSubtypeInclude I).norm_toContinuousLinearMap_le
  rw [hre]
  calc
    _ ≤ ‖E.adjoint‖ * ‖A.comp E‖ := E.adjoint.opNorm_comp_le _
    _ ≤ 1 * (‖A‖ * 1) := by
      rw [LinearIsometryEquiv.norm_map]
      gcongr
      exact (A.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hE (norm_nonneg A))
    _ = _ := by simp [A, P]

end Restriction

section RestrictedOdd

variable (p : ℕ) [Fact p.Prime]

/-- The strictly two-sided odd compression on the odd short-slot subtype. -/
def oddShortRestricted (ν : LowUnit p) :
    L2 (↥(oddShortUnitSlots p)) →L[ℂ] L2 (↥(oddShortUnitSlots p)) :=
  restrictedSlotCompression (oddShortUnitSlots p) (T p ν)


/-- The Katz bound for the actual operator on the odd-slot subtype. -/
theorem concrete_oddShortRestricted_bound (ν : LowUnit p) (ho : Odd p)
    (hk : KatzEvenKloostermanBound) :
    ‖oddShortRestricted p ν‖ ≤ 1 / (p : ℝ) + 2 / ((p : ℝ) * Real.sqrt p) :=
  (restrictedSlotCompression_norm_le _ _).trans (concrete_oddShortCompression_bound p ho ν hk)

/-- The rank-defect obstruction (15) for the actual odd-slot compression. -/
theorem concrete_oddShort_inversionCost (ν : LowUnit p) (ho : Odd p)
    (hk : KatzEvenKloostermanBound)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
    (D E : V →L[ℂ] V) (L R : V →L[ℂ] L2 (↥(oddShortUnitSlots p))) (B : ℂ) (ε : ℝ)
    (hD : Module.finrank ℂ (LinearMap.range D.toLinearMap) < Module.finrank ℂ V)
    (hE : ‖E‖ ≤ ε)
    (hModel : ContinuousLinearMap.id ℂ V - D = B • L.adjoint.comp ((oddShortRestricted p ν).comp R) + E) :
    (1 - ε) / (1 / (p : ℝ) + 2 / ((p : ℝ) * Real.sqrt p)) ≤ ‖B‖ * ‖L‖ * ‖R‖ := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  exact oddSupport_inversionCost D E L R _ B ε p hp hD hE
    (concrete_oddShortRestricted_bound p ν ho hk) hModel

end RestrictedOdd
end
end FareyGoldbach.ModP2Seesaw

namespace FareyGoldbach.ModP2Seesaw

noncomputable section
open scoped BigOperators InnerProductSpace

section CellBessel

set_option maxHeartbeats 2500000

variable (p : ℕ) [Fact p.Prime]

local notation "A" => ModP2 p
local notation "X" => SeesawCell p

/-- Orthogonal shear `(x,y) ↦ (x,y+rJx)` on the four-coordinate cell. -/
def cellBesselShear (r : A) : X ≃ X where
  toFun z := (z.1, (z.2.1 + r * z.1.2, z.2.2 - r * z.1.1))
  invFun z := (z.1, (z.2.1 - r * z.1.2, z.2.2 + r * z.1.1))
  left_inv z := by rcases z with ⟨⟨x₁,x₂⟩,⟨y₁,y₂⟩⟩; simp
  right_inv z := by rcases z with ⟨⟨x₁,x₂⟩,⟨y₁,y₂⟩⟩; simp

omit [Fact p.Prime] in
theorem cellBesselShear_zero (z : X) : cellBesselShear p 0 z = z := by
  rcases z with ⟨⟨x₁,x₂⟩,⟨y₁,y₂⟩⟩
  simp [cellBesselShear]

omit [Fact p.Prime] in
theorem cellBesselShear_add (r s : A) (z : X) :
    cellBesselShear p r (cellBesselShear p s z) = cellBesselShear p (r + s) z := by
  rcases z with ⟨⟨x₁,x₂⟩,⟨y₁,y₂⟩⟩
  change ((x₁,x₂),(y₁+s*x₂+r*x₂,y₂-s*x₁-r*x₁)) =
    ((x₁,x₂),(y₁+(r+s)*x₂,y₂-(r+s)*x₁))
  congr 2 <;> ring

omit [Fact p.Prime] in
theorem cellBesselShear_symm (r : A) : (cellBesselShear p r).symm = cellBesselShear p (-r) := by
  apply Equiv.ext
  intro z
  rcases z with ⟨⟨x₁,x₂⟩,⟨y₁,y₂⟩⟩
  change ((x₁,x₂),(y₁-r*x₂,y₂+r*x₁)) = ((x₁,x₂),(y₁+(-r)*x₂,y₂-(-r)*x₁))
  simp [sub_eq_add_neg]

/-- Counting-measure pullback by a permutation of the cell. -/
def cellBesselPullback (e : X ≃ X) : L2 X ≃ₗᵢ[ℂ] L2 X :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm

theorem cellBesselPullback_apply (e : X ≃ X) (f : L2 X) (z : X) :
    cellBesselPullback p e f z = f (e z) := rfl

private theorem cellBesselPullback_inner (e : X ≃ X) (f g : L2 X) :
    ⟪cellBesselPullback p e f, g⟫_ℂ = ⟪f, cellBesselPullback p e.symm g⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Fintype.sum_equiv e _ _ (fun z => ?_)
  rw [cellBesselPullback_apply, cellBesselPullback_apply, Equiv.symm_apply_apply]

/-- The character projector on the original Schrödinger cell. -/
def U_b (b : A) : L2 X →L[ℂ] L2 X :=
  (((p ^ 2 : ℕ) : ℂ))⁻¹ • ∑ r : A, ZMod.stdAddChar (-(b * r)) •
    (cellBesselPullback p (cellBesselShear p r)).toLinearIsometry.toContinuousLinearMap

theorem U_b_apply (b : A) (f : L2 X) (z : X) :
    U_b p b f z = (((p ^ 2 : ℕ) : ℂ))⁻¹ *
      ∑ r : A, ZMod.stdAddChar (-(b * r)) * f (cellBesselShear p r z) := by
  simp only [U_b, smul_apply, sum_apply,
    PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  rfl

theorem U_b_character (b r : A) (f : L2 X) (z : X) :
    U_b p b f (cellBesselShear p r z) = ZMod.stdAddChar (b * r) * U_b p b f z := by
  rw [U_b_apply, U_b_apply, mul_left_comm]
  apply congrArg (fun c : ℂ => (((p ^ 2 : ℕ) : ℂ))⁻¹ * c)
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight r : A ≃ A) _ _ (fun t => ?_)
  change ZMod.stdAddChar (-(b*t)) * f (cellBesselShear p t (cellBesselShear p r z)) =
    ZMod.stdAddChar (b*r) * (ZMod.stdAddChar (-(b*(t+r))) * f (cellBesselShear p (t+r) z))
  rw [cellBesselShear_add, ← mul_assoc, ← AddChar.map_add_eq_mul]
  rw [show b*r + -(b*(t+r)) = -(b*t) by ring]

private theorem cellBessel_q_ne : (((p ^ 2 : ℕ) : ℂ)) ≠ 0 := by
  exact_mod_cast pow_ne_zero 2 (Fact.out : Nat.Prime p).ne_zero

theorem U_b_comp (b c : A) : (U_b p b).comp (U_b p c) =
    if b = c then U_b p c else 0 := by
  classical
  apply ContinuousLinearMap.ext
  intro f
  apply PiLp.ext
  intro z
  by_cases h : b = c
  · subst c
    simp only [ite_true, ContinuousLinearMap.comp_apply]
    rw [U_b_apply]
    simp_rw [U_b_character, ← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel,
      AddChar.map_zero_eq_one, one_mul]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ (cellBessel_q_ne p)]
  · rw [ite_eq_right h]
    change U_b p b (U_b p c f) z = 0
    rw [U_b_apply]
    have key (r : A) : ZMod.stdAddChar (-(b*r)) * U_b p c f (cellBesselShear p r z) =
        ZMod.stdAddChar ((c-b)*r) * U_b p c f z := by
      rw [U_b_character, ← mul_assoc, ← AddChar.map_add_eq_mul]
      rw [show -(b*r)+c*r=(c-b)*r by ring]
    simp_rw [key]
    rw [← Finset.sum_mul, bessel_sum_addChar, ite_eq_right (sub_ne_zero.mpr (Ne.symm h)), zero_mul,
      mul_zero]

theorem U_b_adjoint (b : A) : (U_b p b).adjoint = U_b p b := by
  classical
  let qinv : ℂ := (((p ^ 2 : ℕ) : ℂ))⁻¹
  have hqinv : star qinv = qinv := by simp [qinv]
  rw [← ContinuousLinearMap.star_eq_adjoint]
  unfold U_b
  rw [star_smul, hqinv, star_sum]
  apply congrArg (fun T : L2 X →L[ℂ] L2 X => qinv • T)
  refine Fintype.sum_equiv (Equiv.neg A) _ _ (fun r => ?_)
  rw [star_smul, ContinuousLinearMap.star_eq_adjoint]
  have hP : (cellBesselPullback p (cellBesselShear p r)).toLinearIsometry.toContinuousLinearMap.adjoint =
      (cellBesselPullback p (cellBesselShear p (-r))).toLinearIsometry.toContinuousLinearMap := by
    symm
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro f g
    have h := cellBesselPullback_inner p (cellBesselShear p (-r)) f g
    rw [cellBesselShear_symm, neg_neg] at h
    exact h
  have hchar : star (ZMod.stdAddChar (-(b*r))) = ZMod.stdAddChar (-(b * -r)) := by
    change (starRingEnd ℂ) (ZMod.stdAddChar (-(b*r))) = _
    simp only [digitCharConj, mul_neg, neg_neg]
  change star (ZMod.stdAddChar (-(b * r))) • _ =
    ZMod.stdAddChar (-(b * -r)) •
      (cellBesselPullback p (cellBesselShear p (-r))).toLinearIsometry.toContinuousLinearMap
  rw [hP, hchar]

theorem U_b_inner (b : A) (f g : L2 X) : ⟪U_b p b f, g⟫_ℂ = ⟪f, U_b p b g⟫_ℂ := by
  simpa only [U_b_adjoint] using (ContinuousLinearMap.adjoint_inner_right (U_b p b) f g).symm

/-- Polar form used by the finite Weyl transform. -/
private def cellBesselPolar (z z' : X) : A :=
  z.1.1*z'.2.1 + z.1.2*z'.2.2 + z'.1.1*z.2.1 + z'.1.2*z.2.2

private theorem cellBesselFourier_apply (f : L2 X) (z : X) :
    fourierP2 p f z = ∑ z' : X, ((p : ℂ)^4)⁻¹ * ZMod.stdAddChar (-cellBesselPolar p z z') * f z' := by
  classical
  let M : Matrix X X ℂ := fun z z' =>
    ((p : ℂ)^4)⁻¹ * ZMod.stdAddChar (-cellBesselPolar p z z')
  change (Matrix.toEuclideanLin M f).ofLp z = _
  rw [Matrix.ofLp_toLpLin]
  rfl

private theorem cellBesselPullback_fourier (e : X ≃ X)
    (he : ∀ z z' : X, cellBesselPolar p (e z) (e z') = cellBesselPolar p z z') (f : L2 X) :
    fourierP2 p (cellBesselPullback p e f) = cellBesselPullback p e (fourierP2 p f) := by
  apply PiLp.ext
  intro z
  rw [cellBesselFourier_apply, cellBesselPullback_apply, cellBesselFourier_apply]
  refine Fintype.sum_equiv e _ _ (fun z' => ?_)
  rw [cellBesselPullback_apply, he]

omit [Fact p.Prime] in
private theorem cellBesselShear_polar (r : A) (z z' : X) :
    cellBesselPolar p (cellBesselShear p r z) (cellBesselShear p r z') = cellBesselPolar p z z' := by
  rcases z with ⟨⟨x₁,x₂⟩,⟨y₁,y₂⟩⟩
  rcases z' with ⟨⟨x₁',x₂'⟩,⟨y₁',y₂'⟩⟩
  simp [cellBesselPolar, cellBesselShear]
  ring

/-- The character projector commutes with the actual finite Weyl transform. -/
theorem U_b_fourierP2 (b : A) : (fourierP2 p).comp (U_b p b) = (U_b p b).comp (fourierP2 p) := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [ContinuousLinearMap.comp_apply, U_b, smul_apply, sum_apply, map_smul, map_sum]
  apply congrArg (fun y : L2 X => (((p ^ 2 : ℕ) : ℂ))⁻¹ • y)
  apply Finset.sum_congr rfl
  intro r _
  exact congrArg (fun x : L2 X => ZMod.stdAddChar (-(b*r)) • x)
    (cellBesselPullback_fourier p (cellBesselShear p r) (cellBesselShear_polar p r) f)

private theorem cellBessel_bridge_char (x : A) :
    ZMod.stdAddChar (bridgeResidue p x) = ZMod.stdAddChar x := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  simp [pow_two]

private theorem cellBessel_bridge_red (x : A) :
    besselRed p (bridgeResidue p x) = geomReduce p x := by
  exact DFunLike.congr_fun (Subsingleton.elim
    ((besselRed p).comp (bridgeResidue p).toRingHom) (geomReduce p)) x

private theorem cellBessel_ramanujan (t : A) :
    ∑ b : UnitP2 p, ZMod.stdAddChar (t * (b : A)) =
      (if t = 0 then (((p ^ 2 : ℕ) : ℂ)) else 0) -
        (if geomReduce p t = 0 then (p : ℂ) else 0) := by
  let e := Units.mapEquiv (bridgeResidue p).toMulEquiv
  have he : (∑ b : UnitP2 p, ZMod.stdAddChar (t * (b : A))) =
      besselRamanujan p (bridgeResidue p t) := by
    unfold besselRamanujan
    apply Fintype.sum_equiv e.toEquiv
    intro b
    change ZMod.stdAddChar (t * (b : A)) = ZMod.stdAddChar (bridgeResidue p t * (e b : ZMod (p * p)))
    have hval : (e b : ZMod (p * p)) = bridgeResidue p (b : A) := rfl
    rw [hval, ← map_mul, cellBessel_bridge_char]
  rw [he, bessel_ramanujan p, cellBessel_bridge_red]
  have hzero : bridgeResidue p t = 0 ↔ t = 0 := by
    rw [← (bridgeResidue p).map_zero, (bridgeResidue p).injective.eq_iff]
  simp only [hzero, pow_two]

private theorem cellBessel_digit_fibre_sum (f : A → ℂ) :
    (∑ r : A, if geomReduce p r = 0 then f r else 0) =
      ∑ v : ZMod p, f (geomDigit p v) := by
  classical
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun u _ => geomDigit p u) ?_ ?_ ?_ ?_
  · intro u _
    simp [geom_reduce_digit]
  · intro u _ v _ huv
    exact geom_digit_injective p huv
  · intro r hr
    obtain ⟨u, hu, -⟩ := (geom_residue_zero p r).mp ((Finset.mem_filter.mp hr).2)
    exact ⟨u, Finset.mem_univ _, hu⟩
  · intro u _
    rfl

/-- Summing all primitive characters is identity minus the depth-one subgroup average. -/
theorem U_primitive_apply (f : L2 X) (z : X) :
    (∑ b : UnitP2 p, U_b p (b : A)) f z = f z - (p : ℂ)⁻¹ *
      ∑ t : ZMod p, f (cellBesselShear p (geomDigit p t) z) := by
  classical
  let q : ℂ := ((p ^ 2 : ℕ) : ℂ)
  let qinv : ℂ := q⁻¹
  let h : A → ℂ := fun r => f (cellBesselShear p r z)
  have hq : q ≠ 0 := cellBessel_q_ne p
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  simp only [sum_apply, WithLp.ofLp_sum, Finset.sum_apply, U_b_apply]
  change (∑ b : UnitP2 p, qinv * ∑ r : A, ZMod.stdAddChar (-((b : A)*r)) * h r) = _
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← mul_neg, mul_comm (↑(_ : UnitP2 p) : A) (-_), ← Finset.sum_mul, cellBessel_ramanujan]
  simp only [neg_eq_zero, map_neg, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hn : (∑ r : A, if geomReduce p r = 0 then (p : ℂ) * h r else 0) =
      (p : ℂ) * ∑ t : ZMod p, h (geomDigit p t) := by
    rw [Finset.mul_sum]
    exact cellBessel_digit_fibre_sum p _
  rw [hn]
  dsimp only [qinv, h]
  have h0 : f (cellBesselShear p 0 z) = f z := by rw [cellBesselShear_zero]
  rw [h0]
  simp only [q, Nat.cast_pow]
  field_simp [hp]

private theorem cellBessel_slot_single (N : A) (M : UnitP2 p) (z : X) :
    slotEmbed p N (EuclideanSpace.single M (1 : ℂ)) z = unitSlotVector p N M z := by
  classical
  let B : Matrix X (UnitP2 p) ℂ := fun z M => unitSlotVector p N M z
  change (Matrix.toEuclideanLin B (EuclideanSpace.single M (1 : ℂ))).ofLp z = _
  rw [Matrix.ofLp_toLpLin]
  change Matrix.mulVec B (Pi.single M (1 : ℂ)) z = B z M
  exact congrFun (Matrix.mulVec_single_one B M) z

private theorem cellBessel_phi_cast : (((p * (p - 1) : ℕ) : ℂ)) = besselPhi p := by
  rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_of_lt (Fact.out : Nat.Prime p).one_lt), Nat.cast_one, besselPhi]

private theorem cellBessel_phi_ne : besselPhi p ≠ 0 := by
  rw [← cellBessel_phi_cast]
  exact_mod_cast Nat.mul_ne_zero (Fact.out : Nat.Prime p).ne_zero
    (Nat.sub_ne_zero_of_lt (Fact.out : Nat.Prime p).one_lt)

omit [Fact p.Prime] in
private theorem cellBessel_slot_first (N : A) (M : UnitP2 p) (u v : UnitP2 p) :
    let z := slotEmbedding p N M (u,v)
    z.1.1 * z.2.1 = M := by
  change (u : A) * ((M : A) * p2UnitInverse u) = (M : A)
  rw [mul_left_comm, p2_mul_unitInverse, mul_one]

private theorem cellBessel_sheared_slot_mem (N : A) (M M' u v : UnitP2 p) (r : A) :
    cellBesselShear p r (slotEmbedding p N M' (u,v)) ∈ unitSlotSupport p N M ↔
      (M' : A) + r * (u : A) * (v : A) = (M : A) := by
  constructor
  · intro hz
    obtain ⟨⟨s,t⟩, _, heq⟩ := Finset.mem_map.mp hz
    have hfirst := cellBessel_slot_first p N M s t
    dsimp only at hfirst
    rw [heq] at hfirst
    change (u : A) * ((M' : A) * p2UnitInverse u + r * (v : A)) = (M : A) at hfirst
    rw [mul_add, mul_left_comm (u : A) (M' : A), p2_mul_unitInverse, mul_one] at hfirst
    linear_combination hfirst
  · intro hh
    apply Finset.mem_map.mpr
    refine ⟨(u,v), Finset.mem_univ _, ?_⟩
    change (((u : A),(v : A)),((M : A) * p2UnitInverse u, (N - (M : A)) * p2UnitInverse v)) =
      (((u : A),(v : A)),((M' : A) * p2UnitInverse u + r * (v : A),
        (N - (M' : A)) * p2UnitInverse v - r * (u : A)))
    refine Prod.ext ?_ ?_
    · rfl
    apply Prod.ext
    · linear_combination -(p2UnitInverse u) * hh + r * (v : A) * (p2_mul_unitInverse u)
    · linear_combination (p2UnitInverse v) * hh - r * (u : A) * (p2_mul_unitInverse v)

private theorem cellBessel_U_slot_value (N b : A) (M M' u v : UnitP2 p) :
    U_b p b (slotEmbed p N (EuclideanSpace.single M (1 : ℂ)))
      (slotEmbedding p N M' (u,v)) = (((p ^ 2 : ℕ) : ℂ))⁻¹ * (besselPhi p)⁻¹ *
        ZMod.stdAddChar (b * ((M' : A) - (M : A)) * p2UnitInverse (u*v)) := by
  classical
  let w := u*v
  let r₀ := ((M : A) - (M' : A)) * p2UnitInverse w
  have hr (r : A) : ((M' : A) + r * (u : A) * (v : A) = (M : A)) ↔ r = r₀ := by
    have hw : (u : A) * (v : A) * p2UnitInverse w = 1 := p2_mul_unitInverse w
    have hw' : p2UnitInverse w * (u : A) * (v : A) = 1 := by linear_combination hw
    constructor
    · intro h
      dsimp only [r₀]
      linear_combination (p2UnitInverse w) * h - r * hw
    · rintro rfl
      dsimp only [r₀]
      linear_combination ((M : A) - (M' : A)) * hw'
  rw [U_b_apply]
  simp_rw [cellBessel_slot_single, unitSlotVector, cellBessel_sheared_slot_mem, hr]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, cellBessel_phi_cast]
  have harg : -(b*r₀) = b*((M' : A) - (M : A))*p2UnitInverse (u*v) := by
    unfold r₀ w
    ring
  rw [harg]
  ring

private theorem cellBessel_ramanujan_of_unit_product (t : A) :
    (∑ x : UnitP2 p, ∑ y : UnitP2 p, ZMod.stdAddChar (t * p2UnitInverse (x*y))) =
      besselPhi p * besselRamanujan p (bridgeResidue p t) := by
  classical
  let e := Units.mapEquiv (bridgeResidue p).toMulEquiv
  have hsum (x : UnitP2 p) : (∑ y : UnitP2 p, ZMod.stdAddChar (t * p2UnitInverse (x*y))) =
      besselRamanujan p (bridgeResidue p t) := by
    unfold besselRamanujan
    refine Fintype.sum_equiv (((Equiv.mulLeft x).trans (Equiv.inv _)).trans e.toEquiv) _ _ (fun y => ?_)
    change ZMod.stdAddChar (t * p2UnitInverse (x*y)) =
      ZMod.stdAddChar (bridgeResidue p t * (e ((x*y)⁻¹) : ZMod (p*p)))
    rw [Units.coe_mapEquiv]
    change _ = ZMod.stdAddChar (bridgeResidue p t * bridgeResidue p (p2UnitInverse (x*y)))
    rw [← map_mul, cellBessel_bridge_char]
  simp_rw [hsum]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow (Fact.out : p.Prime) (by decide : 0 < 2)]
  simpa only [Nat.succ_sub_one, pow_one] using cellBessel_phi_cast p

private theorem cellBessel_compression_entry (N b : A) (M M' : UnitP2 p) :
    ((slotEmbed p N).adjoint (U_b p b (slotEmbed p N (EuclideanSpace.single M (1 : ℂ))))) M' =
      besselRootKernel p (bridgeResidue p b) (bridgeResidue p (M : A)) (bridgeResidue p (M' : A)) := by
  classical
  let φ := besselPhi p
  let v := EuclideanSpace.single M (1 : ℂ)
  let w := EuclideanSpace.single M' (1 : ℂ)
  let C := slotEmbed p N
  have hconj : star φ⁻¹ = φ⁻¹ := by simp [φ, besselPhi]
  calc
    _ = ⟪w, C.adjoint (U_b p b (C v))⟫_ℂ := by simp [w, EuclideanSpace.inner_single_left, C, v]
    _ = ⟪C w, U_b p b (C v)⟫_ℂ := ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = ∑ z ∈ unitSlotSupport p N M', φ⁻¹ * U_b p b (C v) z := by
      rw [PiLp.inner_apply]
      have hstar (z : X) : star (C w z) = if z ∈ unitSlotSupport p N M' then φ⁻¹ else 0 := by
        change star (slotEmbed p N (EuclideanSpace.single M' (1 : ℂ)) z) = _
        rw [cellBessel_slot_single, unitSlotVector, cellBessel_phi_cast]
        split_ifs <;> simp [φ, hconj]
      calc
        _ = ∑ z : X, if z ∈ unitSlotSupport p N M' then φ⁻¹ * U_b p b (C v) z else 0 := by
          apply Finset.sum_congr rfl
          intro z _
          rw [RCLike.inner_apply']
          change star (C w z) * U_b p b (C v) z = _
          rw [hstar, ite_mul, zero_mul]
        _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = φ⁻¹ * (((p ^ 2 : ℕ) : ℂ))⁻¹ * φ⁻¹ *
        ∑ u : UnitP2 p, ∑ v : UnitP2 p,
          ZMod.stdAddChar (b * ((M' : A) - (M : A)) * p2UnitInverse (u*v)) := by
      simp only [unitSlotSupport, Finset.sum_map, Fintype.sum_prod_type, C, v, cellBessel_U_slot_value]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by
      rw [cellBessel_ramanujan_of_unit_product]
      unfold besselRootKernel
      rw [← map_sub, ← map_mul]
      have hq := cellBessel_q_ne p
      have hφ : φ ≠ 0 := cellBessel_phi_ne p
      have hcast : (((p * p : ℕ) : ℂ)) = (((p ^ 2 : ℕ) : ℂ)) := by rw [pow_two]
      rw [hcast]
      change φ⁻¹ * (((p ^ 2 : ℕ) : ℂ))⁻¹ * φ⁻¹ * (φ * _) =
        _ / ((((p ^ 2 : ℕ) : ℂ)) * φ)
      field_simp [hφ, hq]

/-- The Ramanujan matrix is the concrete compression of the cell projector. -/
theorem U_b_slot_compression (N b : A) :
    (slotEmbed p N).adjoint.comp ((U_b p b).comp (slotEmbed p N)) = besselSlotCompression p b := by
  classical
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (UnitP2 p) ℂ).toBasis.ext
  intro M
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  apply PiLp.ext
  intro M'
  rw [cellBessel_compression_entry]
  let B : Matrix (UnitP2 p) (UnitP2 p) ℂ := fun M' M =>
    besselRootKernel p (bridgeResidue p b) (bridgeResidue p (M : A)) (bridgeResidue p (M' : A))
  change B M' M = (Matrix.toEuclideanLin B (EuclideanSpace.single M (1 : ℂ))).ofLp M'
  rw [Matrix.ofLp_toLpLin]
  change B M' M = Matrix.mulVec B (Pi.single M (1 : ℂ)) M'
  exact (congrFun (Matrix.mulVec_single_one B M) M').symm

theorem slotEmbed_adjoint_comp_self (N : A) :
    (slotEmbed p N).adjoint.comp (slotEmbed p N) = ContinuousLinearMap.id ℂ _ := by
  classical
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (UnitP2 p) ℂ).toBasis.ext
  intro M
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  apply PiLp.ext
  intro M'
  let w := EuclideanSpace.single M' (1 : ℂ)
  let v := EuclideanSpace.single M (1 : ℂ)
  calc
    _ = ⟪w, (slotEmbed p N).adjoint (slotEmbed p N v)⟫_ℂ := by
      simp [w, v, EuclideanSpace.inner_single_left]
    _ = ⟪slotEmbed p N w, slotEmbed p N v⟫_ℂ := ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = (if M' = M then 1 else 0) := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply', w, v, cellBessel_slot_single]
      exact unitSlot_orthonormal p N M' M
    _ = _ := by
      by_cases h : M' = M
      · subst M'; simp
      · simp [EuclideanSpace.single, h]

/-- The sum of all primitive Bessel projections on the actual cell. -/
def U_primitive : L2 X →L[ℂ] L2 X := ∑ b : UnitP2 p, U_b p (b : A)

theorem U_primitive_adjoint : (U_primitive p).adjoint = U_primitive p := by
  rw [← ContinuousLinearMap.star_eq_adjoint, U_primitive, star_sum]
  simp only [ContinuousLinearMap.star_eq_adjoint, U_b_adjoint]

private theorem U_primitive_comp_U (b : UnitP2 p) :
    (U_primitive p).comp (U_b p (b : A)) = U_b p (b : A) := by
  classical
  apply ContinuousLinearMap.ext
  intro f
  change (∑ c : UnitP2 p, U_b p (c : A)) (U_b p (b : A) f) = _
  rw [sum_apply]
  have hterm (c : UnitP2 p) : U_b p (c : A) (U_b p (b : A) f) =
      if c = b then U_b p (b : A) f else 0 := by
    have hh := congrArg (fun T : L2 X →L[ℂ] L2 X => T f) (U_b_comp p (c : A) (b : A))
    by_cases h : c = b
    · subst c
      simpa only [ite_true, ContinuousLinearMap.comp_apply] using hh
    · have h' : (c : A) ≠ (b : A) := fun hc => h (Units.ext hc)
      simpa only [ite_eq_right h, ite_eq_right h', zero_apply, ContinuousLinearMap.comp_apply] using hh
  simp_rw [hterm]
  simp

theorem U_primitive_idempotent : (U_primitive p).comp (U_primitive p) = U_primitive p := by
  apply ContinuousLinearMap.ext
  intro f
  rw [ContinuousLinearMap.comp_apply]
  change U_primitive p ((∑ b : UnitP2 p, U_b p (b : A)) f) = _
  rw [sum_apply, map_sum]
  change _ = (∑ b : UnitP2 p, U_b p (b : A)) f
  rw [sum_apply]
  apply Finset.sum_congr rfl
  intro b _
  exact congrArg (fun T : L2 X →L[ℂ] L2 X => T f) (U_primitive_comp_U p b)

theorem U_primitive_fourierP2 : (fourierP2 p).comp (U_primitive p) =
    (U_primitive p).comp (fourierP2 p) := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [U_primitive, ContinuousLinearMap.comp_apply, sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  exact congrArg (fun T : L2 X →L[ℂ] L2 X => T f) (U_b_fourierP2 p (b : A))

theorem U_primitive_slot_compression (N : A) :
    (slotEmbed p N).adjoint.comp ((U_primitive p).comp (slotEmbed p N)) = Pi_hi p := by
  classical
  let C := slotEmbed p N
  apply ContinuousLinearMap.ext
  intro f
  change C.adjoint ((∑ b : UnitP2 p, U_b p (b : A)) (C f)) = _
  rw [sum_apply, map_sum]
  have hterm (b : UnitP2 p) : C.adjoint (U_b p (b : A) (C f)) =
      (besselPhi p)⁻¹ • Pi_hi p f := by
    have h := (U_b_slot_compression p N (b : A)).trans
      (bessel_primitive_compression_eq_Pi_hi p (b : A) b.isUnit)
    exact congrArg (fun T : L2 (UnitP2 p) →L[ℂ] L2 (UnitP2 p) => T f) h
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    ZMod.card_units_eq_totient, Nat.totient_prime_pow (Fact.out : Nat.Prime p) (by decide : 0 < 2)]
  simp only [Nat.succ_sub_one, pow_one, cellBessel_phi_cast, smul_smul,
    mul_inv_cancel₀ (cellBessel_phi_ne p), one_smul]

theorem cellBesselPi_hi_adjoint : (Pi_hi p).adjoint = Pi_hi p := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro f g
  simp only [Pi_hi, sub_apply, ContinuousLinearMap.id_apply]
  rw [inner_sub_left (𝕜 := ℂ), inner_sub_right (𝕜 := ℂ)]
  have hh := ContinuousLinearMap.adjoint_inner_right (Pi_0 p) f g
  rw [concrete_Pi_0_adjoint] at hh
  rw [hh]

theorem cellBesselPi_hi_idempotent : (Pi_hi p).comp (Pi_hi p) = Pi_hi p := by
  apply ContinuousLinearMap.ext
  intro f
  have h : Pi_0 p (Pi_0 p f) = Pi_0 p f :=
    congrArg (fun T : L2 (UnitP2 p) →L[ℂ] L2 (UnitP2 p) => T f) (concrete_Pi_0_idempotent p)
  simp only [ContinuousLinearMap.comp_apply, Pi_hi, sub_apply, ContinuousLinearMap.id_apply,
    map_sub, h, sub_self, sub_zero]

private theorem cellBessel_intertwine_of_compressed_projection {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (C : H →L[ℂ] K) (P : H →L[ℂ] H) (Q : K →L[ℂ] K)
    (hC : C.adjoint.comp C = ContinuousLinearMap.id ℂ _)
    (hp : P.adjoint = P) (hpi : P.comp P = P)
    (hq : Q.adjoint = Q) (hqi : Q.comp Q = Q)
    (hBridge : C.adjoint.comp (Q.comp C) = P) : Q.comp C = C.comp P := by
  apply ContinuousLinearMap.ext
  intro f
  let x := Q (C f)
  let y := C (P f)
  change x = y
  have hc (v : H) : C.adjoint (C v) = v := congrArg (fun T : H →L[ℂ] H => T v) hC
  have ht : C.adjoint x = P f := congrArg (fun T : H →L[ℂ] H => T f) hBridge
  have hxx : ⟪x,x⟫_ℂ = ⟪y,y⟫_ℂ := by
    calc
      _ = ⟪C f, Q.adjoint x⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right Q (C f) x).symm
      _ = ⟪C f, x⟫_ℂ := by
        rw [hq]
        rw [show Q x = x from congrArg (fun T : K →L[ℂ] K => T (C f)) hqi]
      _ = ⟪f, P f⟫_ℂ := by rw [← C.adjoint_inner_right, ht]
      _ = ⟪P f, P f⟫_ℂ := by
        rw [← P.adjoint_inner_right, hp,
          show P (P f) = P f from congrArg (fun T : H →L[ℂ] H => T f) hpi]
      _ = _ := by
        change _ = ⟪C (P f), C (P f)⟫_ℂ
        rw [← C.adjoint_inner_right, hc]
  have hxy : ⟪x,y⟫_ℂ = ⟪y,y⟫_ℂ := by
    calc
      _ = ⟪C.adjoint x, P f⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left C (P f) x).symm
      _ = ⟪P f, P f⟫_ℂ := by rw [ht]
      _ = _ := by
        change _ = ⟪C (P f), C (P f)⟫_ℂ
        rw [← C.adjoint_inner_right, hc]
  have hyx : ⟪y,x⟫_ℂ = ⟪y,y⟫_ℂ := by
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) hxy
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  simp only [inner_sub_left, inner_sub_right, hxx, hxy, hyx, sub_self]

theorem U_primitive_slot_intertwine (N : A) :
    (U_primitive p).comp (slotEmbed p N) = (slotEmbed p N).comp (Pi_hi p) :=
  cellBessel_intertwine_of_compressed_projection (slotEmbed p N) (Pi_hi p) (U_primitive p)
    (slotEmbed_adjoint_comp_self p N) (cellBesselPi_hi_adjoint p) (cellBesselPi_hi_idempotent p)
    (U_primitive_adjoint p) (U_primitive_idempotent p) (U_primitive_slot_compression p N)

private theorem U_b_fourier_pairing (N : A) (b : UnitP2 p) (f g : L2 (UnitP2 p)) :
    ⟪U_b p (b : A) (slotEmbed p N f), fourierP2 p (U_b p (b : A) (slotEmbed p N g))⟫_ℂ =
      ⟪slotEmbed p N f, fourierP2 p (U_b p (b : A) (slotEmbed p N g))⟫_ℂ := by
  rw [U_b_inner]
  have hUF := congrArg (fun T : L2 X →L[ℂ] L2 X => T (U_b p (b : A) (slotEmbed p N g)))
    (U_b_fourierP2 p (b : A))
  have hUU := congrArg (fun T : L2 X →L[ℂ] L2 X => T (slotEmbed p N g))
    (U_b_comp p (b : A) (b : A))
  simp only [ContinuousLinearMap.comp_apply, ite_true] at hUF hUU
  rw [← hUF, hUU]

/-- The primitive character family gives the full high-digit Fourier pairing. -/
theorem U_primitive_fourier_pairing (ν : LowUnit p) (f g : L2 (UnitP2 p)) :
    let C := slotEmbed p (geomDigit p (ν : ZMod p))
    (∑ b : UnitP2 p, ⟪U_b p (b : A) (C f), fourierP2 p (U_b p (b : A) (C g))⟫_ℂ) =
      ⟪Pi_hi p f, T p ν (Pi_hi p g)⟫_ℂ := by
  dsimp only
  let N := geomDigit p (ν : ZMod p)
  let C := slotEmbed p N
  have hC (x : L2 (UnitP2 p)) : U_primitive p (C x) = C (Pi_hi p x) :=
    congrArg (fun T : L2 (UnitP2 p) →L[ℂ] L2 X => T x) (U_primitive_slot_intertwine p N)
  simp_rw [U_b_fourier_pairing]
  change (∑ b : UnitP2 p, ⟪C f, fourierP2 p (U_b p (b : A) (C g))⟫_ℂ) = _
  have hsum := (inner_sum (𝕜 := ℂ) Finset.univ
    (fun b : UnitP2 p => fourierP2 p (U_b p (b : A) (C g))) (C f)).symm
  rw [hsum, ← map_sum, ← sum_apply]
  change ⟪C f, fourierP2 p (U_primitive p (C g))⟫_ℂ = _
  have hfix (x : L2 (UnitP2 p)) : U_primitive p (C (Pi_hi p x)) = C (Pi_hi p x) := by
    rw [← hC x]
    exact congrArg (fun T : L2 X →L[ℂ] L2 X => T (C x)) (U_primitive_idempotent p)
  have hcomm (x : L2 X) : fourierP2 p (U_primitive p x) = U_primitive p (fourierP2 p x) :=
    congrArg (fun T : L2 X →L[ℂ] L2 X => T x) (U_primitive_fourierP2 p)
  rw [hC]
  calc
    _ = ⟪C f, U_primitive p (fourierP2 p (C (Pi_hi p g)))⟫_ℂ := by
      rw [← hcomm, hfix]
    _ = ⟪U_primitive p (C f), fourierP2 p (C (Pi_hi p g))⟫_ℂ := by
      have hh := ContinuousLinearMap.adjoint_inner_right (U_primitive p)
        (C f) (fourierP2 p (C (Pi_hi p g)))
      rwa [U_primitive_adjoint] at hh
    _ = _ := by
      rw [hC]
      simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, C, N]

/-- The squared norms of the primitive lifts sum to the high-digit squared norm. -/
theorem U_primitive_slot_norm_sq (N : A) (f : L2 (UnitP2 p)) :
    (∑ b : UnitP2 p, ‖U_b p (b : A) (slotEmbed p N f)‖ ^ 2) = ‖Pi_hi p f‖ ^ 2 := by
  let C := slotEmbed p N
  let x := C f
  have hQ : U_primitive p x = C (Pi_hi p f) :=
    congrArg (fun T : L2 (UnitP2 p) →L[ℂ] L2 X => T f) (U_primitive_slot_intertwine p N)
  have hC : C.adjoint (C (Pi_hi p f)) = Pi_hi p f :=
    congrArg (fun T : L2 (UnitP2 p) →L[ℂ] L2 (UnitP2 p) => T (Pi_hi p f))
      (slotEmbed_adjoint_comp_self p N)
  have hQid : U_primitive p (U_primitive p x) = U_primitive p x :=
    congrArg (fun T : L2 X →L[ℂ] L2 X => T x) (U_primitive_idempotent p)
  have h (b : UnitP2 p) : ⟪U_b p (b : A) x, U_b p (b : A) x⟫_ℂ =
      ⟪x, U_b p (b : A) x⟫_ℂ := by
    rw [U_b_inner]
    have hid := congrArg (fun T : L2 X →L[ℂ] L2 X => T x) (U_b_comp p (b : A) (b : A))
    simpa only [ContinuousLinearMap.comp_apply, ite_true] using
      congrArg (fun y : L2 X => ⟪x, y⟫_ℂ) hid
  have hsum : (∑ b : UnitP2 p, ⟪U_b p (b : A) x, U_b p (b : A) x⟫_ℂ) =
      ⟪Pi_hi p f, Pi_hi p f⟫_ℂ := by
    simp_rw [h]
    have hRe := (inner_sum (𝕜 := ℂ) Finset.univ
      (fun b : UnitP2 p => U_b p (b : A) x) x).symm
    rw [hRe, ← sum_apply]
    change ⟪x, U_primitive p x⟫_ℂ = _
    calc
      _ = ⟪U_primitive p x, U_primitive p x⟫_ℂ := by
        have hh := ContinuousLinearMap.adjoint_inner_right (U_primitive p) x (U_primitive p x)
        rwa [U_primitive_adjoint, hQid] at hh
      _ = _ := by rw [hQ, ← ContinuousLinearMap.adjoint_inner_right, hC]
  have hself (y : L2 X) : ⟪y, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) y
  have hcast : (∑ b : UnitP2 p, ((‖U_b p (b : A) x‖ ^ 2 : ℝ) : ℂ)) =
      ((‖Pi_hi p f‖ ^ 2 : ℝ) : ℂ) := by
    calc
      _ = ∑ b : UnitP2 p, ⟪U_b p (b : A) x, U_b p (b : A) x⟫_ℂ :=
        Finset.sum_congr rfl (fun b _ => (hself (U_b p (b : A) x)).symm)
      _ = ⟪Pi_hi p f, Pi_hi p f⟫_ℂ := hsum
      _ = _ := by
        rw [Complex.ofReal_pow]
        exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Pi_hi p f)
  exact_mod_cast hcast

end CellBessel
end
end FareyGoldbach.ModP2Seesaw

namespace FareyGoldbach.ModP2Seesaw

open scoped BigOperators InnerProductSpace
noncomputable section

/-- The dimension of the actual high-frequency model, with counting Hilbert measure. -/
theorem concrete_highDigit_finrank (p : ℕ) [Fact p.Prime] :
    Module.finrank ℂ (L2 (HighIndex p)) = (p - 1)^2 := by
  rw [finrank_euclideanSpace, highDigitIndex_card]

/-- Equation (8) for the actual shear projector and slot embedding. -/
theorem concrete_primitive_slot_compression (p : ℕ) [Fact p.Prime]
    (N b : ModP2 p) (hb : IsUnit b) :
    (slotEmbed p N).adjoint.comp ((U_b p b).comp (slotEmbed p N)) =
      (besselPhi p)⁻¹ • Pi_hi p :=
  (U_b_slot_compression p N b).trans (bessel_primitive_compression_eq_Pi_hi p b hb)

/-- Equation (9), pairing the actual primitive-character family with the actual high block. -/
theorem concrete_primitive_fourier_pairing (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (ν : LowUnit p) (f g : L2 (UnitP2 p)) :
    (∑ b : UnitP2 p,
      ⟪U_b p (b : ModP2 p) (slotEmbed p (geomDigit p (ν : ZMod p)) g),
        fourierP2 p (U_b p (b : ModP2 p) (slotEmbed p (geomDigit p (ν : ZMod p)) f))⟫_ℂ) =
      ⟪g, T_hi p ν f⟫_ℂ := by
  refine (U_primitive_fourier_pairing p ν g f).trans ?_
  have hT : T p ν (Pi_hi p f) = T_hi p ν f :=
    DFunLike.congr_fun (concrete_T_comp_Pi_hi p hp2 ν) f
  rw [hT, ← ContinuousLinearMap.adjoint_inner_right, cellBesselPi_hi_adjoint]
  change ⟪g, Pi_hi p (Pi_hi p (T p ν (Pi_hi p f)))⟫_ℂ =
    ⟪g, Pi_hi p (T p ν (Pi_hi p f))⟫_ℂ
  rw [concrete_Pi_hi_idempotent_apply]

end
end FareyGoldbach.ModP2Seesaw
