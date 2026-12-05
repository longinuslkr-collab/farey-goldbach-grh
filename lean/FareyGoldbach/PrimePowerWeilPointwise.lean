import FareyGoldbach.PrimePowerWeilCompressions
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Polynomial.Basic

open scoped BigOperators Matrix

noncomputable section

namespace FareyGoldbach.PrimePowerWeilPointwise

/-! # Paper 24 pointwise finite certificate -/

/-! ## Block 1. Energy and opposite pairs -/

section Energy

variable {A : Type*} [DecidableEq A] [AddCommGroup A]

abbrev Triple (A : Type*) := A × A × A

def tripleSum (z : Triple A) : A := z.1 + z.2.1 + z.2.2

def triples (S : Finset A) : Finset (Triple A) := S ×ˢ (S ×ˢ S)

def tripleRep (S : Finset A) (x : A) : ℕ :=
  ((triples S).filter (fun a ↦ tripleSum a = x)).card

def energy3 [Fintype A] (S : Finset A) : ℕ := ∑ x : A, tripleRep S x ^ 2

def threeCollisions (S : Finset A) : Finset (Triple A × Triple A) :=
  (triples S ×ˢ triples S).filter (fun z ↦ tripleSum z.1 = tripleSum z.2)

def sixZero (S : Finset A) : Finset (Triple A × Triple A) :=
  (triples S ×ˢ triples S).filter (fun z ↦ tripleSum z.1 + tripleSum z.2 = 0)

theorem energy3_eq_count [Fintype A] (S : Finset A) :
    energy3 S = (threeCollisions S).card := by
  have hcard := Finset.card_eq_sum_card_fiberwise (f := fun z : Triple A × Triple A ↦ tripleSum z.1)
    (s := threeCollisions S) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [hcard]
  apply Finset.sum_congr rfl
  intro x _
  have hf :
      (threeCollisions S).filter (fun z ↦ tripleSum z.1 = x) =
        ((triples S).filter (fun a ↦ tripleSum a = x)) ×ˢ
          ((triples S).filter (fun a ↦ tripleSum a = x)) := by
    ext z
    simp only [threeCollisions, Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨⟨⟨h1,h2⟩,he⟩,hx⟩ ↦ ⟨⟨h1,hx⟩,⟨h2,he.symm.trans hx⟩⟩,
      fun ⟨⟨h1,hx⟩,⟨h2,hy⟩⟩ ↦ ⟨⟨⟨h1,h2⟩,hx.trans hy.symm⟩,hx⟩⟩
  rw [hf, Finset.card_product, tripleRep, pow_two]

theorem energy3_mono [Fintype A] {S T : Finset A} (hst : S ⊆ T) :
    energy3 S ≤ energy3 T := by
  rw [energy3_eq_count, energy3_eq_count]
  apply Finset.card_le_card
  intro z hz
  simp only [threeCollisions, triples, Finset.mem_filter, Finset.mem_product] at hz ⊢
  exact ⟨⟨⟨hst hz.1.1.1,hst hz.1.1.2.1,hst hz.1.1.2.2⟩,
    ⟨hst hz.1.2.1,hst hz.1.2.2.1,hst hz.1.2.2.2⟩⟩,hz.2⟩

private def tripleNeg (a : Triple A) : Triple A := (-a.1, -a.2.1, -a.2.2)

omit [DecidableEq A] in
private theorem tripleSum_neg (a : Triple A) : tripleSum (tripleNeg a) = -tripleSum a := by
  simp [tripleNeg, tripleSum]
  abel

theorem energy3_eq_zero_count [Fintype A] (S : Finset A)
    (hs : ∀ a ∈ S, -a ∈ S) : energy3 S = (sixZero S).card := by
  rw [energy3_eq_count]
  let e : Triple A × Triple A ≃ Triple A × Triple A :=
    { toFun := fun z ↦ (z.1, tripleNeg z.2)
      invFun := fun z ↦ (z.1, tripleNeg z.2)
      left_inv := fun z ↦ by simp [tripleNeg]
      right_inv := fun z ↦ by simp [tripleNeg] }
  refine Finset.card_bijective e e.bijective ?_
  intro z
  have hneg (a : A) : -a ∈ S ↔ a ∈ S :=
    ⟨fun h ↦ by simpa only [neg_neg] using hs (-a) h, fun h ↦ hs a h⟩
  change z ∈ threeCollisions S ↔ (z.1, tripleNeg z.2) ∈ sixZero S
  have hmem : tripleNeg z.2 ∈ triples S ↔ z.2 ∈ triples S := by
    simp [tripleNeg, triples, hneg]
  simp only [threeCollisions, sixZero, Finset.mem_filter, Finset.mem_product,
    tripleSum_neg, hmem, ← sub_eq_add_neg, sub_eq_zero]

section Transport

variable {B : Type*} [DecidableEq B] [AddCommGroup B]

def mapTriple (f : A → B) (t : Triple A) : Triple B := (f t.1, f t.2.1, f t.2.2)

omit [DecidableEq A] [DecidableEq B] in
theorem tripleSum_map (f : A →+ B) (t : Triple A) :
    tripleSum (mapTriple f t) = f (tripleSum t) := by simp [tripleSum, mapTriple]

omit [DecidableEq A] [AddCommGroup A] [AddCommGroup B] in
theorem mapTriple_mem_image (f : A → B) (S : Finset A) {t : Triple A} (ht : t ∈ triples S) :
    mapTriple f t ∈ triples (S.image f) := by
  simp only [triples, Finset.mem_product, mapTriple] at ht ⊢
  exact ⟨Finset.mem_image_of_mem _ ht.1, Finset.mem_image_of_mem _ ht.2.1,
    Finset.mem_image_of_mem _ ht.2.2⟩

omit [DecidableEq A] [AddCommGroup A] [DecidableEq B] [AddCommGroup B] in
theorem mapTriple_injOn (f : A → B) (S : Finset A) (hf : Set.InjOn f (S : Set A)) :
    Set.InjOn (mapTriple f) (triples S : Set (Triple A)) := by
  intro a ha b hb he
  simp only [Finset.mem_coe, triples, Finset.mem_product] at ha hb
  change (f a.1, (f a.2.1, f a.2.2)) = (f b.1, (f b.2.1, f b.2.2)) at he
  simp only [Prod.mk.injEq] at he
  exact Prod.ext (hf ha.1 hb.1 he.1)
    (Prod.ext (hf ha.2.1 hb.2.1 he.2.1) (hf ha.2.2 hb.2.2 he.2.2))

theorem energy3_le_image_of_injOn [Fintype A] [Fintype B] (f : A →+ B) (S : Finset A)
    (hf : Set.InjOn f (S : Set A)) : energy3 S ≤ energy3 (S.image f) := by
  rw [energy3_eq_count, energy3_eq_count]
  apply Finset.card_le_card_of_injOn (fun z ↦ (mapTriple f z.1, mapTriple f z.2))
  · intro z hz
    simp only [Finset.mem_coe, threeCollisions, Finset.mem_filter, Finset.mem_product] at hz ⊢
    exact ⟨⟨mapTriple_mem_image f S hz.1.1, mapTriple_mem_image f S hz.1.2⟩,
      by simpa only [tripleSum_map] using congrArg f hz.2⟩
  · intro x hx y hy h
    simp only [Finset.mem_coe, threeCollisions, Finset.mem_filter, Finset.mem_product] at hx hy
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (mapTriple_injOn f S hf hx.1.1 hy.1.1 h.1)
      (mapTriple_injOn f S hf hx.1.2 hy.1.2 h.2)

theorem energy3_le_of_injOn [Fintype A] [Fintype B] (S : Finset A) (T : Finset B) (f : A →+ B)
    (hmaps : ∀ x ∈ S, f x ∈ T) (hinj : Set.InjOn f (S : Set A)) :
    energy3 S ≤ energy3 T := by
  refine (energy3_le_image_of_injOn f S hinj).trans (energy3_mono ?_)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact hmaps x hx

private def tripleProductEquiv : Triple (A × B) ≃ Triple A × Triple B where
  toFun a := ((a.1.1,a.2.1.1,a.2.2.1),(a.1.2,a.2.1.2,a.2.2.2))
  invFun a := ((a.1.1,a.2.1),(a.1.2.1,a.2.2.1),(a.1.2.2,a.2.2.2))
  left_inv a := by cases a with | mk a b => rcases a with ⟨a,a'⟩; rcases b with ⟨⟨b,b'⟩,c,c'⟩; rfl
  right_inv a := by rcases a with ⟨⟨a,b,c⟩,⟨a',b',c'⟩⟩; rfl

theorem tripleRep_product (S : Finset A) (T : Finset B) (x : A) (y : B) :
    tripleRep (S ×ˢ T) (x,y) = tripleRep S x * tripleRep T y := by
  unfold tripleRep
  rw [← Finset.card_product]
  refine Finset.card_bijective tripleProductEquiv tripleProductEquiv.bijective ?_
  intro a
  change a ∈ (triples (S ×ˢ T)).filter _ ↔
    (((a.1.1,a.2.1.1,a.2.2.1),(a.1.2,a.2.1.2,a.2.2.2)) : Triple A × Triple B) ∈
      ((triples S).filter (fun u ↦ tripleSum u = x)) ×ˢ
      ((triples T).filter (fun v ↦ tripleSum v = y))
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
  simp only [triples, Finset.mem_product, tripleSum, Prod.fst_add, Prod.snd_add, Prod.ext_iff]
  tauto

theorem energy3_product [Fintype A] [Fintype B] (S : Finset A) (T : Finset B) :
    energy3 (S ×ˢ T) = energy3 S * energy3 T := by
  unfold energy3
  rw [Fintype.sum_prod_type]
  simp_rw [tripleRep_product, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]

end Transport
end Energy

section FieldPairing

variable {F : Type*} [Field F]

/-- Four nonzero labels with both vanishing sums split into opposite pairs. -/
theorem fourResidual (a b c d : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : a + b + c + d = 0) (hi : a⁻¹ + b⁻¹ + c⁻¹ + d⁻¹ = 0) :
    (b = -a ∧ d = -c) ∨ (c = -a ∧ d = -b) ∨ (d = -a ∧ c = -b) := by
  have he : (a+b) * (c*d-a*b) = 0 := by
    field_simp [ha, hb, hc, hd] at hi
    linear_combination hi - a*b*hs
  rcases mul_eq_zero.mp he with hab | hp
  · left
    exact ⟨by linear_combination hab, by linear_combination hs - hab⟩
  · have hq : (a+c)*(a+d) = 0 := by linear_combination a*hs + hp
    rcases mul_eq_zero.mp hq with hac | had
    · exact Or.inr (Or.inl ⟨by linear_combination hac, by linear_combination hs - hac⟩)
    · exact Or.inr (Or.inr ⟨by linear_combination had, by linear_combination hs - had⟩)

/-- Opposite-pair completion, with the occurrence of the second label checked after erasure. -/
theorem completePair [DecidableEq F] (s : Multiset F) (hcard : s.card = 6)
    (hne : ∀ a ∈ s, a ≠ 0) (hs : s.sum = 0) (hi : (s.map Inv.inv).sum = 0)
    {a : F} (ha : a ∈ s) (han : -a ∈ s.erase a) :
    ∃ x y z : F, s = {x, -x, y, -y, z, -z} := by
  let t := (s.erase a).erase (-a)
  have he : a ::ₘ -a ::ₘ t = s := by
    dsimp [t]
    rw [Multiset.cons_erase han, Multiset.cons_erase ha]
  have htcard : t.card = 4 := by
    rw [← he, Multiset.card_cons, Multiset.card_cons] at hcard
    omega
  obtain ⟨u,v,w,z,ht⟩ := Multiset.card_eq_four.mp htcard
  have hre : s = {a, -a, u,v,w,z} := by rw [← he, ht]; rfl
  have hn₁ : u ≠ 0 := hne u (by simp [hre])
  have hn₂ : v ≠ 0 := hne v (by simp [hre])
  have hn₃ : w ≠ 0 := hne w (by simp [hre])
  have hn₄ : z ≠ 0 := hne z (by simp [hre])
  have h₀ : u + v + w + z = 0 := by
    rw [hre] at hs
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hs
    linear_combination hs
  have h₁ : u⁻¹ + v⁻¹ + w⁻¹ + z⁻¹ = 0 := by
    rw [hre] at hi
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, inv_neg] at hi
    linear_combination hi
  rcases fourResidual u v w z hn₁ hn₂ hn₃ hn₄ h₀ h₁ with h | h | h
  · exact ⟨a,u,w, by rw [hre, h.1, h.2]⟩
  · refine ⟨a,u,v, ?_⟩
    rw [hre, h.1, h.2]
    simp only [Multiset.insert_eq_cons, Multiset.cons_swap v (-u)]
  · refine ⟨a,u,v, ?_⟩
    rw [hre, h.1, h.2]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl

/-- A residual pair with nonzero reciprocal sum is determined up to order. -/
theorem residualPair_two (u v u' v' : F) (hu : u ≠ 0) (hv : v ≠ 0)
    (hu' : u' ≠ 0) (hv' : v' ≠ 0) (hs : u + v = u' + v')
    (hi : u⁻¹ + v⁻¹ = u'⁻¹ + v'⁻¹) (hne : u + v ≠ 0) :
    (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  have hp : u*v = u'*v' := by
    have he : (u+v)*(u'*v'-u*v) = 0 := by
      field_simp [hu, hv, hu', hv'] at hi
      linear_combination hi - u*v*hs
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hne)).symm
  have he : (u-u')*(u-v') = 0 := by linear_combination u*hs - hp
  rcases mul_eq_zero.mp he with h | h
  · exact Or.inl ⟨sub_eq_zero.mp h, by linear_combination hs - h⟩
  · exact Or.inr ⟨sub_eq_zero.mp h, by linear_combination hs - h⟩

end FieldPairing

section PairedCount

variable {ι : Type*} [DecidableEq ι]

private def tripleBag (x : Triple ι) : Multiset ι := {x.1, x.2.1, x.2.2}

private def permTriples (x : Triple ι) : Finset (Triple ι) :=
  let (a,b,c) := x
  {(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)}

omit [DecidableEq ι] in
private theorem pairBag_eq_iff (a b x y : ι) :
    ({a,b} : Multiset ι) = {x,y} ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  constructor
  · intro h
    have hx : x ∈ ({a,b} : Multiset ι) := by rw [h]; simp
    simp at hx
    rcases hx with hx | hx
    · subst x
      left
      exact ⟨rfl, by simpa only [Multiset.insert_eq_cons, Multiset.cons_inj_right,
        Multiset.singleton_inj] using h.symm⟩
    · subst x
      right
      have hswap : ({a,b} : Multiset ι) = {b,a} := Multiset.cons_swap a b 0
      rw [hswap] at h
      exact ⟨rfl, by simpa only [Multiset.insert_eq_cons, Multiset.cons_inj_right,
        Multiset.singleton_inj] using h.symm⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · simp only [Multiset.insert_eq_cons]
      exact Multiset.cons_swap _ _ 0

private theorem permTriples_iff (a x : Triple ι) :
    x ∈ permTriples a ↔ tripleBag a = tripleBag x := by
  rcases a with ⟨a,b,c⟩
  rcases x with ⟨x,y,z⟩
  simp only [permTriples, tripleBag, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;>
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add] <;> ac_rfl
  · intro h
    have hx : x ∈ ({a,b,c} : Multiset ι) := by rw [h]; simp
    simp at hx
    rcases hx with hx | hx | hx
    · subst x
      have h' : ({b,c} : Multiset ι) = {y,z} := by
        simpa only [Multiset.insert_eq_cons, Multiset.cons_inj_right] using h
      rcases (pairBag_eq_iff b c y z).mp h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto
    · subst x
      simp only [Multiset.insert_eq_cons, Multiset.cons_swap a b] at h
      have h' : ({a,c} : Multiset ι) = {y,z} := by
        simpa only [Multiset.insert_eq_cons, Multiset.cons_inj_right] using h
      rcases (pairBag_eq_iff a c y z).mp h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto
    · subst x
      have hrotate : ({a,b,c} : Multiset ι) = {c,a,b} := by
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
        ac_rfl
      rw [hrotate] at h
      have h' : ({a,b} : Multiset ι) = {y,z} := by
        simpa only [Multiset.insert_eq_cons, Multiset.cons_inj_right] using h
      rcases (pairBag_eq_iff a b y z).mp h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto

private theorem permTriples_card (a b c : ι) :
    ((permTriples (a,b,c)).card : ℤ) =
      6 - 3 * ((if a=b then 1 else 0) + (if a=c then 1 else 0) + (if b=c then 1 else 0)) +
        4 * (if a=b ∧ b=c then 1 else 0) := by
  by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c <;>
    simp_all [permTriples, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, eq_comm]

variable [Fintype ι]

private def tripleMatches : Type _ :=
  {a : Triple ι × Triple ι // tripleBag a.1 = tripleBag a.2}
private noncomputable instance tripleMatchesFintype : Fintype (tripleMatches (ι := ι)) := by
  classical
  unfold tripleMatches
  infer_instance

private theorem tripleMatches_card :
    (Fintype.card (tripleMatches (ι := ι)) : ℤ) =
      6 * (Fintype.card ι : ℤ)^3 - 9 * (Fintype.card ι : ℤ)^2 + 4 * (Fintype.card ι : ℤ) := by
  let T : Finset (Triple ι × Triple ι) := Finset.univ.filter
    (fun a ↦ tripleBag a.1 = tripleBag a.2)
  have he : Fintype.card (tripleMatches (ι := ι)) = T.card := by
    let e : tripleMatches (ι := ι) ≃ ↥T :=
      { toFun := fun a ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩
        invFun := fun a ↦ ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    simpa using Fintype.card_congr e
  have hcard := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := T)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  have hf (a : Triple ι) : (T.filter (fun b ↦ b.1 = a)).card = (permTriples a).card := by
    have hset : T.filter (fun b ↦ b.1 = a) = {a} ×ˢ permTriples a := by
      ext b
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, permTriples_iff]
      constructor
      · rintro ⟨h,he⟩
        exact ⟨he,he ▸ h⟩
      · rintro ⟨he,h⟩
        exact ⟨he.symm ▸ h,he⟩
    rw [hset, Finset.card_product, Finset.card_singleton, one_mul]
  rw [he, hcard]
  push_cast
  simp_rw [hf, Fintype.sum_prod_type, permTriples_card]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp_rw [Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq, Finset.sum_ite_irrel, ite_and]
  ring

/-- A paired word is encoded by its three positive positions and the two label sequences. -/
abbrev PairedSixCode :=
  {s : Finset (Fin 6) // s ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3} ×
    tripleMatches (ι := ι)

theorem pairedSix_count :
    (Fintype.card (PairedSixCode (ι := ι)) : ℤ) =
      15 * (2 * (Fintype.card ι : ℤ))^3 - 45 * (2 * (Fintype.card ι : ℤ))^2 +
        40 * (2 * (Fintype.card ι : ℤ)) := by
  rw [Fintype.card_prod, Nat.cast_mul, tripleMatches_card]
  simp only [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]
  rw [show Nat.choose 6 3 = 20 by decide]
  norm_num
  ring

end PairedCount

section PairCompletionCorollaries

variable {F : Type*} [Field F]

theorem pair_sums_zero_iff {u v U B : F} (huv : u + v = U)
    (hinv : u⁻¹ + v⁻¹ = B) :
    U = 0 ∧ B = 0 ↔ u = -v := by
  constructor
  · rintro ⟨hU, _⟩
    linear_combination huv + hU
  · intro h
    rw [h, neg_add_cancel] at huv
    rw [h, inv_neg, neg_add_cancel] at hinv
    exact ⟨huv.symm, hinv.symm⟩

theorem pair_product_and_roots {u v U B : F} (hu : u ≠ 0) (hv : v ≠ 0)
    (hU : u + v = U) (hB : u⁻¹ + v⁻¹ = B) (hb : B ≠ 0) :
    u * v = U / B ∧ u ^ 2 - U * u + U / B = 0 ∧ v ^ 2 - U * v + U / B = 0 := by
  have hprod : u * v = U / B := by
    apply (eq_div_iff hb).mpr
    rw [← hB, ← hU]
    field_simp [hu, hv]
    exact add_comm _ _
  refine ⟨hprod, ?_, ?_⟩ <;> rw [← hprod, ← hU] <;> ring

/-- The quartic of a zero-sum quadruple has only even powers. -/
theorem fourResidual_even_polynomial (a b c d : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : a + b + c + d = 0) (hi : a⁻¹ + b⁻¹ + c⁻¹ + d⁻¹ = 0) :
    ∃ A B : F,
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
          (Polynomial.X - Polynomial.C c) * (Polynomial.X - Polynomial.C d) =
        Polynomial.X ^ 4 + Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B := by
  rcases fourResidual a b c d ha hb hc hd hs hi with h | h | h
  · refine ⟨-(a ^ 2 + c ^ 2), a ^ 2 * c ^ 2, ?_⟩
    rw [h.1, h.2]
    simp only [map_neg, map_add, map_mul, map_pow]
    ring
  · refine ⟨-(a ^ 2 + b ^ 2), a ^ 2 * b ^ 2, ?_⟩
    rw [h.1, h.2]
    simp only [map_neg, map_add, map_mul, map_pow]
    ring
  · refine ⟨-(a ^ 2 + b ^ 2), a ^ 2 * b ^ 2, ?_⟩
    rw [h.1, h.2]
    simp only [map_neg, map_add, map_mul, map_pow]
    ring

theorem pairedSix_count_nat {ι : Type*} [DecidableEq ι] [Fintype ι] :
    let d := 2 * Fintype.card ι
    Fintype.card (PairedSixCode (ι := ι)) = 15 * d ^ 3 + 40 * d - 45 * d ^ 2 := by
  let d := 2 * Fintype.card ι
  change Fintype.card (PairedSixCode (ι := ι)) = 15 * d ^ 3 + 40 * d - 45 * d ^ 2
  have he : (Fintype.card (PairedSixCode (ι := ι)) : ℤ)
      + 45 * (d : ℤ)^2 = 15 * (d : ℤ)^3 + 40 * (d : ℤ) := by
    have h := pairedSix_count (ι := ι)
    push_cast [d]
    linarith
  have hn : Fintype.card (PairedSixCode (ι := ι)) + 45 * d ^ 2 =
      15 * d ^ 3 + 40 * d := by exact_mod_cast he
  omega

end PairCompletionCorollaries

end FareyGoldbach.PrimePowerWeilPointwise

namespace FareyGoldbach.PrimePowerWeilPointwise

section PairedWords

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

private abbrev PosMask := ↥((Finset.univ : Finset (Fin 6)).powersetCard 3)

private theorem mask_card (s : PosMask) : s.1.card = 3 :=
  (Finset.mem_powersetCard.mp s.2).2

private theorem mask_compl_card (s : PosMask) : (s.1ᶜ : Finset (Fin 6)).card = 3 := by
  rw [Finset.card_compl, Fintype.card_fin, mask_card s]

private def posOrder (s : PosMask) : Fin 3 ≃o ↥s.1 :=
  s.1.orderIsoOfFin (mask_card s)

private def negOrder (s : PosMask) : Fin 3 ≃o ↥(s.1ᶜ : Finset (Fin 6)) :=
  (s.1ᶜ : Finset (Fin 6)).orderIsoOfFin (mask_compl_card s)

private def tripleAt (x : Triple ι) (i : Fin 3) : ι :=
  if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2

private def atTriple (f : Fin 3 → ι) : Triple ι := (f 0, f 1, f 2)

omit [DecidableEq ι] [Fintype ι] in
private theorem tripleAt_atTriple (f : Fin 3 → ι) (i : Fin 3) :
    tripleAt (atTriple f) i = f i := by
  fin_cases i <;> rfl

omit [DecidableEq ι] [Fintype ι] in
private theorem atTriple_tripleAt (x : Triple ι) : atTriple (tripleAt x) = x := by
  rcases x with ⟨a,b,c⟩
  rfl

/-- The positive index set of the signed word. -/
def wordPositive (f : Fin 6 → Bool × ι) : Finset (Fin 6) :=
  Finset.univ.filter (fun i ↦ (f i).1 = true)

/-- The multiset of labels at a specified subset of the word's positions. -/
def labelsBag (s : Finset (Fin 6)) (f : Fin 6 → Bool × ι) : Multiset ι :=
  ∑ i ∈ s, {(f i).2}

omit [DecidableEq ι] [Fintype ι] in
private theorem labelsBag_card (s : Finset (Fin 6)) (f : Fin 6 → Bool × ι) :
    (labelsBag s f).card = s.card := by
  induction s using Finset.induction_on with
  | empty => simp [labelsBag]
  | insert a s ha ih =>
      unfold labelsBag at ih ⊢
      rw [Finset.sum_insert ha, Multiset.card_add, Multiset.card_singleton, ih,
        Finset.card_insert_of_notMem ha, Nat.add_comm]

omit [DecidableEq ι] [Fintype ι] in
private theorem labelsBag_extract (s : Finset (Fin 6)) (hs : s.card = 3)
    (f : Fin 6 → Bool × ι) :
    labelsBag s f = tripleBag (atTriple (fun i ↦ (f (s.orderIsoOfFin hs i)).2)) := by
  unfold labelsBag
  rw [← Finset.sum_coe_sort]
  let h : Fin 3 ≃ ↥s := (s.orderIsoOfFin hs).toEquiv
  rw [← Equiv.sum_comp h]
  change (∑ i : Fin 3, ({(f (s.orderIsoOfFin hs i)).2} : Multiset ι)) = _
  simp only [Fin.sum_univ_three, tripleBag, atTriple, Multiset.insert_eq_cons,
    ← Multiset.singleton_add, add_assoc]

/-- A signed word is paired if the positive and negative label multisets agree. -/
def SignedPairedWord :=
  { f : Fin 6 → Bool × ι // labelsBag (wordPositive f) f = labelsBag (wordPositive f)ᶜ f }

omit [DecidableEq ι] [Fintype ι] in
private theorem wordPositive_card (w : SignedPairedWord (ι := ι)) :
    (wordPositive w.1).card = 3 := by
  have h := congrArg Multiset.card w.2
  rw [labelsBag_card, labelsBag_card, Finset.card_compl, Fintype.card_fin] at h
  omega

private def encodeWord (w : PairedSixCode (ι := ι)) (i : Fin 6) : Bool × ι :=
  if h : i ∈ w.1.1 then (true, tripleAt w.2.1.1 ((posOrder w.1).symm ⟨i,h⟩))
  else (false, tripleAt w.2.1.2 ((negOrder w.1).symm ⟨i,Finset.mem_compl.mpr h⟩))

omit [DecidableEq ι] [Fintype ι] in
private theorem encodeWord_mask (w : PairedSixCode (ι := ι)) :
    wordPositive (encodeWord w) = w.1.1 := by
  ext i
  rw [wordPositive, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  by_cases hi : i ∈ w.1.1 <;> simp [encodeWord, hi]

omit [DecidableEq ι] [Fintype ι] in
private theorem encodeWord_pos (w : PairedSixCode (ι := ι)) (i : Fin 3) :
    encodeWord w (posOrder w.1 i) = (true, tripleAt w.2.1.1 i) := by
  have h := (posOrder w.1 i).2
  simp [encodeWord, h]

omit [DecidableEq ι] [Fintype ι] in
private theorem encodeWord_neg (w : PairedSixCode (ι := ι)) (i : Fin 3) :
    encodeWord w (negOrder w.1 i) = (false, tripleAt w.2.1.2 i) := by
  have h := Finset.mem_compl.mp (negOrder w.1 i).2
  simp [encodeWord, h]

private def wordOfCode (w : PairedSixCode (ι := ι)) : SignedPairedWord (ι := ι) :=
  ⟨encodeWord w, by
    rw [encodeWord_mask, labelsBag_extract w.1.1 (mask_card w.1),
      labelsBag_extract (w.1.1ᶜ) (mask_compl_card w.1)]
    change tripleBag (atTriple (fun i ↦ (encodeWord w (posOrder w.1 i)).2)) =
      tripleBag (atTriple (fun i ↦ (encodeWord w (negOrder w.1 i)).2))
    simpa only [encodeWord_pos, encodeWord_neg, atTriple_tripleAt, Prod.snd] using w.2.2⟩

private theorem wordOfCode_injective : Function.Injective (wordOfCode (ι := ι)) := by
  rintro ⟨s,t⟩ ⟨s',t'⟩ he
  have heq := congrArg Subtype.val he
  have hs : s = s' := Subtype.ext (by
    simpa only [wordOfCode, encodeWord_mask] using congrArg wordPositive heq)
  subst s'
  have htu : t = t' := by
    apply Subtype.ext
    apply Prod.ext
    · have ht : tripleAt t.1.1 = tripleAt t'.1.1 := by
        funext i
        have h := congrFun heq (posOrder s i)
        change encodeWord (s,t) (posOrder s i) = encodeWord (s,t') (posOrder s i) at h
        rw [encodeWord_pos (s,t), encodeWord_pos (s,t')] at h
        exact congrArg Prod.snd h
      simpa only [atTriple_tripleAt] using congrArg atTriple ht
    · have ht : tripleAt t.1.2 = tripleAt t'.1.2 := by
        funext i
        have h := congrFun heq (negOrder s i)
        change encodeWord (s,t) (negOrder s i) = encodeWord (s,t') (negOrder s i) at h
        rw [encodeWord_neg (s,t), encodeWord_neg (s,t')] at h
        exact congrArg Prod.snd h
      simpa only [atTriple_tripleAt] using congrArg atTriple ht
  exact Prod.ext rfl htu

private theorem wordOfCode_surjective : Function.Surjective (wordOfCode (ι := ι)) := by
  intro w
  let s : PosMask := ⟨wordPositive w.1,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, wordPositive_card w⟩⟩
  let a := atTriple (fun i ↦ (w.1 (posOrder s i)).2)
  let b := atTriple (fun i ↦ (w.1 (negOrder s i)).2)
  have hab : tripleBag a = tripleBag b := by
    change tripleBag (atTriple (fun i ↦ (w.1 (s.1.orderIsoOfFin (mask_card s) i)).2)) =
      tripleBag (atTriple (fun i ↦ (w.1 ((s.1ᶜ).orderIsoOfFin (mask_compl_card s) i)).2))
    rw [← labelsBag_extract, ← labelsBag_extract]
    exact w.2
  refine ⟨(s,⟨(a,b),hab⟩), Subtype.ext ?_⟩
  funext i
  by_cases hi : i ∈ s.1
  · let j := (posOrder s).symm ⟨i,hi⟩
    have hj : ((posOrder s) j).1 = i := congrArg Subtype.val ((posOrder s).apply_symm_apply _)
    have hsign : (w.1 i).1 = true := (Finset.mem_filter.mp hi).2
    change encodeWord (s,⟨(a,b),hab⟩) i = w.1 i
    rw [← hj, encodeWord_pos]
    simp only [a, tripleAt_atTriple]
    exact Prod.ext (by rw [hj]; exact hsign.symm) rfl
  · let j := (negOrder s).symm ⟨i,Finset.mem_compl.mpr hi⟩
    have hj : ((negOrder s) j).1 = i := congrArg Subtype.val ((negOrder s).apply_symm_apply _)
    have hsign : (w.1 i).1 = false := by
      rcases h : (w.1 i).1 with _ | _
      · rfl
      · exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim
    change encodeWord (s,⟨(a,b),hab⟩) i = w.1 i
    rw [← hj, encodeWord_neg]
    simp only [b, tripleAt_atTriple]
    exact Prod.ext (by rw [hj]; exact hsign.symm) rfl

/-- The paired code counts the actual ordered signed words, with no choice of ordering left implicit. -/
noncomputable def pairedSixCodeEquivWord :
    PairedSixCode (ι := ι) ≃ SignedPairedWord (ι := ι) :=
  Equiv.ofBijective wordOfCode ⟨wordOfCode_injective, wordOfCode_surjective⟩

noncomputable instance signedPairedWordFintype : Fintype (SignedPairedWord (ι := ι)) :=
  Fintype.ofEquiv (PairedSixCode (ι := ι)) pairedSixCodeEquivWord

theorem pairedSignedWord_count :
    (Fintype.card (SignedPairedWord (ι := ι)) : ℤ) =
      15 * (2 * (Fintype.card ι : ℤ))^3 - 45 * (2 * (Fintype.card ι : ℤ))^2 +
        40 * (2 * (Fintype.card ι : ℤ)) := by
  exact (congrArg Int.ofNat (Fintype.card_congr pairedSixCodeEquivWord)).symm.trans pairedSix_count

end PairedWords

end FareyGoldbach.PrimePowerWeilPointwise

namespace FareyGoldbach.PrimePowerWeilPointwise

/-! ## Block 2. Stationary phase and quotient coordinates -/


section LiftLattice

theorem liftLinear {R : Type*} [CommRing R] {c z s t r ri : R}
    (hr : r * ri = 1) (hs : c * z ^ 2 = s) (hn : (z - t * r) ^ 2 = 0) :
    (2 * c * t) * z = c * t ^ 2 * r + s * ri := by
  calc
    (2 * c * t) * z = (2 * c * t) * z * (r * ri) := by rw [hr, mul_one]
    _ = (c * t ^ 2 * r ^ 2 + c * z ^ 2) * ri := by
      linear_combination -c * ri * hn
    _ = c * t ^ 2 * r * (r * ri) + (c * z ^ 2) * ri := by ring
    _ = c * t ^ 2 * r + s * ri := by rw [hr, mul_one, hs]

theorem orbitLinear {R ι : Type*} [CommRing R] [Fintype ι]
    {c t : R} {r ri z s : ι → R}
    (hr : ∀ i, r i * ri i = 1) (hs : ∀ i, c * z i ^ 2 = s i)
    (hn : ∀ i, (z i - t * r i) ^ 2 = 0) (hR : ∑ i, r i = 0) :
    (2 * c * t) * (∑ i, z i) = ∑ i, s i * ri i := by
  classical
  calc
    (2 * c * t) * (∑ i, z i) = ∑ i, (2 * c * t) * z i := Finset.mul_sum ..
    _ = ∑ i, (c * t ^ 2 * r i + s i * ri i) :=
      Finset.sum_congr rfl fun i _ => liftLinear (hr i) (hs i) (hn i)
    _ = ∑ i, s i * ri i := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hR, mul_zero, zero_add]

theorem orbitLinear_zmod_iff {p : ℕ} {ι : Type*} [Fintype ι]
    {c t : ZMod (p ^ 2)} {r ri z s : ι → ZMod (p ^ 2)}
    (hr : ∀ i, r i * ri i = 1) (hs : ∀ i, c * z i ^ 2 = s i)
    (hn : ∀ i, (z i - t * r i) ^ 2 = 0) (hR : ∑ i, r i = 0)
    (hu : IsUnit (2 * c * t)) :
    (∑ i, z i) = 0 ↔ (∑ i, s i * ri i) = 0 := by
  have hlin := orbitLinear hr hs hn hR
  constructor
  · intro hz
    rw [← hlin, hz, mul_zero]
  · intro h
    have h0 := hlin.trans h
    exact hu.mul_right_eq_zero.mp h0

/-- Oddness provides the factor-two unit in the depth-two orbital reduction. -/
theorem orbitLinear_odd_prime_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {ι : Type*} [Fintype ι] {c t : ZMod (p ^ 2)} {r ri z s : ι → ZMod (p ^ 2)}
    (hr : ∀ i, r i * ri i = 1) (hs : ∀ i, c * z i ^ 2 = s i)
    (hn : ∀ i, (z i - t * r i) ^ 2 = 0) (hR : ∑ i, r i = 0)
    (hc : IsUnit c) (ht : IsUnit t) :
    (∑ i, z i) = 0 ↔ (∑ i, s i * ri i) = 0 := by
  have hnot : ¬p ∣ 2 := fun h =>
    hp ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left (Fact.out : p.Prime).ne_one)
  have htwo : IsUnit (2 : ZMod (p ^ 2)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by decide : 0 < 2)).mpr hnot
  exact orbitLinear_zmod_iff hr hs hn hR ((htwo.mul hc).mul ht)

def orbitKernel (p : ℕ) (β : Fin 6 → ZMod p) : AddSubgroup (Fin 6 → ℤ) where
  carrier := {x | ∑ i, (x i : ZMod p) * β i = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (∑ i, ((x i + y i : ℤ) : ZMod p) * β i) = 0
    change (∑ i, (x i : ZMod p) * β i) = 0 at hx
    change (∑ i, (y i : ZMod p) * β i) = 0 at hy
    simp only [Int.cast_add, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
  neg_mem' {x} hx := by
    change (∑ i, ((-x i : ℤ) : ZMod p) * β i) = 0
    simp only [Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
    rw [hx, neg_zero]

def constantDirection : Fin 6 → ℤ := fun _ => 1

theorem constantDirection_mem_orbitKernel (p : ℕ) (β : Fin 6 → ZMod p)
    (hβ : ∑ i, β i = 0) : constantDirection ∈ orbitKernel p β := by
  change (∑ i, ((constantDirection i : ℤ) : ZMod p) * β i) = 0
  simpa [constantDirection] using hβ

def differenceMap : (Fin 6 → ℤ) →ₗ[ℤ] (Fin 5 → ℤ) where
  toFun x i := x i.succ - x 0
  map_add' x y := by
    ext i
    change x i.succ + y i.succ - (x 0 + y 0) = (x i.succ - x 0) + (y i.succ - y 0)
    ring
  map_smul' a x := by
    ext i
    change a * x i.succ - a * x 0 = a * (x i.succ - x 0)
    ring

theorem differenceMap_ker_iff (x : Fin 6 → ℤ) :
    x ∈ differenceMap.ker ↔ ∃ a : ℤ, x = fun _ => a := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hx
    refine ⟨x 0, funext fun j => ?_⟩
    refine Fin.cases rfl (fun i => ?_) j
    have hi := congrFun hx i
    change x i.succ - x 0 = 0 at hi
    exact sub_eq_zero.mp hi
  · rintro ⟨a, rfl⟩
    ext i
    exact sub_self a

def quotientCoordinates : (Fin 6 → ℤ) ≃ ℤ × (Fin 5 → ℤ) where
  toFun x := (x 0, differenceMap x)
  invFun y := Fin.cons y.1 (fun i => y.2 i + y.1)
  left_inv x := by
    funext i
    refine Fin.cases (by simp) (fun j => ?_) i
    change (x j.succ - x 0) + x 0 = x j.succ
    ring
  right_inv y := by
    apply Prod.ext
    · simp
    · funext j
      change y.2 j + y.1 - y.1 = y.2 j
      ring

def quotientMatrix : Matrix (Fin 6) (Fin 6) ℤ :=
  fun i j => if i = j then 1 else if j = 0 then -1 else 0

theorem quotientMatrix_mulVec (x : Fin 6 → ℤ) :
    quotientMatrix *ᵥ x = Fin.cons (quotientCoordinates x).1 (quotientCoordinates x).2 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [quotientMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      quotientCoordinates]
  · rw [Fin.cons_succ]
    fin_cases j <;>
      norm_num [quotientMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        quotientCoordinates, differenceMap] <;> ring

theorem quotientMatrix_det : quotientMatrix.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [quotientMatrix]
  · intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hj : j ≠ 0 := (ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij))
    simp [quotientMatrix, hne, hj]

end LiftLattice

/-! ## Block 3. Height and saving exponents -/

section HeightBalances

private theorem height_rpow_nat_mul (p a : ℝ) (n : ℕ) (hp : 0 ≤ p) :
    (p ^ a) ^ n = p ^ (a * (n : ℝ)) := by
  rw [Real.rpow_mul hp, Real.rpow_natCast]

private theorem height_rpow_ratio (p a : ℝ) (hp : 0 < p) :
    p / p ^ a = p ^ (1 - a) := by
  rw [Real.rpow_sub hp, Real.rpow_one]

theorem sixDimensionalBalance (p : ℝ) (hp : 0 < p) :
    let h := p ^ (-1 / 4 : ℝ)
    p ^ 3 * h ^ (-3 : ℝ) = p ^ (15 / 4 : ℝ) ∧ p ^ 4 * h = p ^ (15 / 4 : ℝ) := by
  dsimp only
  constructor
  · rw [← Real.rpow_mul hp.le, ← Real.rpow_natCast p 3, ← Real.rpow_add hp]
    norm_num
  · rw [← Real.rpow_natCast p 4, ← Real.rpow_add hp]
    norm_num

theorem fiveDimensionalBalance (p : ℝ) (hp : 0 < p) :
    let H := p ^ (3 / 4 : ℝ)
    (p / H) ^ 2 * p ^ 3 = p ^ (7 / 2 : ℝ) ∧
      (p / H) ^ 2 * H ^ 4 = p ^ (7 / 2 : ℝ) := by
  dsimp only
  rw [height_rpow_ratio p _ hp]
  constructor
  · rw [height_rpow_nat_mul p _ 2 hp.le, ← Real.rpow_natCast p 3, ← Real.rpow_add hp]
    norm_num
  · rw [height_rpow_nat_mul p _ 2 hp.le, height_rpow_nat_mul p _ 4 hp.le, ← Real.rpow_add hp]
    norm_num

theorem lowHeightEstimate (p H : ℝ) (hp : 0 < p) (hH : 0 < H)
    (hupper : H ≤ p ^ (2 / 3 : ℝ)) :
    (p / H) ^ 2 * H ^ 4 ≤ p ^ (10 / 3 : ℝ) := by
  calc
    (p / H) ^ 2 * H ^ 4 = p ^ 2 * H ^ 2 := by
      field_simp [ne_of_gt hH]
    _ ≤ p ^ 2 * (p ^ (2 / 3 : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH.le hupper _) (sq_nonneg p)
    _ = p ^ (10 / 3 : ℝ) := by
      rw [height_rpow_nat_mul p _ 2 hp.le, ← Real.rpow_natCast p 2, ← Real.rpow_add hp]
      norm_num

theorem middleHeightEstimate (p H : ℝ) (hp : 1 ≤ p)
    (hlo : p ^ (2 / 3 : ℝ) ≤ H) (hhi : H ≤ p ^ (4 / 5 : ℝ)) :
    p * H ^ 3 + p ^ 4 / H ≤ 2 * p ^ (17 / 5 : ℝ) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpow0 : 0 < p ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hp0 _
  have hH0 : 0 < H := lt_of_lt_of_le hpow0 hlo
  have hleft : p * H ^ 3 ≤ p ^ (17 / 5 : ℝ) := by
    calc
      p * H ^ 3 ≤ p * (p ^ (4 / 5 : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH0.le hhi _) hp0.le
      _ = p ^ ((1 : ℝ) + (4 / 5 : ℝ) * 3) := by
        rw [Real.rpow_add hp0, Real.rpow_one, height_rpow_nat_mul p _ 3 hp0.le]
        norm_num
      _ = p ^ (17 / 5 : ℝ) := by norm_num
  have hright : p ^ 4 / H ≤ p ^ (17 / 5 : ℝ) := by
    calc
      p ^ 4 / H ≤ p ^ 4 / p ^ (2 / 3 : ℝ) :=
        div_le_div_of_nonneg_left (pow_nonneg hp0.le _) hpow0 hlo
      _ = p ^ (10 / 3 : ℝ) := by
        rw [← Real.rpow_natCast p 4, ← Real.rpow_sub hp0]
        norm_num
      _ ≤ p ^ (17 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
  linarith

theorem highHeightEstimate (p H : ℝ) (hp : 0 < p)
    (hlo : p ^ (4 / 5 : ℝ) ≤ H) :
    p ^ 5 / H ^ 2 ≤ p ^ (17 / 5 : ℝ) := by
  have hpow0 : 0 < p ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos hp _
  calc
    p ^ 5 / H ^ 2 ≤ p ^ 5 / (p ^ (4 / 5 : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_left (pow_nonneg hp.le _) (pow_pos hpow0 _)
        (pow_le_pow_left₀ hpow0.le hlo _)
    _ = p ^ (17 / 5 : ℝ) := by
      rw [height_rpow_nat_mul p _ 2 hp.le, ← Real.rpow_natCast p 5, ← Real.rpow_sub hp]
      norm_num

theorem pointwiseSavingRpow (p η : ℝ) (hp : 0 < p) :
    p ^ (1 / 3 : ℝ) * (p ^ 4) ^ (1 / 18 : ℝ) * (p ^ (4 - η)) ^ (1 / 9 : ℝ) =
      p ^ (1 - η / 9) := by
  rw [← Real.rpow_natCast p 4, ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le,
    ← Real.rpow_add hp, ← Real.rpow_add hp]
  congr 1
  ring

theorem pointwiseSavingExponents :
    (4 - 15 / 4 : ℝ) / 9 = 1 / 36 ∧
      (4 - 7 / 2 : ℝ) / 9 = 1 / 18 ∧
      (4 - 17 / 5 : ℝ) / 9 = 1 / 15 := by
  norm_num

end HeightBalances

end FareyGoldbach.PrimePowerWeilPointwise

namespace FareyGoldbach.PrimePowerWeilPointwise

/-! ## Block 4. Finite Hölder and the counting norm -/


open scoped BigOperators

/-! ### Finite pairing bounds by cubic Hölder and the third additive energy -/

structure PerfectPairing (A : Type*) [AddCommGroup A] [Fintype A] [DecidableEq A] where
  ker : A → A → ℂ
  add_left : ∀ x y t, ker (x + y) t = ker x t * ker y t
  add_right : ∀ x y t, ker x (y + t) = ker x y * ker x t
  norm_one : ∀ x y, ‖ker x y‖ = 1
  ortho : ∀ x y, (∑ t, ker x t * star (ker y t)) =
    if x = y then (Fintype.card A : ℂ) else 0

theorem weighted_cubic_holder {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, w i * a i) ^ 3 ≤ (∑ i ∈ s, w i) ^ 2 * (∑ i ∈ s, w i * a i ^ 3) := by
  let W := ∑ i ∈ s, w i
  have hW0 : 0 ≤ W := Finset.sum_nonneg hw
  by_cases hW : W = 0
  · have hz (i : ι) (hi : i ∈ s) : w i = 0 := by
      have hle : w i ≤ W := Finset.single_le_sum hw hi
      linarith [hw i hi]
    have hza : (∑ i ∈ s, w i * a i) = 0 :=
      Finset.sum_eq_zero (fun i hi => by rw [hz i hi, zero_mul])
    rw [hza]
    change (0 : ℝ) ^ 3 ≤ W ^ 2 * _
    rw [hW]
    simp
  have hWp : 0 < W := lt_of_le_of_ne hW0 (Ne.symm hW)
  have hsum : (∑ i ∈ s, w i / W) = 1 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hW
  have hj := Real.pow_arith_mean_le_arith_mean_pow s (fun i => w i / W) a
    (fun i hi => div_nonneg (hw i hi) hW0) hsum ha 3
  have hscale (g : ι → ℝ) : (∑ i ∈ s, w i / W * g i) = (∑ i ∈ s, w i * g i) / W := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  change (∑ i ∈ s, w i / W * a i) ^ 3 ≤ ∑ i ∈ s, w i / W * (fun j => a j ^ 3) i at hj
  rw [hscale, hscale, div_pow] at hj
  change _ ≤ W ^ 2 * _
  calc
    _ ≤ ((∑ i ∈ s, w i * a i ^ 3) / W) * W ^ 3 :=
      (div_le_iff₀ (pow_pos hWp 3)).mp hj
    _ = _ := by field_simp [hW]

theorem pointwise_ofRealHom_apply (r : ℝ) : Complex.ofRealHom r = (r : ℂ) := rfl

section PairingProofs
variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

def pairingFourier (B : PerfectPairing A) (S : Finset A) (f : A → ℂ) (y : A) : ℂ :=
  ∑ x ∈ S, f x * B.ker x y

def tripleMass (S : Finset A) (f : A → ℂ) (x : A) : ℂ :=
  ∑ t ∈ (S ×ˢ (S ×ˢ S)).filter (fun a : A × (A × A) => a.1 + a.2.1 + a.2.2 = x),
    f t.1 * f t.2.1 * f t.2.2

omit [Fintype A] in
theorem tripleMass_norm_le (S : Finset A) (f : A → ℂ) (hf : ∀ x ∈ S, ‖f x‖ ≤ 1) (g : A) :
    ‖tripleMass S f g‖ ≤ (tripleRep S g : ℝ) := by
  unfold tripleMass tripleRep triples tripleSum
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ (S ×ˢ (S ×ˢ S)).filter (fun a : A × (A × A) => a.1 + a.2.1 + a.2.2 = g), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro ⟨x, y, z⟩ ht
      have ht' := (Finset.mem_filter.mp ht).1
      obtain ⟨hx, hy, hz⟩ := (by simpa only [Finset.mem_product] using ht' : x ∈ S ∧ y ∈ S ∧ z ∈ S)
      simp only [norm_mul]
      calc
        _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (hf x hx) (hf y hy) (norm_nonneg _) zero_le_one)
          (hf z hz) (norm_nonneg _) (by positivity)
        _ = _ := by norm_num
    _ = _ := by simp

theorem tripleRep_sum_cast (S : Finset A) :
    (∑ g : A, (tripleRep S g : ℝ)) = (S.card : ℝ) ^ 3 := by
  have h := Finset.card_eq_sum_card_fiberwise (f := tripleSum (A := A))
    (s := triples S) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have hNat : (∑ g : A, tripleRep S g) = S.card ^ 3 := calc
    _ = (triples S).card := h.symm
    _ = _ := by simp [triples, Finset.card_product, pow_succ, mul_assoc]
  exact_mod_cast hNat

theorem multiplicative_kernel_cube (K : A → ℂ) (hK : ∀ x y, K (x + y) = K x * K y)
    (S : Finset A) (f : A → ℂ) :
    (∑ x ∈ S, f x * K x) ^ 3 = ∑ g : A, tripleMass S f g * K g := by
  calc
    (∑ x ∈ S, f x * K x) ^ 3 =
        ∑ a ∈ S ×ˢ (S ×ˢ S), (f a.1 * f a.2.1 * f a.2.2) *
          K (a.1 + a.2.1 + a.2.2) := by
      rw [pow_succ, pow_two, Finset.sum_mul_sum, Finset.sum_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_product, hK]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro t ht
      ring
    _ = ∑ g, tripleMass S f g * K g := by
      simp_rw [tripleMass, Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      simp

theorem pairing_fourier_cube (B : PerfectPairing A) (S : Finset A) (f : A → ℂ) (y : A) :
    pairingFourier B S f y ^ 3 = ∑ g : A, tripleMass S f g * B.ker g y :=
  multiplicative_kernel_cube (fun x => B.ker x y) (fun x z => B.add_left x z y) S f

theorem pairing_parseval_complex (B : PerfectPairing A) (f : A → ℂ) :
    (∑ t : A, pairingFourier B Finset.univ f t * star (pairingFourier B Finset.univ f t)) =
      (Fintype.card A : ℂ) * ∑ x : A, f x * star (f x) := by
  calc
    _ = ∑ t : A, ∑ y : A, ∑ x : A, (f x * star (f y)) *
        (B.ker x t * star (B.ker y t)) := by
      simp only [pairingFourier, star_sum, Finset.mul_sum, Finset.sum_mul, star_mul]
      apply Finset.sum_congr rfl
      intro t ht
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = ∑ y : A, ∑ x : A, (f x * star (f y)) *
        (∑ t : A, B.ker x t * star (B.ker y t)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [B.ortho, mul_ite, mul_zero]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ y)]
      ring

theorem norm_sq_cast_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  change ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem pairing_parseval (B : PerfectPairing A) (f : A → ℂ) :
    (∑ t : A, ‖pairingFourier B Finset.univ f t‖ ^ 2) =
      (Fintype.card A : ℝ) * ∑ x : A, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  change (Complex.ofRealHom (∑ t : A, ‖pairingFourier B Finset.univ f t‖ ^ 2)) =
    Complex.ofRealHom ((Fintype.card A : ℝ) * ∑ x : A, ‖f x‖ ^ 2)
  rw [map_mul, map_sum, map_sum]
  simpa only [pointwise_ofRealHom_apply, norm_sq_cast_eq_mul_star, Complex.ofReal_natCast]
    using pairing_parseval_complex B f

theorem pointwise_fourier_sixth_le_energy3
    (B : PerfectPairing A) (S : Finset A) (f : A → ℂ) (hf : ∀ x ∈ S, ‖f x‖ ≤ 1) :
    (∑ t : A, ‖pairingFourier B S f t‖ ^ 6) ≤ (Fintype.card A : ℝ) * (energy3 S : ℝ) := by
  calc
    _ = ∑ t : A, ‖pairingFourier B Finset.univ (tripleMass S f) t‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [show 6 = 3 * 2 by decide, pow_mul, ← norm_pow, pairing_fourier_cube]
      rfl
    _ = (Fintype.card A : ℝ) * ∑ g : A, ‖tripleMass S f g‖ ^ 2 := pairing_parseval B _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simp only [energy3, Nat.cast_sum, Nat.cast_pow]
      exact Finset.sum_le_sum fun g _ => pow_le_pow_left₀ (norm_nonneg _) (tripleMass_norm_le S f hf g) _


def cubeRotation (z : ℂ) : ℂ := (((‖z‖ : ℝ) : ℂ) / z) ^ 3

theorem cubeRotation_norm_le (z : ℂ) : ‖cubeRotation z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz, cubeRotation]
  · rw [cubeRotation, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz), one_pow]

theorem cubeRotation_mul_cube (z : ℂ) :
    cubeRotation z * z ^ 3 = ((‖z‖ ^ 3 : ℝ) : ℂ) := by
  by_cases hz : z = 0
  · simp [hz, cubeRotation]
  · rw [cubeRotation, ← mul_pow, div_mul_cancel₀ _ hz, Complex.ofReal_pow]

def pairingSum (B : PerfectPairing A) (S T : Finset A) (f g : A → ℂ) : ℂ :=
  ∑ x ∈ S, ∑ y ∈ T, f x * g y * B.ker x y

theorem flat_pairing_ninth (B : PerfectPairing A) (S T : Finset A) (f g : A → ℂ)
    (hf : ∀ x ∈ S, ‖f x‖ ≤ 1) (hg : ∀ y ∈ T, ‖g y‖ ≤ 1) :
    ‖pairingSum B S T f g‖ ^ 9 ≤
      (S.card : ℝ) ^ 6 * (T.card : ℝ) ^ 6 *
        Real.sqrt ((Fintype.card A : ℝ) * (energy3 S : ℝ)) * Real.sqrt (energy3 T : ℝ) := by
  let U (x : A) := ∑ y ∈ T, g y * B.ker x y
  let ρ (x : A) := cubeRotation (U x)
  let F := pairingFourier B S ρ
  have hρ (x : A) : ‖ρ x‖ ≤ 1 := cubeRotation_norm_le _
  have hsum : pairingSum B S T f g = ∑ x ∈ S, f x * U x := by
    unfold pairingSum U
    simp_rw [Finset.mul_sum, mul_assoc]
  have hq : ‖pairingSum B S T f g‖ ≤ ∑ x ∈ S, ‖U x‖ := by
    rw [hsum]
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro x hx
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf x hx)
  have hfirst : ‖pairingSum B S T f g‖ ^ 3 ≤
      (S.card : ℝ) ^ 2 * ∑ x ∈ S, ‖U x‖ ^ 3 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) hq 3).trans
    simpa using weighted_cubic_holder S (fun _ => 1) (fun x => ‖U x‖)
      (fun _ _ => zero_le_one) (fun _ _ => norm_nonneg _)
  have hphase : ((∑ x ∈ S, ‖U x‖ ^ 3 : ℝ) : ℂ) =
      ∑ y : A, tripleMass T g y * F y := by
    calc
      _ = ∑ x ∈ S, ρ x * U x ^ 3 := by
        rw [← pointwise_ofRealHom_apply, map_sum]
        simp_rw [pointwise_ofRealHom_apply, ← cubeRotation_mul_cube]
        rfl
      _ = ∑ x ∈ S, ∑ y : A, ρ x * (tripleMass T g y * B.ker x y) := by
        apply Finset.sum_congr rfl
        intro x hx
        have h := multiplicative_kernel_cube (B.ker x) (B.add_right x) T g
        change U x ^ 3 = _ at h
        rw [h, Finset.mul_sum]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y hy
        unfold F pairingFourier
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        ring
  have hsum2 : (∑ x ∈ S, ‖U x‖ ^ 3) ≤
      ∑ y : A, (tripleRep T y : ℝ) * ‖F y‖ := by
    calc
      _ = ‖((∑ x ∈ S, ‖U x‖ ^ 3 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg]
        positivity
      _ = ‖∑ y : A, tripleMass T g y * F y‖ := congrArg norm hphase
      _ ≤ _ := by
        refine (norm_sum_le _ _).trans ?_
        apply Finset.sum_le_sum
        intro y hy
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (tripleMass_norm_le T g hg y) (norm_nonneg _)
  have hsecond := weighted_cubic_holder Finset.univ (fun y : A => (tripleRep T y : ℝ)) (fun y => ‖F y‖)
    (fun _ _ => Nat.cast_nonneg _) (fun _ _ => norm_nonneg _)
  rw [tripleRep_sum_cast] at hsecond
  have hfinal : (∑ y : A, (tripleRep T y : ℝ) * ‖F y‖ ^ 3) ≤
      Real.sqrt ((Fintype.card A : ℝ) * (energy3 S : ℝ)) * Real.sqrt (energy3 T : ℝ) := by
    have hc := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun y : A => (tripleRep T y : ℝ))
      (fun y => ‖F y‖ ^ 3)
    rw [show (∑ y : A, (tripleRep T y : ℝ) ^ 2) = (energy3 T : ℝ) by simp [energy3]] at hc
    simp_rw [← pow_mul, show 3 * 2 = 6 by decide] at hc
    rw [mul_comm]
    exact hc.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (pointwise_fourier_sixth_le_energy3 B S ρ (fun x _ => hρ x))) (Real.sqrt_nonneg _))
  calc
    _ = (‖pairingSum B S T f g‖ ^ 3) ^ 3 := by ring
    _ ≤ ((S.card : ℝ) ^ 2 * ∑ x ∈ S, ‖U x‖ ^ 3) ^ 3 := pow_le_pow_left₀ (by positivity) hfirst _
    _ = (S.card : ℝ) ^ 6 * (∑ x ∈ S, ‖U x‖ ^ 3) ^ 3 := by ring
    _ ≤ (S.card : ℝ) ^ 6 * (∑ y : A, (tripleRep T y : ℝ) * ‖F y‖) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum2 _) (by positivity)
    _ ≤ (S.card : ℝ) ^ 6 * ((T.card : ℝ) ^ 3) ^ 2 *
          (∑ y : A, (tripleRep T y : ℝ) * ‖F y‖ ^ 3) := by
       rw [mul_assoc]
       exact mul_le_mul_of_nonneg_left hsecond (by positivity)
    _ ≤ _ := by
      rw [← pow_mul, show 3 * 2 = 6 by decide, mul_assoc ((S.card : ℝ)^6 * (T.card : ℝ)^6)]
      exact mul_le_mul_of_nonneg_left hfinal (by positivity)


theorem flat_normalized_pairing_ninth (B : PerfectPairing A) (S : Finset A) (hS : S.Nonempty)
    (f g : A → ℂ) (hf : ∀ x ∈ S, ‖f x‖ ≤ 1) (hg : ∀ y ∈ S, ‖g y‖ ≤ 1) :
    ‖pairingSum B S S f g / (S.card : ℂ) ^ 2‖ ^ 9 ≤
      Real.sqrt (Fintype.card A : ℝ) * (energy3 S : ℝ) / (S.card : ℝ) ^ 6 := by
  have hd : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hS).ne'
  have h := flat_pairing_ninth B S S f g hf hg
  rw [norm_div, norm_pow, Complex.norm_natCast, div_pow]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  calc
    _ = (((S.card : ℝ) ^ 6 * (S.card : ℝ) ^ 6) * Real.sqrt (Fintype.card A : ℝ) *
          (Real.sqrt (energy3 S : ℝ) * Real.sqrt (energy3 S : ℝ))) / ((S.card : ℝ) ^ 2) ^ 9 := by ring
    _ = _ := by
      rw [← pow_two (Real.sqrt (energy3 S : ℝ)), Real.sq_sqrt (Nat.cast_nonneg _)]
      field_simp [hd]

end PairingProofs

def pointwiseRoot (n : ℕ) (x : ℝ) : ℝ := x ^ (1 / (n : ℝ))

theorem pointwiseRoot_nonneg_of_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ pointwiseRoot n x := Real.rpow_nonneg hx _

theorem pointwiseRoot_pos (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < pointwiseRoot n x := Real.rpow_pos_of_pos hx _

theorem pointwiseRoot_pow {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    (pointwiseRoot n x) ^ n = x := by
  unfold pointwiseRoot
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn), Real.rpow_one]

theorem pointwiseRoot_mono (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    pointwiseRoot n x ≤ pointwiseRoot n y :=
  Real.rpow_le_rpow hx hxy (by positivity)

def pointwiseHolderConstant : ℝ := (2 * 512 ^ 2) ^ 9

section ArbitraryHolder

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

theorem flat_pairing_root_ambient (B : PerfectPairing A) {V S T : Finset A}
    (hS : S ⊆ V) (hT : T ⊆ V) (f g : A → ℂ)
    (hf : ∀ x ∈ S, ‖f x‖ ≤ 1) (hg : ∀ y ∈ T, ‖g y‖ ≤ 1) :
    ‖pairingSum B S T f g‖ ≤
      (pointwiseRoot 6 (S.card : ℝ)) ^ 4 * (pointwiseRoot 6 (T.card : ℝ)) ^ 4 *
      pointwiseRoot 9 (Real.sqrt (Fintype.card A : ℝ) * (energy3 V : ℝ)) := by
  have hS0 := pointwiseRoot_nonneg_of_nonneg 6 (Nat.cast_nonneg S.card)
  have hT0 := pointwiseRoot_nonneg_of_nonneg 6 (Nat.cast_nonneg T.card)
  have hE : 0 ≤ Real.sqrt (Fintype.card A : ℝ) * (energy3 V : ℝ) := by positivity
  have hE0 := pointwiseRoot_nonneg_of_nonneg 9 hE
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 9 ≠ 0)).mp
  have hs : ((pointwiseRoot 6 (S.card : ℝ)) ^ 4) ^ 9 = (S.card : ℝ) ^ 6 := by
    rw [← pow_mul, show (4 : ℕ) * 9 = 6 * 6 by decide, pow_mul,
      pointwiseRoot_pow (by decide) (Nat.cast_nonneg S.card)]
  have ht : ((pointwiseRoot 6 (T.card : ℝ)) ^ 4) ^ 9 = (T.card : ℝ) ^ 6 := by
    rw [← pow_mul, show (4 : ℕ) * 9 = 6 * 6 by decide, pow_mul,
      pointwiseRoot_pow (by decide) (Nat.cast_nonneg T.card)]
  rw [mul_pow, mul_pow, hs, ht, pointwiseRoot_pow (by decide) hE]
  have heS : (energy3 S : ℝ) ≤ (energy3 V : ℝ) := by exact_mod_cast energy3_mono hS
  have heT : (energy3 T : ℝ) ≤ (energy3 V : ℝ) := by exact_mod_cast energy3_mono hT
  refine (flat_pairing_ninth B S T f g hf hg).trans ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  calc
    _ = (S.card : ℝ) ^ 6 * (T.card : ℝ) ^ 6 *
          (Real.sqrt (Fintype.card A : ℝ) * (Real.sqrt (energy3 S : ℝ) * Real.sqrt (energy3 T : ℝ))) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (mul_le_mul (Real.sqrt_le_sqrt heS) (Real.sqrt_le_sqrt heT) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
      rw [← pow_two, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem pairing_scale_div (B : PerfectPairing A) (S T : Finset A) (f g : A → ℂ)
    (c d : ℝ) (hc : c ≠ 0) (hd : d ≠ 0) :
    pairingSum B S T f g = (c : ℂ) * (d : ℂ) *
      pairingSum B S T (fun x => f x / (c : ℂ)) (fun y => g y / (d : ℂ)) := by
  unfold pairingSum
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  field_simp [hc', hd']

theorem bounded_pairing_root_ambient (B : PerfectPairing A) {V S T : Finset A}
    (hS : S ⊆ V) (hT : T ⊆ V) (f g : A → ℂ) (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hf : ∀ x ∈ S, ‖f x‖ ≤ c) (hg : ∀ y ∈ T, ‖g y‖ ≤ d) :
    ‖pairingSum B S T f g‖ ≤ c * d *
      ((pointwiseRoot 6 (S.card : ℝ)) ^ 4 * (pointwiseRoot 6 (T.card : ℝ)) ^ 4 *
       pointwiseRoot 9 (Real.sqrt (Fintype.card A : ℝ) * (energy3 V : ℝ))) := by
  have hF (x : A) (hx : x ∈ S) : ‖f x / (c : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, div_le_iff₀ hc, one_mul]
    exact hf x hx
  have hG (y : A) (hy : y ∈ T) : ‖g y / (d : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le, div_le_iff₀ hd, one_mul]
    exact hg y hy
  rw [pairing_scale_div B S T f g c d hc.ne' hd.ne']
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, Real.norm_of_nonneg hd.le]
  exact mul_le_mul_of_nonneg_left (flat_pairing_root_ambient B hS hT _ _ hF hG) (by positivity)

def pointwiseLow (S : Finset A) (f : A → ℂ) : Finset A :=
  S.filter fun x => ‖f x‖ ≤ 512 / (pointwiseRoot 6 (S.card : ℝ)) ^ 3

def pointwiseHigh (S : Finset A) (f : A → ℂ) : Finset A := S \ pointwiseLow S f

omit [AddCommGroup A] [Fintype A] [DecidableEq A] in
theorem pointwiseLow_subset (S : Finset A) (f : A → ℂ) : pointwiseLow S f ⊆ S :=
  Finset.filter_subset _ _

omit [AddCommGroup A] [Fintype A] in
theorem pointwiseHigh_subset (S : Finset A) (f : A → ℂ) : pointwiseHigh S f ⊆ S :=
  Finset.sdiff_subset

omit [AddCommGroup A] [Fintype A] in
theorem pointwiseHigh_root_shrink (S : Finset A) (f : A → ℂ) (hS : S.Nonempty)
    (hf : (∑ x ∈ S, ‖f x‖ ^ 2) ≤ 1) :
    pointwiseRoot 6 ((pointwiseHigh S f).card : ℝ) ≤ pointwiseRoot 6 (S.card : ℝ) / 8 := by
  let D := pointwiseRoot 6 (S.card : ℝ)
  let c : ℝ := 512 / D ^ 3
  have hD : 0 < D := pointwiseRoot_pos 6 (by exact_mod_cast Finset.card_pos.mpr hS)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc6 : D ^ 6 = (S.card : ℝ) := pointwiseRoot_pow (by decide) (Nat.cast_nonneg _)
  have ht (x : A) (hx : x ∈ pointwiseHigh S f) : c ≤ ‖f x‖ := by
    have hn := (Finset.mem_sdiff.mp hx).2
    exact le_of_lt (lt_of_not_ge fun h => hn (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, h⟩))
  have hcount : ((pointwiseHigh S f).card : ℝ) * c ^ 2 ≤ 1 := by
    calc
      _ = ∑ _ ∈ pointwiseHigh S f, c ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ x ∈ pointwiseHigh S f, ‖f x‖ ^ 2 :=
        Finset.sum_le_sum (fun x hx => pow_le_pow_left₀ hc.le (ht x hx) _)
      _ ≤ ∑ x ∈ S, ‖f x‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
        (pointwiseHigh_subset S f) (fun _ _ _ => by positivity)
      _ ≤ 1 := hf
  have hcard : ((pointwiseHigh S f).card : ℝ) ≤ (D / 8) ^ 6 := by
    calc
       _ ≤ 1 / c ^ 2 := (le_div_iff₀ (pow_pos hc 2)).mpr hcount
       _ = _ := by dsimp [c]; field_simp [hD.ne']; ring
  apply (pow_le_pow_iff_left₀ (pointwiseRoot_nonneg_of_nonneg 6 (Nat.cast_nonneg _))
    (by positivity) (by decide : 6 ≠ 0)).mp
  simpa only [pointwiseRoot_pow (by decide : 6 ≠ 0) (Nat.cast_nonneg _)] using hcard

omit [AddCommGroup A] [Fintype A] in
theorem pointwiseHigh_card_lt (S : Finset A) (f : A → ℂ) (hS : S.Nonempty)
    (hf : (∑ x ∈ S, ‖f x‖ ^ 2) ≤ 1) :
    (pointwiseHigh S f).card < S.card := by
  have hD := pointwiseRoot_pos 6 (show 0 < (S.card : ℝ) by exact_mod_cast Finset.card_pos.mpr hS)
  have hlt := (pointwiseHigh_root_shrink S f hS hf).trans_lt
    (show pointwiseRoot 6 (S.card : ℝ) / 8 < pointwiseRoot 6 (S.card : ℝ) by linarith)
  have hp := (pow_lt_pow_iff_left₀ (pointwiseRoot_nonneg_of_nonneg 6 (Nat.cast_nonneg _))
    hD.le (by decide : 6 ≠ 0)).mpr hlt
  rw [pointwiseRoot_pow (by decide : 6 ≠ 0) (Nat.cast_nonneg _),
    pointwiseRoot_pow (by decide : 6 ≠ 0) (Nat.cast_nonneg _)] at hp
  exact_mod_cast hp

theorem pairing_truncate (B : PerfectPairing A) (S T : Finset A) (f g : A → ℂ) :
    pairingSum B S T f g =
      pairingSum B (pointwiseLow S f) (pointwiseLow T g) f g +
      pairingSum B (pointwiseLow S f) (pointwiseHigh T g) f g +
      pairingSum B (pointwiseHigh S f) T f g := by
  have hL : pairingSum B (pointwiseHigh S f) T f g + pairingSum B (pointwiseLow S f) T f g =
      pairingSum B S T f g := by
    exact Finset.sum_sdiff (pointwiseLow_subset S f)
  have hR : pairingSum B (pointwiseLow S f) (pointwiseHigh T g) f g +
      pairingSum B (pointwiseLow S f) (pointwiseLow T g) f g =
      pairingSum B (pointwiseLow S f) T f g := by
    unfold pairingSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    exact Finset.sum_sdiff (pointwiseLow_subset T g)
  rw [← hL, ← hR]
  ring


theorem pairing_root_arbitrary (B : PerfectPairing A) (V S T : Finset A)
    (hS : S ⊆ V) (hT : T ⊆ V) (f g : A → ℂ)
    (hf : (∑ x ∈ S, ‖f x‖ ^ 2) ≤ 1) (hg : (∑ y ∈ T, ‖g y‖ ^ 2) ≤ 1) :
    ‖pairingSum B S T f g‖ ≤ (2 * 512 ^ 2) * pointwiseRoot 6 (S.card : ℝ) *
      pointwiseRoot 6 (T.card : ℝ) *
      pointwiseRoot 9 (Real.sqrt (Fintype.card A : ℝ) * (energy3 V : ℝ)) := by
  let Λ := pointwiseRoot 9 (Real.sqrt (Fintype.card A : ℝ) * (energy3 V : ℝ))
  let C : ℝ := 2 * 512 ^ 2
  have hΛ : 0 ≤ Λ := pointwiseRoot_nonneg_of_nonneg _ (by positivity)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  suffices main : ∀ n : ℕ, ∀ X Y : Finset A, X.card + Y.card = n → X ⊆ V → Y ⊆ V →
      ∀ u v : A → ℂ, (∑ x ∈ X, ‖u x‖ ^ 2) ≤ 1 → (∑ y ∈ Y, ‖v y‖ ^ 2) ≤ 1 →
      ‖pairingSum B X Y u v‖ ≤ C * pointwiseRoot 6 (X.card : ℝ) *
        pointwiseRoot 6 (Y.card : ℝ) * Λ by
    exact main _ S T rfl hS hT f g hf hg
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X Y hn hXV hYV u v hu hv
    let D := pointwiseRoot 6 (X.card : ℝ)
    let E := pointwiseRoot 6 (Y.card : ℝ)
    have hD0 : 0 ≤ D := pointwiseRoot_nonneg_of_nonneg _ (Nat.cast_nonneg _)
    have hE0 : 0 ≤ E := pointwiseRoot_nonneg_of_nonneg _ (Nat.cast_nonneg _)
    change ‖pairingSum B X Y u v‖ ≤ C * D * E * Λ
    by_cases hX : X.Nonempty
    · by_cases hY : Y.Nonempty
      · let XL := pointwiseLow X u
        let XH := pointwiseHigh X u
        let YL := pointwiseLow Y v
        let YH := pointwiseHigh Y v
        let c : ℝ := 512 / D ^ 3
        let d : ℝ := 512 / E ^ 3
        have hD : 0 < D := pointwiseRoot_pos 6 (by exact_mod_cast Finset.card_pos.mpr hX)
        have hE : 0 < E := pointwiseRoot_pos 6 (by exact_mod_cast Finset.card_pos.mpr hY)
        have hc : 0 < c := by dsimp [c]; positivity
        have hd : 0 < d := by dsimp [d]; positivity
        have hXL : XL ⊆ X := pointwiseLow_subset X u
        have hXH : XH ⊆ X := pointwiseHigh_subset X u
        have hYL : YL ⊆ Y := pointwiseLow_subset Y v
        have hYH : YH ⊆ Y := pointwiseHigh_subset Y v
        have hDlow : pointwiseRoot 6 (XL.card : ℝ) ≤ D :=
          pointwiseRoot_mono _ (Nat.cast_nonneg _) (by exact_mod_cast Finset.card_le_card hXL)
        have hElow : pointwiseRoot 6 (YL.card : ℝ) ≤ E :=
          pointwiseRoot_mono _ (Nat.cast_nonneg _) (by exact_mod_cast Finset.card_le_card hYL)
        have hDL0 := pointwiseRoot_nonneg_of_nonneg 6 (Nat.cast_nonneg XL.card)
        have hEL0 := pointwiseRoot_nonneg_of_nonneg 6 (Nat.cast_nonneg YL.card)
        have hDH0 := pointwiseRoot_nonneg_of_nonneg 6 (Nat.cast_nonneg XH.card)
        have hEH0 := pointwiseRoot_nonneg_of_nonneg 6 (Nat.cast_nonneg YH.card)
        have hDhigh : pointwiseRoot 6 (XH.card : ℝ) ≤ D / 8 := pointwiseHigh_root_shrink X u hX hu
        have hEhigh : pointwiseRoot 6 (YH.card : ℝ) ≤ E / 8 := pointwiseHigh_root_shrink Y v hY hv
        have hsmallXL : XL.card ≤ X.card := Finset.card_le_card hXL
        have hsmallXH : XH.card < X.card := pointwiseHigh_card_lt X u hX hu
        have hsmallYH : YH.card < Y.card := pointwiseHigh_card_lt Y v hY hv
        have huL : (∑ x ∈ XL, ‖u x‖ ^ 2) ≤ 1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg hXL (fun _ _ _ => by positivity)).trans hu
        have huH : (∑ x ∈ XH, ‖u x‖ ^ 2) ≤ 1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg hXH (fun _ _ _ => by positivity)).trans hu
        have hvH : (∑ y ∈ YH, ‖v y‖ ^ 2) ≤ 1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg hYH (fun _ _ _ => by positivity)).trans hv
        have hLL : ‖pairingSum B XL YL u v‖ ≤ (512 : ℝ) ^ 2 * D * E * Λ := by
          have h := bounded_pairing_root_ambient B (hXL.trans hXV) (hYL.trans hYV) u v c d hc hd
            (fun x hx => (Finset.mem_filter.mp hx).2) (fun y hy => (Finset.mem_filter.mp hy).2)
          change _ ≤ c * d * (pointwiseRoot 6 (XL.card : ℝ) ^ 4 *
            pointwiseRoot 6 (YL.card : ℝ) ^ 4 * Λ) at h
          calc
            _ ≤ _ := h
            _ ≤ c * d * (D ^ 4 * E ^ 4 * Λ) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply mul_le_mul_of_nonneg_right _ hΛ
              exact mul_le_mul (pow_le_pow_left₀ hDL0 hDlow 4)
                (pow_le_pow_left₀ hEL0 hElow 4) (by positivity) (by positivity)
            _ = _ := by dsimp [c, d]; field_simp [hD.ne', hE.ne']
        have hLH : ‖pairingSum B XL YH u v‖ ≤ C * D * (E / 8) * Λ := by
          have h := ih (XL.card + YH.card) (by omega) XL YH rfl (hXL.trans hXV)
            (hYH.trans hYV) u v huL hvH
          refine h.trans ?_
          apply mul_le_mul_of_nonneg_right _ hΛ
          exact mul_le_mul (mul_le_mul_of_nonneg_left hDlow hC) hEhigh hEH0 (by positivity)
        have hHH : ‖pairingSum B XH Y u v‖ ≤ C * (D / 8) * E * Λ := by
          have h := ih (XH.card + Y.card) (by omega) XH Y rfl (hXH.trans hXV) hYV u v huH hv
          refine h.trans ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDhigh hC) hE0) hΛ
        rw [pairing_truncate B X Y u v]
        calc
          _ ≤ ‖pairingSum B XL YL u v‖ + ‖pairingSum B XL YH u v‖ +
                ‖pairingSum B XH Y u v‖ := by
              exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ (512 : ℝ) ^ 2 * D * E * Λ + C * D * (E / 8) * Λ + C * (D / 8) * E * Λ :=
              add_le_add (add_le_add hLL hLH) hHH
          _ = ((512 : ℝ) ^ 2 + C / 8 + C / 8) * (D * E * Λ) := by ring
          _ ≤ C * (D * E * Λ) := mul_le_mul_of_nonneg_right (by norm_num [C]) (by positivity)
          _ = _ := by ring
      · have hY0 := Finset.not_nonempty_iff_eq_empty.mp hY
        rw [show pairingSum B X Y u v = 0 by simp [hY0, pairingSum], norm_zero]
        positivity
    · have hX0 := Finset.not_nonempty_iff_eq_empty.mp hX
      rw [show pairingSum B X Y u v = 0 by simp [hX0, pairingSum], norm_zero]
      positivity

theorem pairing_ninth_le_const (B : PerfectPairing A) (S : Finset A) (f g : A → ℂ)
    (hf : (∑ x ∈ S, ‖f x‖ ^ 2) ≤ 1) (hg : (∑ y ∈ S, ‖g y‖ ^ 2) ≤ 1) :
    ‖pairingSum B S S f g‖ ^ 9 ≤
      pointwiseHolderConstant * (S.card : ℝ) ^ 3 *
        Real.sqrt (Fintype.card A : ℝ) * (energy3 S : ℝ) := by
  let D := pointwiseRoot 6 (S.card : ℝ)
  let Λ := pointwiseRoot 9 (Real.sqrt (Fintype.card A : ℝ) * (energy3 S : ℝ))
  have hD : D ^ 6 = (S.card : ℝ) := pointwiseRoot_pow (by decide) (Nat.cast_nonneg _)
  have hΛ : Λ ^ 9 = Real.sqrt (Fintype.card A : ℝ) * (energy3 S : ℝ) :=
    pointwiseRoot_pow (by decide) (by positivity)
  have h := pairing_root_arbitrary B S S S (fun _ hx => hx) (fun _ hx => hx) f g hf hg
  change ‖pairingSum B S S f g‖ ≤ (2 * 512 ^ 2) * D * D * Λ at h
  calc
    _ ≤ ((2 * 512 ^ 2) * D * D * Λ) ^ 9 := pow_le_pow_left₀ (norm_nonneg _) h _
    _ = (2 * 512 ^ 2) ^ 9 * (D ^ 6) ^ 3 * Λ ^ 9 := by ring
    _ = _ := by rw [hD, hΛ, pointwiseHolderConstant]; ring

end ArbitraryHolder

end FareyGoldbach.PrimePowerWeilPointwise

namespace FareyGoldbach.PrimePowerWeilPointwise

open FareyGoldbach.PrimePowerWeilCompressions

section ExactHolderConstant

universe u

/-- Product of two finite character pairings, with counting-measure orthogonality. -/
def PerfectPairing.product {A B : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [AddCommGroup B] [Fintype B] [DecidableEq B]
    (K : PerfectPairing A) (L : PerfectPairing B) : PerfectPairing (A × B) where
  ker x y := K.ker x.1 y.1 * L.ker x.2 y.2
  add_left x y t := by
    simp only [Prod.fst_add, Prod.snd_add, K.add_left, L.add_left]
    ring
  add_right x y t := by
    simp only [Prod.fst_add, Prod.snd_add, K.add_right, L.add_right]
    ring
  norm_one x y := by simp only [norm_mul, K.norm_one, L.norm_one, mul_one]
  ortho x y := by
    classical
    rw [Fintype.sum_prod_type]
    calc
      _ = (∑ a : A, K.ker x.1 a * star (K.ker y.1 a)) *
          (∑ b : B, L.ker x.2 b * star (L.ker y.2 b)) := by
        rw [Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        rw [star_mul]
        ring
      _ = _ := by
        rw [K.ortho, L.ortho]
        by_cases ha : x.1 = y.1 <;> by_cases hb : x.2 = y.2 <;>
          simp [Prod.ext_iff, ha, hb, Fintype.card_prod, Nat.cast_mul]


private theorem zmodChar_conj {n : ℕ} [NeZero n] (u : ZMod n) :
    star ((ZMod.stdAddChar : AddChar (ZMod n) ℂ) u) =
      (ZMod.stdAddChar : AddChar (ZMod n) ℂ) (-u) := by
  have h := PrimePowerWeilCompressions.standard_digit_unit n u
  have hu : (ZMod.stdAddChar : AddChar (ZMod n) ℂ) u ≠ 0 := by
    intro hz
    simp [hz] at h
  apply mul_left_cancel₀ hu
  rw [h, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

/-- The standard additive character paired with a unit multiplier. -/
def zmodPairing {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) :
    PerfectPairing (ZMod n) where
  ker x y := ZMod.stdAddChar ((a : ZMod n) * x * y)
  add_left x y t := by simp only [mul_add, add_mul, AddChar.map_add_eq_mul]
  add_right x y t := by simp only [mul_add, AddChar.map_add_eq_mul]
  norm_one x y := by simp [ZMod.stdAddChar_apply]
  ortho x y := by
    calc
      (∑ t : ZMod n, ZMod.stdAddChar ((a : ZMod n) * x * t) *
          star (ZMod.stdAddChar ((a : ZMod n) * y * t))) =
          ∑ t : ZMod n, ZMod.stdAddChar (((a : ZMod n) * (x - y)) * t) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [zmodChar_conj, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      _ = if (a : ZMod n) * (x - y) = 0 then (n : ℂ) else 0 :=
        PrimePowerWeilCompressions.additive_orthogonality n _
      _ = if x = y then (Fintype.card (ZMod n) : ℂ) else 0 := by
        simp [a.isUnit.mul_right_eq_zero, sub_eq_zero, ZMod.card]

def PerfectPairing.rightTransform {A : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] (P : PerfectPairing A) (e : A ≃+ A) : PerfectPairing A where
  ker x t := P.ker x (e t)
  add_left x y t := P.add_left x y (e t)
  add_right x y t := by rw [map_add, P.add_right]
  norm_one x t := P.norm_one x (e t)
  ortho x y :=
    (Equiv.sum_comp e.toEquiv (fun t => P.ker x t * star (P.ker y t))).trans (P.ortho x y)

def swapFactors {A : Type*} [AddCommGroup A] : (A × A) ≃+ (A × A) where
  toEquiv := Equiv.prodComm A A
  map_add' _ _ := rfl

/-- Perfect pairing of the high conductor, diagonal in the two phase coordinates. -/
def highPhasePairing (p : ℕ) [Fact p.Prime] (a : (ZMod (p ^ 3))ˣ) (b : (ZMod p)ˣ) :
    PerfectPairing (ZMod (p ^ 3) × ZMod p) :=
  (zmodPairing a).product (zmodPairing b)

/-- Perfect pairing of the low conductor, exchanging the two inverse-root coordinates. -/
def lowPhasePairing (p : ℕ) [Fact p.Prime] (a : (ZMod (p ^ 2))ˣ) :
    PerfectPairing (ZMod (p ^ 2) × ZMod (p ^ 2)) :=
  ((zmodPairing a).product (zmodPairing a)).rightTransform swapFactors

/-- Unnormalized bilinear sum in the finite counting basis. -/
def pointwiseForm {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (K : PerfectPairing A) (V : Finset A) (f g : A → ℂ) : ℂ :=
  ∑ x ∈ V, ∑ y ∈ V, f x * g y * K.ker x y

/-- The right-hand weight for the ninth power on arbitrary unit counting vectors. -/
def pointwiseWeight {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (V : Finset A) : ℝ :=
  (V.card : ℝ) ^ 3 * Real.sqrt (Fintype.card A : ℝ) * (energy3 V : ℝ)

private theorem pointwiseWeight_nonneg {A : Type*}
    [AddCommGroup A] [Fintype A] [DecidableEq A] (V : Finset A) :
    0 ≤ pointwiseWeight V := by
  unfold pointwiseWeight
  positivity

theorem pointwiseWeight_product {A B : Type*}
    [AddCommGroup A] [Fintype A] [DecidableEq A]
    [AddCommGroup B] [Fintype B] [DecidableEq B] (V : Finset A) (W : Finset B) :
    pointwiseWeight (V ×ˢ W) = pointwiseWeight V * pointwiseWeight W := by
  simp only [pointwiseWeight, Finset.card_product, Fintype.card_prod, energy3_product,
    Nat.cast_mul, mul_pow, Real.sqrt_mul (Nat.cast_nonneg (Fintype.card A))]
  ring

theorem pointwiseForm_product {A B : Type*}
    [AddCommGroup A] [Fintype A] [DecidableEq A]
    [AddCommGroup B] [Fintype B] [DecidableEq B]
    (K : PerfectPairing A) (L : PerfectPairing B)
    (V : Finset A) (W : Finset B) (f g : A → ℂ) (f' g' : B → ℂ) :
    pointwiseForm (K.product L) (V ×ˢ W)
        (fun x => f x.1 * f' x.2) (fun y => g y.1 * g' y.2) =
      pointwiseForm K V f g * pointwiseForm L W f' g' := by
  unfold pointwiseForm
  simp only [Finset.sum_product, PerfectPairing.product]
  calc
    _ = ∑ x ∈ V, ∑ x' ∈ W, ∑ y ∈ V, ∑ y' ∈ W,
        (f x * g y * K.ker x y) * (f' x' * g' y' * L.ker x' y') := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro x' _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro y' _
      ring
    _ = ∑ x ∈ V, ∑ y ∈ V, ∑ x' ∈ W, ∑ y' ∈ W,
        (f x * g y * K.ker x y) * (f' x' * g' y' * L.ker x' y') := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      simp only [Finset.mul_sum]

private theorem pointwise_test_product {A B : Type*} (V : Finset A) (W : Finset B)
    (f : A → ℂ) (g : B → ℂ) :
    (∑ x ∈ V ×ˢ W, ‖f x.1 * g x.2‖ ^ 2) =
      (∑ a ∈ V, ‖f a‖ ^ 2) * (∑ b ∈ W, ‖g b‖ ^ 2) := by
  simp only [Finset.sum_product, norm_mul, mul_pow, Finset.sum_mul_sum]

private def UniformNinthBound (C : ℝ) : Prop :=
  ∀ (A : Type u) [AddCommGroup A] [Fintype A] [DecidableEq A]
    (K : PerfectPairing A) (V : Finset A) (f g : A → ℂ),
    (∑ x ∈ V, ‖f x‖ ^ 2) ≤ 1 → (∑ x ∈ V, ‖g x‖ ^ 2) ≤ 1 →
    ‖pointwiseForm K V f g‖ ^ 9 ≤ C * pointwiseWeight V

private theorem uniformNinthBound_mono {C D : ℝ} (hle : C ≤ D)
    (h : UniformNinthBound.{u} C) : UniformNinthBound.{u} D := by
  intro A _ _ _ K V f g hf hg
  exact (h A K V f g hf hg).trans
    (mul_le_mul_of_nonneg_right hle (pointwiseWeight_nonneg V))

private theorem uniformNinthBound_sqrt {C : ℝ} (hC : 0 ≤ C)
    (h : UniformNinthBound.{u} C) : UniformNinthBound.{u} (Real.sqrt C) := by
  intro A _ _ _ K V f g hf hg
  have ht (v : A → ℂ) (hv : (∑ x ∈ V, ‖v x‖ ^ 2) ≤ 1) :
      (∑ x ∈ V ×ˢ V, ‖v x.1 * v x.2‖ ^ 2) ≤ 1 := by
    rw [pointwise_test_product]
    have hn : 0 ≤ ∑ x ∈ V, ‖v x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    simpa only [one_mul] using mul_le_mul hv hv hn (zero_le_one : (0 : ℝ) ≤ 1)
  have hsq := h (A × A) (K.product K) (V ×ˢ V)
    (fun z => f z.1 * f z.2) (fun z => g z.1 * g z.2) (ht f hf) (ht g hg)
  rw [pointwiseForm_product, pointwiseWeight_product, norm_mul, mul_pow] at hsq
  have hgoal : (‖pointwiseForm K V f g‖ ^ 9) ^ 2 ≤
      (Real.sqrt C * pointwiseWeight V) ^ 2 := by
    rw [pow_two (‖pointwiseForm K V f g‖ ^ 9), mul_pow, Real.sq_sqrt hC, pow_two]
    exact hsq
  exact (sq_le_sq₀ (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (pointwiseWeight_nonneg _))).mp hgoal

private theorem uniformNinthBound_one {C : ℝ} (hC : 1 ≤ C)
    (h : UniformNinthBound.{u} C) : UniformNinthBound.{u} 1 := by
  let a := C - 1
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hiter : ∀ n : ℕ, UniformNinthBound.{u} (1 + a / (2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero =>
      simpa [a] using h
    | succ n ih =>
      have hn : 0 ≤ 1 + a / (2 : ℝ) ^ n := by positivity
      apply uniformNinthBound_mono _ (uniformNinthBound_sqrt hn ih)
      have hline : Real.sqrt (1 + a / (2 : ℝ) ^ n) ≤ (1 + (1 + a / (2 : ℝ) ^ n)) / 2 := by
        nlinarith [Real.sq_sqrt hn, sq_nonneg (Real.sqrt (1 + a / (2 : ℝ) ^ n) - 1)]
      apply hline.trans
      rw [pow_succ]
      ring_nf
      rfl
  intro A _ _ _ K V f g hf hg
  let R := pointwiseWeight V
  let Q := ‖pointwiseForm K V f g‖ ^ 9
  have hR : 0 ≤ R := pointwiseWeight_nonneg V
  change Q ≤ 1 * R
  rw [one_mul]
  by_contra! hQR
  obtain ⟨n, hn⟩ := exists_nat_gt (a * R / (Q - R))
  have hpower (m : ℕ) : (m : ℝ) ≤ (2 : ℝ) ^ m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Nat.cast_succ, pow_succ]
      have hpos : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      linarith
  have hsmall : a * R / (2 : ℝ) ^ n < Q - R := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have hn' := (div_lt_iff₀ (sub_pos.mpr hQR)).mp (hn.trans_le (hpower n))
    linarith
  have hgain : Q ≤ (1 + a / (2 : ℝ) ^ n) * R := hiter n A K V f g hf hg
  rw [add_mul, one_mul, div_mul_eq_mul_div₀] at hgain
  linarith

/-- Tensor squaring removes any uniform absolute constant from the unit-vector bridge. -/
theorem pointwise_ninth_of_uniform {C : ℝ} (hC : 1 ≤ C)
    (base : ∀ (A : Type u) [AddCommGroup A] [Fintype A] [DecidableEq A]
      (K : PerfectPairing A) (V : Finset A) (f g : A → ℂ),
      (∑ x ∈ V, ‖f x‖ ^ 2) ≤ 1 → (∑ x ∈ V, ‖g x‖ ^ 2) ≤ 1 →
      ‖pointwiseForm K V f g‖ ^ 9 ≤ C * pointwiseWeight V)
    {A : Type u} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (K : PerfectPairing A) (V : Finset A) (f g : A → ℂ)
    (hf : (∑ x ∈ V, ‖f x‖ ^ 2) ≤ 1) (hg : (∑ x ∈ V, ‖g x‖ ^ 2) ≤ 1) :
    ‖pointwiseForm K V f g‖ ^ 9 ≤ pointwiseWeight V := by
  simpa only [one_mul] using (uniformNinthBound_one hC base) A K V f g hf hg

end ExactHolderConstant

section SharpNinthPower

/-- The ninth-power energy inequality on the full counting-unit balls, with constant one. -/
theorem pointwise_ninth {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (K : PerfectPairing A) (V : Finset A) (f g : A → ℂ)
    (hf : (∑ x ∈ V, ‖f x‖ ^ 2) ≤ 1) (hg : (∑ x ∈ V, ‖g x‖ ^ 2) ≤ 1) :
    ‖pointwiseForm K V f g‖ ^ 9 ≤ pointwiseWeight V := by
  apply pointwise_ninth_of_uniform (C := pointwiseHolderConstant)
    (by norm_num [pointwiseHolderConstant]) _ K V f g hf hg
  intro B _ _ _ L W u v hu hv
  simpa only [pointwiseForm, pairingSum, pointwiseWeight, mul_assoc] using
    pairing_ninth_le_const L W u v hu hv

/-- The normalized form \(J\) on unit vectors, obtained by dividing the sum by the support size. -/
def normalizedPointwiseForm {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (K : PerfectPairing A) (V : Finset A) (f g : A → ℂ) : ℂ :=
  pointwiseForm K V f g / (V.card : ℂ)

theorem normalized_pointwise_ninth {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (K : PerfectPairing A) (V : Finset A) (hd : V.Nonempty) (f g : A → ℂ)
    (hf : (∑ x ∈ V, ‖f x‖ ^ 2) ≤ 1) (hg : (∑ x ∈ V, ‖g x‖ ^ 2) ≤ 1) :
    ‖normalizedPointwiseForm K V f g‖ ^ 9 ≤
      ((V.card : ℝ) ^ 6)⁻¹ * Real.sqrt (Fintype.card A : ℝ) * (energy3 V : ℝ) := by
  have hpos : (0 : ℝ) < V.card := by exact_mod_cast Finset.card_pos.mpr hd
  rw [normalizedPointwiseForm, norm_div, Complex.norm_natCast, div_pow]
  apply (div_le_iff₀ (pow_pos hpos _)).mpr
  have h := pointwise_ninth K V f g hf hg
  unfold pointwiseWeight at h
  refine h.trans (le_of_eq ?_)
  field_simp [hpos.ne']

end SharpNinthPower

end FareyGoldbach.PrimePowerWeilPointwise

namespace FareyGoldbach.PrimePowerWeilPointwise

/-! ## Block 5. The unit-frequency Weyl matrix -/


open FareyGoldbach.PrimePowerWeilCompressions
open scoped BigOperators Matrix

section UnitMatrices

/-- The short-window Weyl matrix with an arbitrary frequency parameter. -/
def unitWeylMatrix (p : ℕ) [Fact p.Prime] (b : ZMod (p ^ 3)) :
    Matrix (Fin p) (Fin p) ℂ :=
  fun i j =>
    if p ∣ 2 * (i : ℕ) + 1 ∨ p ∣ 2 * (j : ℕ) + 1 then 0
    else splitKloostermanEntry (p ^ 3) (2 * (p : ZMod (p ^ 3))) b
      ((2 * (i : ℕ) + 1 : ℕ) : ZMod (p ^ 3))
      ((2 * (j : ℕ) + 1 : ℕ) : ZMod (p ^ 3))

theorem unitWeylMatrix_one (p : ℕ) [Fact p.Prime] :
    unitWeylMatrix p 1 = fixedWeylMatrix p := rfl

theorem cubic_isUnit_iff (p : ℕ) [Fact p.Prime] (b : ZMod (p ^ 3)) :
    IsUnit b ↔ ¬p ∣ b.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val b]
  exact ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by decide : 0 < 3)

/-- A counting-measure squared norm on a finite coordinate space. -/
def countingMass {I : Type*} [Fintype I] (f : I → ℂ) : ℝ :=
  ∑ i, ‖f i‖ ^ 2

theorem countingMass_nonneg {I : Type*} [Fintype I] (f : I → ℂ) :
    0 ≤ countingMass f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem countingMass_smul {I : Type*} [Fintype I] (a : ℂ) (f : I → ℂ) :
    countingMass (a • f) = ‖a‖ ^ 2 * countingMass f := by
  simp only [countingMass, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem countingMass_star {I : Type*} [Fintype I] (f : I → ℂ) :
    countingMass (fun i => star (f i)) = countingMass f := by
  simp [countingMass]

theorem countingMass_eq_zero {I : Type*} [Fintype I] (f : I → ℂ) :
    countingMass f = 0 ↔ f = 0 := by
  constructor
  · intro h
    funext i
    have hi : ‖f i‖ ^ 2 ≤ countingMass f :=
      Finset.single_le_sum (f := fun i => ‖f i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [h] at hi
    change f i = 0
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (f i)])
  · rintro rfl
    simp [countingMass]

/-- The unconjugated bilinear testing form, with conjugation placed in the test vector. -/
def matrixTest {I : Type*} [Fintype I] (M : Matrix I I ℂ) (g f : I → ℂ) : ℂ :=
  ∑ i, g i * M.mulVec f i

theorem matrixTest_smul {I : Type*} [Fintype I] (M : Matrix I I ℂ)
    (a b : ℂ) (g f : I → ℂ) :
    matrixTest M (a • g) (b • f) = (a * b) * matrixTest M g f := by
  simp only [matrixTest, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem matrixTest_self {I : Type*} [Fintype I] (M : Matrix I I ℂ) (f : I → ℂ) :
    matrixTest M (fun i => star (M.mulVec f i)) f = (countingMass (M.mulVec f) : ℂ) := by
  simp only [matrixTest, countingMass, Complex.ofReal_sum, Complex.sq_norm]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  exact Complex.mul_conj _

private theorem normed_countingMass {I : Type*} [Fintype I] (f : I → ℂ)
    (h : 0 < countingMass f) :
    countingMass ((↑((Real.sqrt (countingMass f))⁻¹) : ℂ) • f) = 1 := by
  rw [countingMass_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt h.le]
  exact inv_mul_cancel₀ h.ne'

theorem matrix_counting_bound_of_tests {I : Type*} [Fintype I] (M : Matrix I I ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ g f, countingMass g ≤ 1 → countingMass f ≤ 1 → ‖matrixTest M g f‖ ≤ C)
    (f : I → ℂ) :
    countingMass (M.mulVec f) ≤ C ^ 2 * countingMass f := by
  by_cases hf : countingMass f = 0
  · rw [(countingMass_eq_zero f).mp hf]
    simp [countingMass]
  by_cases ho : countingMass (M.mulVec f) = 0
  · rw [ho]
    exact mul_nonneg (sq_nonneg C) (countingMass_nonneg f)
  have hp := lt_of_le_of_ne (countingMass_nonneg f) (Ne.symm hf)
  have hq := lt_of_le_of_ne (countingMass_nonneg (M.mulVec f)) (Ne.symm ho)
  let x := Real.sqrt (countingMass f)
  let y := Real.sqrt (countingMass (M.mulVec f))
  have hx : 0 < x := Real.sqrt_pos.mpr hp
  have hy : 0 < y := Real.sqrt_pos.mpr hq
  let g : I → ℂ := fun i => star (M.mulVec f i)
  have hg : countingMass g = countingMass (M.mulVec f) := countingMass_star _
  have test := h ((↑y⁻¹ : ℂ) • g) ((↑x⁻¹ : ℂ) • f)
    (by rw [show (↑y⁻¹ : ℂ) = (↑((Real.sqrt (countingMass g))⁻¹) : ℂ) by rw [hg],
      normed_countingMass g (by rwa [hg])])
    (by rw [normed_countingMass f hp])
  rw [matrixTest_smul, matrixTest_self, norm_mul, ← Complex.ofReal_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hy.le) (inv_nonneg.mpr hx.le)),
    abs_of_nonneg hq.le] at test
  have hyy : y ^ 2 = countingMass (M.mulVec f) := Real.sq_sqrt hq.le
  have hxx : x ^ 2 = countingMass f := Real.sq_sqrt hp.le
  have hid : y⁻¹ * x⁻¹ * countingMass (M.mulVec f) = y / x := by
    rw [← hyy]
    field_simp
  have hm := (div_le_iff₀ hx).mp (hid ▸ test)
  calc
    countingMass (M.mulVec f) = y ^ 2 := hyy.symm
    _ ≤ (C * x) ^ 2 := (sq_le_sq₀ hy.le (mul_nonneg hC hx.le)).mpr hm
    _ = C ^ 2 * countingMass f := by rw [mul_pow, hxx]

/-- The uniform estimate at explicitly specified exponent and constant. -/
def AllUnitWeylBoundAt (δ C : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ b : ZMod (p ^ 3), IsUnit b →
    ∀ f : Fin p → ℂ,
      countingMass ((unitWeylMatrix p b).mulVec f) ≤
        (C * (p : ℝ) ^ (-2 - δ)) ^ 2 * countingMass f

def AllUnitWeylPowerSaving : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ AllUnitWeylBoundAt δ C

theorem allUnit_implies_fixed (h : AllUnitWeylPowerSaving) : FixedWeylPowerSaving := by
  obtain ⟨δ, C, hδ, hC, hbound⟩ := h
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro p hp hodd f
  simpa only [unitWeylMatrix_one, countingMass] using hbound p hodd 1 isUnit_one f

end UnitMatrices

/-! ## Block 6. Depth-three assembly -/

section BranchAssembly

/-- Phase space for the same-sign branch at depth three. -/
abbrev HighPhaseSpace (p : ℕ) := ZMod (p ^ 3) × ZMod p
/-- Phase space for the opposite-sign branch at depth three. -/
abbrev LowPhaseSpace (p : ℕ) := ZMod (p ^ 2) × ZMod (p ^ 2)
/-- The common reduction of the two phase spaces. -/
abbrev CommonPhaseSpace (p : ℕ) := ZMod (p ^ 2) × ZMod p

def projectHigh (p : ℕ) : HighPhaseSpace p →+ CommonPhaseSpace p where
  toFun z := ((ZMod.castHom (pow_dvd_pow p (show 2 ≤ 3 by decide)) _) z.1, z.2)
  map_zero' := by simp
  map_add' x y := by
    apply Prod.ext
    · exact map_add (ZMod.castHom (pow_dvd_pow p (show 2 ≤ 3 by decide)) _) _ _
    · rfl

def projectLow (p : ℕ) : LowPhaseSpace p →+ CommonPhaseSpace p where
  toFun z := (z.1, (ZMod.castHom (show p ∣ p ^ 2 by exact dvd_pow_self p (by decide)) _) z.2)
  map_zero' := by simp
  map_add' x y := by
    ext <;> simp

theorem highPhaseSpace_card (p : ℕ) [Fact p.Prime] :
    Fintype.card (HighPhaseSpace p) = p ^ 4 := by
  simp only [HighPhaseSpace, Fintype.card_prod, ZMod.card]
  ring

theorem lowPhaseSpace_card (p : ℕ) [Fact p.Prime] :
    Fintype.card (LowPhaseSpace p) = p ^ 4 := by
  simp only [LowPhaseSpace, Fintype.card_prod, ZMod.card]
  ring

/-- Pull a slot vector back along the signed-root indexing in one class. -/
def signedLift {I A : Type*} (slot : A → I) (f : I → ℂ) (x : A) : ℂ :=
  f (slot x) / (Real.sqrt 2 : ℂ)

theorem signedLift_counting_contraction {I A : Type*} [Fintype I] [DecidableEq I]
    (V : Finset A) (slot : A → I)
    (hfiber : ∀ i, (V.filter fun x => slot x = i).card ≤ 2)
    (f : I → ℂ) :
    (∑ x ∈ V, ‖signedLift slot f x‖ ^ 2) ≤ countingMass f := by
  classical
  have hslot (i : I) :
      (∑ x ∈ V, if slot x = i then ‖f i‖ ^ 2 else 0) =
        ((V.filter fun x => slot x = i).card : ℝ) * ‖f i‖ ^ 2 := by
    rw [← Finset.sum_filter]
    simp
  have hcount : (∑ x ∈ V, ‖f (slot x)‖ ^ 2) ≤ 2 * countingMass f := by
    calc
      _ = ∑ x ∈ V, ∑ i : I, (if slot x = i then ‖f i‖ ^ 2 else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        simp [Finset.sum_ite_eq]
      _ = ∑ i : I, ((V.filter fun x => slot x = i).card : ℝ) * ‖f i‖ ^ 2 := by
        rw [Finset.sum_comm]
        simp_rw [hslot]
      _ ≤ _ := by
        rw [countingMass, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber i) (sq_nonneg _)
  have hterm (x : A) : ‖signedLift slot f x‖ ^ 2 = ‖f (slot x)‖ ^ 2 / 2 := by
    rw [signedLift, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (by norm_num)]
  simp_rw [hterm]
  rw [← Finset.sum_div]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by simpa [mul_comm] using hcount)

theorem branch_ninth_to_norm (p C η : ℝ) (hp : 1 ≤ p) (hC : 0 ≤ C) (z : ℂ)
    (h : ‖z‖ ^ 9 ≤ C * p ^ (9 - η)) :
    ‖z‖ ≤ (1 + C) * p ^ (1 - η / 9) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hpow : (p ^ (1 - η / 9)) ^ 9 = p ^ (9 - η) := by
    rw [← Real.rpow_mul_natCast hp0 _ 9]
    congr 1
    push_cast
    ring
  have hmajor : C ≤ (1 + C) ^ 9 := by
    have hz : (1 : ℝ) ≤ 1 + C := by linarith
    exact (by linarith : C ≤ 1 + C).trans
      (by simpa using pow_le_pow_right₀ hz (by decide : 1 ≤ 9))
  have hnorm : ‖z‖ ^ 9 ≤ ((1 + C) * p ^ (1 - η / 9)) ^ 9 := by
    rw [mul_pow, hpow]
    exact h.trans (mul_le_mul_of_nonneg_right hmajor (Real.rpow_nonneg hp0 _))
  exact le_of_pow_le_pow_left₀ (by decide : 9 ≠ (0 : ℕ)) (by positivity) hnorm

theorem pointwise_rescale (p η : ℝ) (hp : 0 < p) :
    p ^ (1 - η / 9) / p ^ (3 : ℕ) = p ^ (-2 - η / 9) := by
  rw [← Real.rpow_natCast, ← Real.rpow_sub hp]
  congr 1
  push_cast
  ring

end BranchAssembly

end FareyGoldbach.PrimePowerWeilPointwise

namespace FareyGoldbach.PrimePowerWeilPointwise

open FareyGoldbach.PrimePowerWeilCompressions

section Theorem7Assembly

universe u

/-- Algebraic branch data supplied by the short-window decomposition. -/
structure ProjectedPhaseBranch (p : ℕ) [Fact p.Prime] (A : Type u)
    [AddCommGroup A] [Fintype A] [DecidableEq A]
    (W : Finset (CommonPhaseSpace p)) (project : A →+ CommonPhaseSpace p) where
  V : Finset A
  slot : A → Fin p
  fiber_le_two : ∀ i, (V.filter fun x => slot x = i).card ≤ 2
  card_le : V.card ≤ p
  map_into : ∀ x ∈ V, project x ∈ W
  map_injective : Set.InjOn project (↑V : Set A)
  pairing : PerfectPairing A
  scalar : ℂ
  scalar_norm : ‖scalar‖ ≤ 1

/-- The two stationary branches in one of the two square classes. -/
structure PointwiseSquareClass (p : ℕ) [Fact p.Prime] where
  W : Finset (CommonPhaseSpace p)
  high : ProjectedPhaseBranch p (HighPhaseSpace p) W (projectHigh p)
  low : ProjectedPhaseBranch p (LowPhaseSpace p) W (projectLow p)

def ProjectedPhaseBranch.test {p : ℕ} [Fact p.Prime] {A : Type u}
    [AddCommGroup A] [Fintype A] [DecidableEq A] {W : Finset (CommonPhaseSpace p)}
    {project : A →+ CommonPhaseSpace p}
    (D : ProjectedPhaseBranch p A W project) (g f : Fin p → ℂ) : ℂ :=
  D.scalar * pointwiseForm D.pairing D.V (signedLift D.slot g) (signedLift D.slot f)

def PointwiseSquareClass.test {p : ℕ} [Fact p.Prime] (D : PointwiseSquareClass p)
    (g f : Fin p → ℂ) : ℂ :=
  D.high.test g f + D.low.test g f

/-- The geometric energy bound and the exact finite representation to which it applies. -/
structure Theorem7EnergyInputs (η : ℝ) where
  C₀ : ℝ
  C₀_pos : 0 < C₀
  windows : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ b : ZMod (p ^ 3), IsUnit b →
      ∃ classes : Fin 2 → PointwiseSquareClass p,
        (∀ i, (energy3 (classes i).W : ℝ) ≤ C₀ * (p : ℝ) ^ (4 - η)) ∧
          ∀ g f, matrixTest (unitWeylMatrix p b) g f =
            (∑ i, (classes i).test g f) / (p : ℂ) ^ 3

theorem projectedPhaseBranch_test_bound {p : ℕ} [Fact p.Prime] {A : Type u}
    [AddCommGroup A] [Fintype A] [DecidableEq A] {W : Finset (CommonPhaseSpace p)}
    {project : A →+ CommonPhaseSpace p}
    (D : ProjectedPhaseBranch p A W project) (hgroup : Fintype.card A = p ^ 4)
    {C η : ℝ} (hC : 0 ≤ C) (henergy : (energy3 W : ℝ) ≤ C * (p : ℝ) ^ (4 - η))
    (g f : Fin p → ℂ) (hg : countingMass g ≤ 1) (hf : countingMass f ≤ 1) :
    ‖D.test g f‖ ≤ (1 + C) * (p : ℝ) ^ (1 - η / 9) := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hp' : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp
  have hd : (D.V.card : ℝ) ≤ p := by exact_mod_cast D.card_le
  have hl (v : Fin p → ℂ) (hv : countingMass v ≤ 1) :
      (∑ x ∈ D.V, ‖signedLift D.slot v x‖ ^ 2) ≤ 1 :=
    (signedLift_counting_contraction D.V D.slot D.fiber_le_two v).trans hv
  have hproj : energy3 D.V ≤ energy3 W :=
    energy3_le_of_injOn D.V W project D.map_into D.map_injective
  have he : (energy3 D.V : ℝ) ≤ C * (p : ℝ) ^ (4 - η) :=
    (by exact_mod_cast hproj : (energy3 D.V : ℝ) ≤ (energy3 W : ℝ)).trans henergy
  let B := pointwiseForm D.pairing D.V (signedLift D.slot g) (signedLift D.slot f)
  have h₉ : ‖B‖ ^ 9 ≤ pointwiseWeight D.V :=
    pointwise_ninth D.pairing D.V _ _ (hl g hg) (hl f hf)
  have hs : Real.sqrt (Fintype.card A : ℝ) = (p : ℝ) ^ 2 := by
    rw [show (Fintype.card A : ℝ) = (p : ℝ) ^ 4 by exact_mod_cast hgroup,
      show (p : ℝ) ^ 4 = ((p : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have hB : ‖B‖ ^ 9 ≤ C * (p : ℝ) ^ (9 - η) := by
    unfold pointwiseWeight at h₉
    rw [hs] at h₉
    calc
      _ ≤ _ := h₉
      _ ≤ (p : ℝ) ^ 3 * (p : ℝ) ^ 2 * (C * (p : ℝ) ^ (4 - η)) := by
        have hd3 := pow_le_pow_left₀ (Nat.cast_nonneg D.V.card) hd 3
        exact mul_le_mul (mul_le_mul_of_nonneg_right hd3 (sq_nonneg _)) he
          (Nat.cast_nonneg _) (by positivity)
      _ = C * ((p : ℝ) ^ (5 : ℕ) * (p : ℝ) ^ (4 - η)) := by ring
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hp']
        congr 2
        push_cast
        ring
  change ‖D.scalar * B‖ ≤ _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) D.scalar_norm).trans
    (branch_ninth_to_norm _ _ _ hp hC B hB)

theorem Theorem7EnergyInputs.at_exponent {η : ℝ} (D : Theorem7EnergyInputs η) :
    AllUnitWeylBoundAt (η / 9) (4 * (1 + D.C₀)) := by
  intro p _ hp b hb f
  obtain ⟨classes, hE, hsplit⟩ := D.windows p hp b hb
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hconstant : 0 ≤ 4 * (1 + D.C₀) := by linarith [D.C₀_pos]
  apply matrix_counting_bound_of_tests _ (mul_nonneg hconstant (Real.rpow_nonneg hpR.le _)) _ f
  intro g v hg hv
  let scale := (1 + D.C₀) * (p : ℝ) ^ (1 - η / 9)
  have heach (i : Fin 2) : ‖(classes i).test g v‖ ≤ 2 * scale := by
    unfold PointwiseSquareClass.test
    have h₁ := projectedPhaseBranch_test_bound (classes i).high (highPhaseSpace_card p)
      D.C₀_pos.le (hE i) g v hg hv
    have h₂ := projectedPhaseBranch_test_bound (classes i).low (lowPhaseSpace_card p)
      D.C₀_pos.le (hE i) g v hg hv
    exact (norm_add_le _ _).trans (by dsimp [scale]; linarith)
  have hsum : ‖∑ i : Fin 2, (classes i).test g v‖ ≤ 4 * scale := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : Fin 2, (2 * scale) := Finset.sum_le_sum fun i _ => heach i
      _ = _ := by simp; ring
  rw [hsplit, norm_div, norm_pow, Complex.norm_natCast]
  apply (div_le_div_of_nonneg_right hsum (by positivity)).trans
  dsimp [scale]
  calc
    _ = (4 * (1 + D.C₀)) * ((p : ℝ) ^ (1 - η / 9) / p ^ (3 : ℕ)) := by ring
    _ ≤ _ := by rw [pointwise_rescale _ _ hpR]

theorem Theorem7EnergyInputs.implies_allUnit {η : ℝ} (D : Theorem7EnergyInputs η)
    (hη : 0 < η) : AllUnitWeylPowerSaving :=
  ⟨η / 9, 4 * (1 + D.C₀), by positivity, by linarith [D.C₀_pos], D.at_exponent⟩

theorem theorem7_algebraic_seven_halves (D : Theorem7EnergyInputs (1 / 2)) :
    AllUnitWeylBoundAt (1 / 18) (4 * (1 + D.C₀)) ∧
    AllUnitWeylPowerSaving ∧ FixedWeylPowerSaving := by
  have hu := D.implies_allUnit (by norm_num)
  have hex : (1 / 2 : ℝ) / 9 = 1 / 18 := by norm_num
  exact ⟨hex ▸ D.at_exponent, hu, allUnit_implies_fixed hu⟩

theorem theorem7_weil_seventeen_fifths (D : Theorem7EnergyInputs (3 / 5)) :
    AllUnitWeylBoundAt (1 / 15) (4 * (1 + D.C₀)) ∧
    AllUnitWeylPowerSaving ∧ FixedWeylPowerSaving := by
  have hu := D.implies_allUnit (by norm_num)
  have hex : (3 / 5 : ℝ) / 9 = 1 / 15 := by norm_num
  exact ⟨hex ▸ D.at_exponent, hu, allUnit_implies_fixed hu⟩

end Theorem7Assembly

end FareyGoldbach.PrimePowerWeilPointwise

