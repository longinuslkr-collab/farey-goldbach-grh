import Init

/-! Finite algebra for reflected prime-cycle packings. All analytical inputs
and all asymptotic estimates are outside the scope of this file. -/

namespace FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure

/-! The seven-edge polynomial template. -/

def vertexPowers (v : Fin 7) : Nat := ([0, 1, 3, 2, 4, 6, 8] : List Nat)[v.val]!

def triangle : List (Fin 7 × Fin 7 × Nat) :=
  [(0, 1, 0), (1, 2, 0), (2, 0, 0)]

def quadrilateral : List (Fin 7 × Fin 7 × Nat) :=
  [(3, 4, 0), (4, 5, 0), (5, 6, 0), (6, 3, 1)]

def edgePowers (edges : List (Fin 7 × Fin 7 × Nat)) : List Nat :=
  edges.map fun (a, b, j) => vertexPowers a + vertexPowers b + j

def signature (edges : List (Fin 7 × Fin 7 × Nat)) : Nat × Nat :=
  (edges.length % 2, (edges.map fun e => e.2.2).sum % 2)

theorem seven_exponents :
    edgePowers (triangle ++ quadrilateral) = [1, 4, 3, 6, 10, 14, 11] ∧
    (edgePowers (triangle ++ quadrilateral)).Nodup := by decide

theorem cycle_signatures :
    signature triangle = (1, 0) ∧ signature quadrilateral = (0, 1) := by decide

def vertexValue (t m : Int) (D : Nat) (v : Fin 7) : Int :=
  t ^ vertexPowers v * m ^ D * (m + 210 * t * (v.val + 1))

theorem edge_factorization (t m : Int) (D j : Nat) (a b : Fin 7) :
    t ^ j * (vertexValue t m D a * vertexValue t m D b) =
      t ^ (vertexPowers a + vertexPowers b + j) * m ^ (D + D) *
        (m + 210 * t * (a.val + 1)) * (m + 210 * t * (b.val + 1)) := by
  simp only [vertexValue, Int.pow_add]
  grind

def shifts (t : Int) : List Int := [1, 2, 3, 4, 5, 6, 7].map (210 * t * ·)

theorem shift_multiple (t v : Int) : (210 : Int) ∣ 210 * t * v :=
  ⟨t * v, Int.mul_assoc 210 t v⟩

def forbidden (p : Nat) (t : Int) : List Nat :=
  0 :: (shifts t).map fun h => ((-h) % (p : Int)).toNat

theorem small_local_avoidance (p : Nat) (t : Int)
    (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) :
    ∃ m, m < p ∧ m ∉ forbidden p t := by
  have hd : (p : Int) ∣ 210 := by
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hzero (a : Int) : (-(210 * t * a)) % (p : Int) = 0 := by
    apply Int.emod_eq_zero_of_dvd
    exact Int.dvd_neg.mpr (Int.dvd_trans hd (shift_multiple t a))
  have hzero1 : (-(210 * t)) % (p : Int) = 0 := by simpa using hzero 1
  refine ⟨1, ?_, ?_⟩
  · omega
  · simp [forbidden, shifts, hzero, hzero1]

theorem large_local_avoidance (p : Nat) (t : Int) (hp : 11 ≤ p) :
    ∃ m, m < p ∧ m ∉ forbidden p t := by
  classical
  by_cases h : ∃ m, m < p ∧ m ∉ forbidden p t
  · exact h
  · exfalso
    have hs : List.range 9 ⊆ forbidden p t := by
      intro m hm
      have hm9 := List.mem_range.mp hm
      have hmp : m < p := by omega
      by_cases hz : m ∈ forbidden p t
      · exact hz
      · exact False.elim (h ⟨m, hmp, hz⟩)
    have hl := (List.nodup_range (n := 9)).length_le_of_subset hs
    simp [forbidden, shifts] at hl

/-! The three labels at 784. A color is either zero or one and loops can
be ignored since the impossibility holds even without a distinctness test. -/

def primeLabel (n : Nat) : Prop :=
  2 ≤ n ∧ (List.range n).all (fun d => decide (d < 2 ∨ n % d ≠ 0)) = true

theorem primeLabel_spec (n : Nat) :
    primeLabel n ↔ 2 ≤ n ∧ ∀ d, 2 ≤ d → d < n → n % d ≠ 0 := by
  simp only [primeLabel, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro ⟨hn, h⟩
    exact ⟨hn, fun d hd hdn => (h d hdn).resolve_left (Nat.not_lt.mpr hd)⟩
  · intro ⟨hn, h⟩
    exact ⟨hn, fun d hdn => if hd : d < 2 then Or.inl hd else Or.inr (h d (by omega) hdn)⟩

instance (n : Nat) : Decidable (primeLabel n) :=
  inferInstanceAs (Decidable (_ ∧ _ = true))

set_option maxRecDepth 4096 in
theorem labels_784_square :
    primeLabel 709 ∧ primeLabel 773 ∧ primeLabel 751 ∧
    (784 - 709) * (784 - 773) * (784 - 751) = 165 ^ 2 := by decide

def edgeWithLabel (n t a b : Nat) : Prop := n = a * b ∨ n = t * (a * b)

private theorem no_product_triangle (a b c : Nat) :
    ¬ ((a * b = 75 ∨ a * b = 25) ∧ b * c = 11 ∧
       (c * a = 33 ∨ c * a = 11)) := by
  intro ⟨hab, hbc, hca⟩
  have hb11 : b ∣ 11 := ⟨c, hbc.symm⟩
  have hb : b = 1 := by
    rcases hab with h | h
    · have hb75 : b ∣ 75 := ⟨a, by rw [Nat.mul_comm, h]⟩
      have hh : b ∣ 1 := Nat.dvd_gcd hb75 hb11
      exact Nat.dvd_one.mp hh
    · have hb25 : b ∣ 25 := ⟨a, by rw [Nat.mul_comm, h]⟩
      have hh : b ∣ 1 := Nat.dvd_gcd hb25 hb11
      exact Nat.dvd_one.mp hh
  subst b
  simp only [Nat.mul_one, Nat.one_mul] at hab hbc
  subst c
  omega

theorem no_same_label_triangle_784 :
    ¬ ∃ a b c : Nat,
      edgeWithLabel (784 - 709) 3 a b ∧
      edgeWithLabel (784 - 773) 3 b c ∧
      edgeWithLabel (784 - 751) 3 c a := by
  intro ⟨a, b, c, ha, hb, hc⟩
  apply no_product_triangle a b c
  change 75 = a * b ∨ 75 = 3 * (a * b) at ha
  change 11 = b * c ∨ 11 = 3 * (b * c) at hb
  change 33 = c * a ∨ 33 = 3 * (c * a) at hc
  omega

theorem no_same_label_triangle_784_any_order (l1 l2 l3 a b c : Nat)
    (hp : [l1, l2, l3].Perm [709, 773, 751]) :
    ¬ (edgeWithLabel (784 - l1) 3 a b ∧
      edgeWithLabel (784 - l2) 3 b c ∧
      edgeWithLabel (784 - l3) 3 c a) := by
  have h1 : l1 ∈ ([709, 773, 751] : List Nat) := hp.mem_iff.mp (by simp)
  have h2 : l2 ∈ ([709, 773, 751] : List Nat) := hp.mem_iff.mp (by simp)
  have h3 : l3 ∈ ([709, 773, 751] : List Nat) := hp.mem_iff.mp (by simp)
  have hn := hp.symm.nodup (show ([709, 773, 751] : List Nat).Nodup by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2 h3
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hn
  have horder :
      (l1 = 709 ∧ l2 = 773 ∧ l3 = 751) ∨ (l1 = 709 ∧ l2 = 751 ∧ l3 = 773) ∨
      (l1 = 773 ∧ l2 = 709 ∧ l3 = 751) ∨ (l1 = 773 ∧ l2 = 751 ∧ l3 = 709) ∨
      (l1 = 751 ∧ l2 = 709 ∧ l3 = 773) ∨ (l1 = 751 ∧ l2 = 773 ∧ l3 = 709) := by
    rcases h1 with rfl | rfl | rfl <;>
      rcases h2 with rfl | rfl | rfl <;>
      rcases h3 with rfl | rfl | rfl <;>
      simp_all
  have flip {n u v : Nat} (h : edgeWithLabel n 3 u v) : edgeWithLabel n 3 v u := by
    simpa only [edgeWithLabel, Nat.mul_comm v u] using h
  intro ⟨ha, hb, hc⟩
  apply no_same_label_triangle_784
  rcases horder with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨a, b, c, ha, hb, hc⟩
  · exact ⟨b, a, c, flip ha, flip hc, flip hb⟩
  · exact ⟨c, b, a, flip hb, flip ha, flip hc⟩
  · exact ⟨c, a, b, hc, ha, hb⟩
  · exact ⟨b, c, a, hb, hc, ha⟩
  · exact ⟨a, c, b, flip hc, flip hb, flip ha⟩

/-! Observable rows act by binary dot product on each sample column. -/

def observe (f : Nat → Bool) : List Nat → Bool
  | [] => false
  | i :: is => f i ^^ observe f is

theorem observe_xor (f g : Nat → Bool) (column : List Nat) :
    observe (fun i => f i ^^ g i) column = (observe f column ^^ observe g column) := by
  induction column with
  | nil => rfl
  | cons i is ih =>
    simp only [observe, ih]
    cases f i <;> cases g i <;> cases observe f is <;> cases observe g is <;> decide

theorem observable_quotient (f g : Nat → Bool) (columns : List (List Nat)) :
    (∀ c ∈ columns, observe f c = observe g c) ↔
      ∀ c ∈ columns, observe (fun i => f i ^^ g i) c = false := by
  constructor <;> intro h c hc
  · rw [observe_xor, h c hc]
    cases observe g c <;> decide
  · have hh := h c hc
    rw [observe_xor] at hh
    cases hf : observe f c <;> cases hg : observe g c <;> simp [hf, hg] at hh ⊢

theorem invisible_row (f : Nat → Bool) (q : Nat) (c : List Nat) (h : q ∉ c) :
    observe (fun i => if i = q then !(f i) else f i) c = observe f c := by
  induction c with
  | nil => rfl
  | cons i is ih =>
    simp only [List.mem_cons, not_or] at h
    simp [observe, Ne.symm h.1, ih h.2]

/-! The phase identity also covers a character extended by zero to
nonunits. Cancellation needs unit normalization only at the shared factor. -/

theorem phase_cancel {G S : Type} [Mul G] [Mul S] [OfNat S 1]
    (χ : G → S) (conj : S → S)
    (map_mul : ∀ x y, χ (x * y) = χ x * χ y)
    (conj_mul : ∀ x y, conj (x * y) = conj x * conj y)
    (assoc : ∀ x y z : S, (x * y) * z = x * (y * z))
    (comm : ∀ x y : S, x * y = y * x)
    (one_mul : ∀ x : S, 1 * x = x)
    (dr x d1 d2 : G) (unit_dr : χ dr * conj (χ dr) = 1) :
    χ (dr * x) * conj (χ (dr * (d1 * d2))) =
      χ x * (conj (χ d1) * conj (χ d2)) := by
  simp only [map_mul, conj_mul]
  calc
    (χ dr * χ x) * (conj (χ dr) * (conj (χ d1) * conj (χ d2))) =
        (χ dr * conj (χ dr)) * (χ x * (conj (χ d1) * conj (χ d2))) := by
          rw [assoc, ← assoc (χ x), comm (χ x), ← assoc (χ dr)]
          rw [← assoc (χ dr) (conj (χ dr)) (χ x), assoc (χ dr * conj (χ dr))]
    _ = χ x * (conj (χ d1) * conj (χ d2)) := by rw [unit_dr, one_mul]

theorem shared_residue_phase {S : Type} [Mul S] [OfNat S 1]
    (χ : Int → S) (conj : S → S) (d : Nat)
    (map_mul : ∀ x y, χ (x * y) = χ x * χ y)
    (conj_mul : ∀ x y, conj (x * y) = conj x * conj y)
    (assoc : ∀ x y z : S, (x * y) * z = x * (y * z))
    (comm : ∀ x y : S, x * y = y * x)
    (one_mul : ∀ x : S, 1 * x = x)
    (unit_norm : ∀ x : Int, Nat.gcd x.natAbs d = 1 → χ x * conj (χ x) = 1)
    (dr w n d1 d2 : Int) (hdr : Nat.gcd dr.natAbs d = 1) :
    χ (dr * (w - n * d1 * d2)) * conj (χ (dr * d1 * d2)) =
      χ (w - n * d1 * d2) * conj (χ d1) * conj (χ d2) := by
  rw [Int.mul_assoc dr, assoc]
  exact phase_cancel χ conj map_mul conj_mul assoc comm one_mul
    dr (w - n * d1 * d2) d1 d2 (unit_norm dr hdr)

theorem physical_edge_factorization (dr w n d1 d2 : Int) :
    -(dr * w - n * (dr * d1 * d2)) = dr * (n * d1 * d2 - w) := by grind

/-! Fixed-order truncation of the parity polynomial. The Pascal recurrences
give the error bound with no real-analysis or independence assumptions. -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, r + 1 => choose k (r + 1) + choose k r

def parityPower : Nat → Int
  | 0 => 1
  | k + 1 => -parityPower k

def partialBinomial : Nat → Nat → Int
  | _, 0 => 0
  | 0, _ + 1 => 1
  | k + 1, r + 1 => partialBinomial k (r + 1) - 2 * partialBinomial k r

theorem partialBinomial_order (k r : Nat) :
    partialBinomial k (r + 1) = partialBinomial k r + (-2 : Int)^r * (choose k r : Int) := by
  induction k generalizing r with
  | zero =>
    cases r <;> simp [partialBinomial, choose]
  | succ k ih =>
    cases r with
    | zero =>
      simp [partialBinomial, choose, ih 0]
    | succ r =>
      simp only [partialBinomial, choose, Int.natCast_add, Int.pow_succ]
      have h1 := ih (r + 1)
      have h2 := ih r
      simp only [Int.pow_succ] at h1
      grind

def momentBound (k r : Nat) : Int := 2^r * (choose k r : Int)

theorem parity_truncation_error (k r : Nat) :
    -momentBound k r ≤ parityPower k - partialBinomial k r ∧
    parityPower k - partialBinomial k r ≤ momentBound k r := by
  induction k generalizing r with
  | zero =>
    cases r <;> simp [momentBound, parityPower, partialBinomial, choose] <;> decide
  | succ k ih =>
    cases r with
    | zero =>
      have h := ih 0
      simp [momentBound, choose, parityPower, partialBinomial] at h ⊢
      omega
    | succ r =>
      have h1 := ih (r + 1)
      have h2 := ih r
      have hm : momentBound (k + 1) (r + 1) =
          momentBound k (r + 1) + 2 * momentBound k r := by
        simp only [momentBound, choose, Int.natCast_add, Int.pow_succ]
        grind
      rw [hm]
      simp only [parityPower, partialBinomial]
      omega

def cappedBit (valuation cap : Nat) : Nat := min valuation cap % 2

theorem valuation_cap (valuation cap : Nat) (h : valuation ≤ cap) :
    cappedBit valuation cap = valuation % 2 := by simp [cappedBit, Nat.min_eq_left h]

/-! Finite rational sums for error terms and positive marks. -/

def total {α : Type} (xs : List α) (f : α → Rat) : Rat :=
  (xs.map f).sum

private theorem total_nonneg {α : Type} (xs : List α) (f : α → Rat)
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ total xs f := by
  induction xs with
  | nil =>
    change (0 : Rat) ≤ 0
    decide
  | cons x xs ih =>
    have hx := h x (by simp)
    have hr := ih fun y hy => h y (by simp [hy])
    simp only [total, List.map_cons, List.sum_cons] at hr ⊢
    grind

private theorem cross_term {α : Type} (xs : List α) (w a b : α → Rat) (u v : Rat) :
    u*u * total xs (fun x => w x * (b x * b x)) +
      v*v * total xs (fun x => w x * (a x * a x)) -
      2*u*v * total xs (fun x => w x * (a x * b x)) =
    total xs (fun x => w x * ((u*b x - v*a x) * (u*b x - v*a x))) := by
  induction xs with
  | nil => simp [total]; grind
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    grind

theorem weighted_cauchy_schwarz {α : Type} (xs : List α) (w a b : α → Rat)
    (hw : ∀ x ∈ xs, 0 ≤ w x) :
    total xs (fun x => w x * (a x * b x)) * total xs (fun x => w x * (a x * b x)) ≤
      total xs (fun x => w x * (a x * a x)) * total xs (fun x => w x * (b x * b x)) := by
  induction xs with
  | nil =>
    change (0 : Rat) * 0 ≤ 0 * 0
    exact Rat.le_refl
  | cons x xs ih =>
    have hwr : ∀ y ∈ xs, 0 ≤ w y := fun y hy => hw y (by simp [hy])
    have hh := ih hwr
    have hp := total_nonneg xs
      (fun y => w y * ((a x*b y - b x*a y) * (a x*b y - b x*a y)))
      (fun y hy => Rat.mul_nonneg (hwr y hy) (by
        by_cases hs : 0 ≤ a x*b y - b x*a y
        · exact Rat.mul_nonneg hs hs
        · have hneg : 0 ≤ -(a x*b y - b x*a y) := by grind
          have ht := Rat.mul_nonneg hneg hneg
          grind))
    rw [← cross_term xs w a b (a x) (b x)] at hp
    have hm := Rat.mul_nonneg (hw x (by simp)) hp
    simp only [total, List.map_cons, List.sum_cons] at hm hh ⊢
    grind

def mark (b : Bool) : Rat := if b then 1 else 0

private theorem mark_square (b : Bool) : mark b * mark b = mark b := by
  cases b <;> simp [mark] <;> grind

theorem graph_selection_cauchy {α : Type} (xs : List α) (w g : α → Rat) (bad : α → Bool)
    (hw : ∀ x ∈ xs, 0 ≤ w x) :
    total xs (fun x => w x * (mark (bad x) * g x)) *
      total xs (fun x => w x * (mark (bad x) * g x)) ≤
    total xs (fun x => w x * mark (bad x)) *
      total xs (fun x => w x * (g x * g x)) := by
  simpa only [mark_square] using weighted_cauchy_schwarz xs w (fun x => mark (bad x)) g hw

theorem positive_mark_exists {α : Type} (xs : List α) (w : α → Rat)
    (good : α → Bool) (reference error : Rat) (hm : error < reference)
    (h : reference - error ≤ total xs (fun x => w x * mark (good x))) :
    ∃ x ∈ xs, good x = true := by
  have hpos : 0 < total xs (fun x => w x * mark (good x)) := by grind
  clear h hm reference error
  induction xs with
  | nil => simp [total] at hpos
  | cons x xs ih =>
    by_cases hg : good x = true
    · exact ⟨x, by simp, hg⟩
    · have hf : good x = false := by cases he : good x <;> simp [he] at hg ⊢
      have hp : 0 < total xs (fun y => w y * mark (good y)) := by
        change 0 < w x * mark (good x) + total xs (fun y => w y * mark (good y)) at hpos
        rwa [show mark (good x) = 0 by simp [mark, hf], Rat.mul_zero, Rat.zero_add] at hpos
      obtain ⟨y, hy, hy'⟩ := ih hp
      exact ⟨y, by simp [hy], hy'⟩

def evenBit : Nat → Bool
  | 0 => true
  | k + 1 => !(evenBit k)

theorem evenBit_spec (k : Nat) : evenBit k = true ↔ k % 2 = 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    cases h : evenBit k <;> simp [evenBit, h] at ih ⊢ <;> omega

theorem parity_as_mark (k : Nat) : (parityPower k : Rat) = 2 * mark (evenBit k) - 1 := by
  induction k with
  | zero => simp [parityPower, evenBit, mark]; grind
  | succ k ih =>
    rw [parityPower, Rat.intCast_neg, ih]
    cases h : evenBit k <;> simp [evenBit, h, mark] <;> grind

def truncatedMark (k r : Nat) : Rat := (1 + (partialBinomial k r : Rat)) / 2

def markError (k r : Nat) : Rat := (momentBound k r : Rat) / 2

theorem truncated_mark_two_sided (k r : Nat) :
    truncatedMark k r - markError k r ≤ mark (evenBit k) ∧
    mark (evenBit k) ≤ truncatedMark k r + markError k r := by
  obtain ⟨hl, hu⟩ := parity_truncation_error k r
  have hl' := Rat.intCast_le_intCast.mpr hl
  have hu' := Rat.intCast_le_intCast.mpr hu
  simp only [Rat.intCast_neg, Rat.intCast_sub, parity_as_mark] at hl' hu'
  unfold truncatedMark markError
  grind

theorem weighted_truncated_mark {α : Type} (xs : List α) (w : α → Rat) (k : α → Nat)
    (r : Nat) (hw : ∀ x ∈ xs, 0 ≤ w x) :
    total xs (fun x => w x * truncatedMark (k x) r) -
      total xs (fun x => w x * markError (k x) r) ≤
      total xs (fun x => w x * mark (evenBit (k x))) ∧
    total xs (fun x => w x * mark (evenBit (k x))) ≤
      total xs (fun x => w x * truncatedMark (k x) r) +
      total xs (fun x => w x * markError (k x) r) := by
  induction xs with
  | nil =>
    change (0 : Rat) - 0 ≤ 0 ∧ (0 : Rat) ≤ 0 + 0
    grind
  | cons x xs ih =>
    obtain ⟨hl, hu⟩ := ih fun y hy => hw y (by simp [hy])
    obtain ⟨hlx, hux⟩ := truncated_mark_two_sided (k x) r
    have hwl := Rat.mul_le_mul_of_nonneg_left hlx (hw x (by simp))
    have hwu := Rat.mul_le_mul_of_nonneg_left hux (hw x (by simp))
    simp only [total, List.map_cons, List.sum_cons] at hl hu ⊢
    grind

theorem weighted_positive_proportion {α : Type} (xs : List α) (w : α → Rat) (k : α → Nat)
    (r : Nat) (hw : ∀ x ∈ xs, 0 ≤ w x) (τ : Rat) (hp : 0 < τ)
    (hm : τ ≤ total xs (fun x => w x * truncatedMark (k x) r) -
      total xs (fun x => w x * markError (k x) r)) :
    τ ≤ total xs (fun x => w x * mark (evenBit (k x))) ∧
    ∃ x ∈ xs, k x % 2 = 0 := by
  have h := (weighted_truncated_mark xs w k r hw).1
  have hτ : τ ≤ total xs (fun x => w x * mark (evenBit (k x))) := by grind
  obtain ⟨x, hx, he⟩ := positive_mark_exists xs w (fun y => evenBit (k y))
    τ 0 hp (by grind)
  exact ⟨hτ, x, hx, (evenBit_spec (k x)).mp he⟩

/-! Degree-normalized adjacency evaluated on test vectors. An edge list
contains each undirected edge once, without loops. The normalized vector
has coordinates sqrt(degree) times the endpoint test values. -/

def degreeMass (edges : List (Rat × Rat)) : Rat :=
  total edges fun (a, b) => a*a + b*b

def adjacencyEnergy (edges : List (Rat × Rat)) : Rat :=
  total edges fun (a, b) => 2*a*b

def signlessEnergy (edges : List (Rat × Rat)) : Rat :=
  total edges fun (a, b) => (a+b)*(a+b)

theorem signless_identity (edges : List (Rat × Rat)) :
    signlessEnergy edges = degreeMass edges + adjacencyEnergy edges := by
  induction edges with
  | nil =>
    change (0 : Rat) = 0 + 0
    grind
  | cons e edges ih =>
    rcases e with ⟨a, b⟩
    simp only [degreeMass, adjacencyEnergy, signlessEnergy, total, List.map_cons, List.sum_cons] at ih ⊢
    grind

inductive TestValue
  | negative | zero | positive
  deriving DecidableEq

def TestValue.value : TestValue → Rat
  | .negative => -1
  | .zero => 0
  | .positive => 1

abbrev TestEdge := TestValue × TestValue

def boundary (e : TestEdge) : Bool :=
  (e.1 == .zero) ^^ (e.2 == .zero)

def monochrome (e : TestEdge) : Bool :=
  !(e.1 == .zero) && (e.1 == e.2)

def occupied (e : TestEdge) : Bool :=
  !(e.1 == .zero) && !(e.2 == .zero)

def evaluateEdges (xs : List TestEdge) : List (Rat × Rat) :=
  xs.map fun (a, b) => (a.value, b.value)

def cutDefect (xs : List TestEdge) : Rat :=
  4 * total xs (fun e => mark (monochrome e)) + total xs (fun e => mark (boundary e))

def cutMass (xs : List TestEdge) : Rat :=
  2 * total xs (fun e => mark (occupied e)) + total xs (fun e => mark (boundary e))

private theorem cut_single_edge (a b : TestValue) :
    (a.value + b.value) * (a.value + b.value) =
      4 * mark (monochrome (a, b)) + mark (boundary (a, b)) ∧
    a.value*a.value + b.value*b.value =
      2 * mark (occupied (a, b)) + mark (boundary (a, b)) := by
  cases a <;> cases b <;> simp [TestValue.value, mark, boundary, monochrome, occupied] <;> grind

theorem cut_energy_formula (xs : List TestEdge) :
    signlessEnergy (evaluateEdges xs) = cutDefect xs ∧
    degreeMass (evaluateEdges xs) = cutMass xs := by
  induction xs with
  | nil =>
    change (0 : Rat) = 4 * 0 + 0 ∧ (0 : Rat) = 2 * 0 + 0
    grind
  | cons e xs ih =>
    rcases e with ⟨a, b⟩
    obtain ⟨he, hm⟩ := ih
    obtain ⟨h1, h2⟩ := cut_single_edge a b
    change (a.value+b.value)*(a.value+b.value) + signlessEnergy (evaluateEdges xs) =
      4 * (mark (monochrome (a,b)) + total xs (fun e => mark (monochrome e))) +
        (mark (boundary (a,b)) + total xs (fun e => mark (boundary e))) ∧
      a.value*a.value + b.value*b.value + degreeMass (evaluateEdges xs) =
      2 * (mark (occupied (a,b)) + total xs (fun e => mark (occupied e))) +
        (mark (boundary (a,b)) + total xs (fun e => mark (boundary e)))
    rw [he, hm, h1, h2]
    unfold cutDefect cutMass
    grind

theorem normalized_cut_bound (xs : List TestEdge) (eigenvalue : Rat)
    (hm : 0 < cutMass xs)
    (variational : eigenvalue * degreeMass (evaluateEdges xs) ≤ adjacencyEnergy (evaluateEdges xs)) :
    1 + eigenvalue ≤ cutDefect xs / cutMass xs := by
  obtain ⟨he, hd⟩ := cut_energy_formula xs
  have hi := signless_identity (evaluateEdges xs)
  rw [he, hd] at hi
  rw [hd] at variational
  have hn : cutMass xs ≠ 0 := by grind
  have hinv := Rat.mul_inv_cancel (cutMass xs) hn
  apply Rat.le_of_mul_le_mul_right _ hm
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((cutMass xs)⁻¹), hinv, Rat.mul_one,
    Rat.add_mul, Rat.one_mul, hi]
  grind

theorem supported_bipartite_bound (xs : List TestEdge) (eigenvalue : Rat)
    (hm : 0 < cutMass xs)
    (variational : eigenvalue * degreeMass (evaluateEdges xs) ≤ adjacencyEnergy (evaluateEdges xs))
    (hcross : ∀ e ∈ xs, monochrome e = false) :
    1 + eigenvalue ≤ total xs (fun e => mark (boundary e)) / cutMass xs := by
  have hz : total xs (fun e => mark (monochrome e)) = 0 := by
    clear hm variational
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      have he := hcross e (by simp)
      have hs := ih fun e' he' => hcross e' (by simp [he'])
      change mark (monochrome e) + total xs (fun e => mark (monochrome e)) = 0
      rw [hs, he]
      simp [mark, Rat.zero_add]
  have hb := normalized_cut_bound xs eigenvalue hm variational
  unfold cutDefect at hb
  rwa [hz, Rat.mul_zero, Rat.zero_add] at hb


end FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure
