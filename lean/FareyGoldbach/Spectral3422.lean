module

public import FareyGoldbach.SpectralNineEighths
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false

@[expose] public section

namespace Spectral3422

noncomputable section

open Set Filter SpectralNineEighths
open scoped Topology

/-! ## Geometry of the new region -/

def directed3422 (a b : ℝ) : Prop :=
  1 < a + b ∧ b < 6 / 11 ∧ 5 * a + 2 * b < 4 ∧ 264 * a + 713 * b < 542

def closed3422 (a b : ℝ) : Prop :=
  1 ≤ a + b ∧ b ≤ 6 / 11 ∧ 5 * a + 2 * b ≤ 4 ∧ 264 * a + 713 * b ≤ 542

def vertex : Fin 4 → ℚ × ℚ :=
  ![(5 / 11, 6 / 11), (421 / 726, 6 / 11),
    (1768 / 3037, 1654 / 3037), (2 / 3, 1 / 3)]

def realVertex (i : Fin 4) : ℝ × ℝ := ((vertex i).1, (vertex i).2)

/-- The closed top edge of the new component, before the inward contraction. -/
def frontier (a b : ℝ) : Prop := (a, b) ∈ segment ℝ (realVertex 1) (realVertex 2)

def upper3422 (a : ℝ) : ℝ := min (6 / 11) (min ((542 - 264 * a) / 713) ((4 - 5 * a) / 2))

def upper3422Pieces (a : ℝ) : ℝ :=
  if a ≤ 421 / 726 then 6 / 11
  else if a ≤ 1768 / 3037 then (542 - 264 * a) / 713
  else (4 - 5 * a) / 2

theorem directed3422_closed {a b : ℝ} (h : directed3422 a b) : closed3422 a b :=
  ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

theorem closed3422_abscissa {a b : ℝ} (h : closed3422 a b) : 5 / 11 ≤ a ∧ a ≤ 2 / 3 :=
  ⟨by linarith [h.1, h.2.1], by linarith [h.1, h.2.2.1]⟩

theorem directed3422_iff_upper (a b : ℝ) : directed3422 a b ↔ 1 - a < b ∧ b < upper3422 a := by
  simp only [directed3422, upper3422, lt_min_iff]
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
    exact ⟨by linarith, h₂, by linarith, by linarith⟩

theorem closed3422_iff_upper (a b : ℝ) : closed3422 a b ↔ 1 - a ≤ b ∧ b ≤ upper3422 a := by
  simp only [closed3422, upper3422, le_min_iff]
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
    exact ⟨by linarith, h₂, by linarith, by linarith⟩

theorem upper3422_eq_pieces (a : ℝ) : upper3422 a = upper3422Pieces a := by
  unfold upper3422 upper3422Pieces
  split_ifs with h₁ h₂
  · exact min_eq_left (le_min (by linarith) (by linarith))
  · rw [min_eq_left (show (542 - 264 * a) / 713 ≤ (4 - 5 * a) / 2 by linarith),
      min_eq_right (show (542 - 264 * a) / 713 ≤ 6 / 11 by linarith)]
  · rw [min_eq_right (show (4 - 5 * a) / 2 ≤ (542 - 264 * a) / 713 by linarith),
      min_eq_right (show (4 - 5 * a) / 2 ≤ 6 / 11 by linarith)]

private theorem geom_affine_segment {l r u v m c a b : ℝ} (hlr : l < r)
    (hu : u = m * l + c) (hv : v = m * r + c) :
    (a, b) ∈ segment ℝ (l, u) (r, v) ↔ l ≤ a ∧ a ≤ r ∧ b = m * a + c := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ht, he⟩
    have hx : (1 - t) * l + t * r = a := congrArg Prod.fst he
    have hy : (1 - t) * u + t * v = b := congrArg Prod.snd he
    refine ⟨?_, ?_, ?_⟩
    · nlinarith only [hx, mul_nonneg ht.1 (sub_nonneg.mpr hlr.le)]
    · nlinarith only [hx, mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hlr.le)]
    rw [hu, hv] at hy
    calc
      b = (1 - t) * (m * l + c) + t * (m * r + c) := hy.symm
      _ = m * ((1 - t) * l + t * r) + c := by ring
      _ = m * a + c := by rw [hx]
  · rintro ⟨hla, har, hb⟩
    let t := (a - l) / (r - l)
    have hden := sub_pos.mpr hlr
    have hx : (1 - t) * l + t * r = a := by
      dsimp [t]
      field_simp
      ring
    refine ⟨t, ⟨div_nonneg (sub_nonneg.mpr hla) hden.le, ?_⟩, Prod.ext hx ?_⟩
    · exact (div_le_iff₀ hden).mpr (by linarith)
    change (1 - t) * u + t * v = b
    rw [hu, hv, hb, ← hx]
    ring

theorem frontier_iff (a b : ℝ) : frontier a b ↔
    421 / 726 ≤ a ∧ a ≤ 1768 / 3037 ∧ 264 * a + 713 * b = 542 := by
  unfold frontier
  have h := geom_affine_segment (l := 421 / 726) (r := 1768 / 3037) (u := 6 / 11)
    (v := 1654 / 3037) (m := -(264 / 713)) (c := 542 / 713) (a := a) (b := b)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show realVertex 1 = (421 / 726, 6 / 11) by norm_num [realVertex, vertex],
    show realVertex 2 = (1768 / 3037, 1654 / 3037) by norm_num [realVertex, vertex], h]
  constructor <;> rintro ⟨hl, hr, hh⟩ <;> exact ⟨hl, hr, by linarith⟩

theorem frontier_closed3422 {a b : ℝ} (h : frontier a b) : closed3422 a b := by
  obtain ⟨hl, hr, he⟩ := (frontier_iff a b).mp h
  exact ⟨by linarith, by linarith, by linarith, he.le⟩

theorem frontier_ordinate_bounds {a b : ℝ} (h : frontier a b) :
    1654 / 3037 ≤ b ∧ b ≤ 6 / 11 := by
  obtain ⟨hl, hr, he⟩ := (frontier_iff a b).mp h
  exact ⟨by linarith, by linarith⟩

theorem frontier_iff_ordinate (a b : ℝ) : frontier a b ↔
    264 * a + 713 * b = 542 ∧ 1654 / 3037 ≤ b ∧ b ≤ 6 / 11 := by
  rw [frontier_iff]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem real_vertex_closed3422 (i : Fin 4) : closed3422 (realVertex i).1 (realVertex i).2 := by
  fin_cases i <;> norm_num [realVertex, vertex, closed3422]

private theorem geom_blend_le {u v c s t : ℝ} (hu : u ≤ c) (hv : v ≤ c)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) : s * u + t * v ≤ c := by
  calc
    s * u + t * v ≤ s * c + t * c :=
      add_le_add (mul_le_mul_of_nonneg_left hu hs) (mul_le_mul_of_nonneg_left hv ht)
    _ = c := by rw [← add_mul, hst, one_mul]

private theorem geom_convex_affine_le (m n c : ℝ) :
    Convex ℝ {p : ℝ × ℝ | m * p.1 + n * p.2 ≤ c} := by
  intro x hx y hy s t hs ht hst
  change m * (s * x.1 + t * y.1) + n * (s * x.2 + t * y.2) ≤ c
  change m * x.1 + n * x.2 ≤ c at hx
  change m * y.1 + n * y.2 ≤ c at hy
  nlinarith only [geom_blend_le hx hy hs ht hst]

theorem convex_closed3422 : Convex ℝ {p : ℝ × ℝ | closed3422 p.1 p.2} := by
  have hm : {p : ℝ × ℝ | closed3422 p.1 p.2} =
      {p | -1 * p.1 + -1 * p.2 ≤ -1} ∩ {p | 0 * p.1 + 1 * p.2 ≤ 6 / 11} ∩
      {p | 5 * p.1 + 2 * p.2 ≤ 4} ∩ {p | 264 * p.1 + 713 * p.2 ≤ 542} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, closed3422, zero_mul, zero_add, one_mul]
    constructor
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      exact ⟨⟨⟨by linarith, h₂⟩, h₃⟩, h₄⟩
    · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
      exact ⟨by linarith, h₂, h₃, h₄⟩
  rw [hm]
  exact (((geom_convex_affine_le (-1) (-1) (-1)).inter (geom_convex_affine_le 0 1 (6 / 11))).inter
    (geom_convex_affine_le 5 2 4)).inter (geom_convex_affine_le 264 713 542)

private theorem geom_vertical_segment {l b u a : ℝ} (hl : l ≤ b) (hu : b ≤ u) :
    (a, b) ∈ segment ℝ (a, l) (a, u) := by
  rcases lt_or_eq_of_le (hl.trans hu) with h | rfl
  · rw [segment_eq_image]
    let t := (b - l) / (u - l)
    have hd := sub_pos.mpr h
    refine ⟨t, ⟨div_nonneg (sub_nonneg.mpr hl) hd.le, (div_le_iff₀ hd).mpr (by linarith)⟩,
      Prod.ext ?_ ?_⟩
    · change (1 - t) * a + t * a = a
      ring
    · change (1 - t) * l + t * u = b
      dsimp [t]
      field_simp
      ring
  · have hb := hl.antisymm hu
    rw [← hb]
    exact left_mem_segment ℝ (a, l) (a, l)

theorem closed3422_iff_convexHull_vertices (a b : ℝ) : closed3422 a b ↔
    (a, b) ∈ convexHull ℝ (range realVertex) := by
  constructor
  · intro h
    have ⟨hla, hra⟩ := closed3422_abscissa h
    have ⟨hlb, hrb⟩ := (closed3422_iff_upper a b).mp h
    have hc : ∀ i : Fin 4, realVertex i ∈ range realVertex := fun i => ⟨i, rfl⟩
    have hlo : (a, 1 - a) ∈ convexHull ℝ (range realVertex) := by
      apply segment_subset_convexHull (hc 0) (hc 3)
      rw [show realVertex 0 = (5 / 11, 6 / 11) by norm_num [realVertex, vertex],
        show realVertex 3 = (2 / 3, 1 / 3) by norm_num [realVertex, vertex]]
      exact (geom_affine_segment (m := -1) (c := 1) (by norm_num) (by norm_num) (by norm_num)).mpr
        ⟨hla, hra, by ring⟩
    have hhi : (a, upper3422 a) ∈ convexHull ℝ (range realVertex) := by
      rw [upper3422_eq_pieces]
      unfold upper3422Pieces
      split_ifs with h₁ h₂
      · apply segment_subset_convexHull (hc 0) (hc 1)
        rw [show realVertex 0 = (5 / 11, 6 / 11) by norm_num [realVertex, vertex],
          show realVertex 1 = (421 / 726, 6 / 11) by norm_num [realVertex, vertex]]
        exact (geom_affine_segment (m := 0) (c := 6 / 11) (by norm_num) (by norm_num)
          (by norm_num)).mpr ⟨hla, h₁, by ring⟩
      · apply segment_subset_convexHull (hc 1) (hc 2)
        rw [show realVertex 1 = (421 / 726, 6 / 11) by norm_num [realVertex, vertex],
          show realVertex 2 = (1768 / 3037, 1654 / 3037) by norm_num [realVertex, vertex]]
        exact (geom_affine_segment (m := -(264 / 713)) (c := 542 / 713) (by norm_num)
          (by norm_num) (by norm_num)).mpr ⟨le_of_not_ge h₁, h₂, by ring⟩
      · apply segment_subset_convexHull (hc 2) (hc 3)
        rw [show realVertex 2 = (1768 / 3037, 1654 / 3037) by norm_num [realVertex, vertex],
          show realVertex 3 = (2 / 3, 1 / 3) by norm_num [realVertex, vertex]]
        exact (geom_affine_segment (m := -(5 / 2)) (c := 2) (by norm_num) (by norm_num)
          (by norm_num)).mpr ⟨le_of_not_ge h₂, hra, by ring⟩
    exact (convex_convexHull ℝ (range realVertex)).segment_subset hlo hhi (geom_vertical_segment hlb hrb)
  · intro hh
    exact convexHull_min (s := range realVertex)
      (by rintro _ ⟨i, rfl⟩; exact real_vertex_closed3422 i) convex_closed3422 hh

theorem closed3422_affine_bound {a b : ℝ} (h : closed3422 a b) (m n c : ℝ)
    (hv : ∀ i, m * (realVertex i).1 + n * (realVertex i).2 ≤ c) : m * a + n * b ≤ c := by
  exact convexHull_min (s := range realVertex) (by rintro _ ⟨i, rfl⟩; exact hv i) (geom_convex_affine_le m n c)
    ((closed3422_iff_convexHull_vertices a b).mp h)

private theorem geom_cont_upper3422 : Continuous upper3422 := by
  unfold upper3422
  exact continuous_const.min ((by fun_prop : Continuous fun a : ℝ => (542 - 264 * a) / 713).min
    (by fun_prop))

private theorem geom_cont_lower : Continuous (fun p : ℝ × ℝ => 1 - p.1) :=
  continuous_const.sub continuous_fst

theorem directed3422_isOpen : IsOpen {p : ℝ × ℝ | directed3422 p.1 p.2} := by
  simp only [directed3422_iff_upper]
  exact (isOpen_lt geom_cont_lower continuous_snd).inter
    (isOpen_lt continuous_snd (geom_cont_upper3422.comp continuous_fst))

private theorem geom_strict_blend {u v c t : ℝ} (hu : u ≤ c) (hv : v < c)
    (ht : 0 < t) (ht' : t ≤ 1) : (1 - t) * u + t * v < c := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hu), mul_pos ht (sub_pos.mpr hv)]

private def geomTowards (a b t : ℝ) : ℝ × ℝ :=
  ((1 - t) * a + t * (11 / 20), (1 - t) * b + t * (53 / 100))

private theorem geom_towards_mem {a b t : ℝ} (h : closed3422 a b) (ht : 0 < t) (ht' : t ≤ 1) :
    directed3422 (geomTowards a b t).1 (geomTowards a b t).2 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  unfold directed3422 geomTowards
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith only [geom_strict_blend (u := -(a+b)) (v := -(11/20+53/100)) (c := -1)
      (by linarith) (by norm_num) ht ht']
  · exact geom_strict_blend h₂ (by norm_num) ht ht'
  · nlinarith only [geom_strict_blend h₃ (v := 5 * (11/20) + 2 * (53/100)) (by norm_num) ht ht']
  · nlinarith only [geom_strict_blend h₄ (v := 264 * (11/20) + 713 * (53/100)) (by norm_num) ht ht']

theorem closure_directed3422 : closure {p : ℝ × ℝ | directed3422 p.1 p.2} =
    {p | closed3422 p.1 p.2} := by
  apply Subset.antisymm
  · apply closure_minimal (fun _ h => directed3422_closed h)
    simp only [closed3422_iff_upper]
    exact (isClosed_le geom_cont_lower continuous_snd).inter
      (isClosed_le continuous_snd (geom_cont_upper3422.comp continuous_fst))
  · rintro ⟨a, b⟩ h
    have hc : Continuous (geomTowards a b) := by unfold geomTowards; fun_prop
    have h₀ : Tendsto (geomTowards a b) (𝓝[>] (0 : ℝ)) (𝓝 (geomTowards a b 0)) :=
      (hc.continuousAt (x := (0 : ℝ))).continuousWithinAt
    have hh : Tendsto (geomTowards a b) (𝓝[>] (0 : ℝ)) (𝓝 (a, b)) := by
      simpa [geomTowards] using h₀
    refine mem_closure_of_tendsto hh ?_
    have hi : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT_of_mem ⟨le_rfl, by norm_num⟩
    exact Filter.mem_of_superset hi fun t ht => geom_towards_mem h ht.1 ht.2.le

theorem closure_directed3422_eq_convexHull :
    closure {p : ℝ × ℝ | directed3422 p.1 p.2} = convexHull ℝ (range realVertex) := by
  rw [closure_directed3422]
  ext p
  exact closed3422_iff_convexHull_vertices p.1 p.2

theorem auxiliary_wall_redundant {a b : ℝ} (h : closed3422 a b) : 2 * a + 7 * b < 5 := by
  linarith only [h.2.1, h.2.2.1]

theorem product_lp_identity (a b : ℝ) :
    a + b = (449 / 3037) * (5 * a + 2 * b) + (3 / 3037) * (264 * a + 713 * b) := by ring

theorem product_lt {a b : ℝ} (h : directed3422 a b) : a + b < 3422 / 3037 := by
  linarith only [product_lp_identity a b, h.2.2.1, h.2.2.2]

theorem beyond_nine_eighths : (3422 / 3037 : ℝ) - 9 / 8 = 43 / 24296 := by norm_num

theorem outer_wall_supremum {a b : ℝ} (h₁ : 5 * a + 2 * b < 4) (h₂ : b < 6 / 11) :
    a + b < 62 / 55 := by linarith

theorem outer_wall_isLUB : IsLUB {r : ℝ | ∃ a b : ℝ, 5 * a + 2 * b < 4 ∧
    b < 6 / 11 ∧ r = a + b} (62 / 55) := by
  refine ⟨?_, ?_⟩
  · rintro r ⟨a, b, h₁, h₂, rfl⟩
    exact (outer_wall_supremum h₁ h₂).le
  · intro u hu
    by_contra hc
    have hlt : u < 62 / 55 := lt_of_not_ge hc
    let η : ℝ := (62 / 55 - u) / 4
    have hη : 0 < η := by dsimp [η]; linarith
    have h := hu (show (32 / 55 - η) + (6 / 11 - η) ∈ _ from
      ⟨32 / 55 - η, 6 / 11 - η, by linarith, by linarith, rfl⟩)
    change (32 / 55 - η) + (6 / 11 - η) ≤ u at h
    dsimp [η] at h
    linarith

theorem frontier_inward_mem {a b η : ℝ} (h : frontier a b) (hη : 0 < η) (hη' : η ≤ 1 / 10^5) :
    directed3422 (a - η) (b - η) := by
  have hc := frontier_closed3422 h
  obtain ⟨hl, _, he⟩ := (frontier_iff a b).mp h
  have ⟨hb, _⟩ := frontier_ordinate_bounds h
  norm_num at hη'
  exact ⟨by linarith, by linarith [hc.2.1], by linarith [hc.2.2.1], by linarith⟩

theorem product_supremum : IsLUB {r : ℝ | ∃ a b : ℝ, directed3422 a b ∧ r = a + b} (3422 / 3037) := by
  refine ⟨?_, ?_⟩
  · rintro r ⟨a, b, h, rfl⟩
    exact (product_lt h).le
  · intro u hu
    by_contra hc
    have hlt : u < 3422 / 3037 := lt_of_not_ge hc
    let η : ℝ := min (1 / 10^5) ((3422 / 3037 - u) / 4)
    have hη : 0 < η := lt_min (by norm_num) (by linarith)
    have hmax : η ≤ (3422 / 3037 - u) / 4 := min_le_right _ _
    have h := frontier_inward_mem ((frontier_iff (1768 / 3037) (1654 / 3037)).2 (by norm_num))
      hη (min_le_left _ _)
    have hu' := hu (show (1768 / 3037 - η) + (1654 / 3037 - η) ∈ _ from ⟨_, _, h, rfl⟩)
    change (1768 / 3037 - η) + (1654 / 3037 - η) ≤ u at hu'
    linarith

/-! ## The directed union and its boundary -/

def directedUnion3422 (a b : ℝ) : Prop := directedTotal a b ∨ directed3422 a b

def symmetric3422 (a b : ℝ) : Prop := directedUnion3422 a b ∨ directedUnion3422 b a

def closedDirectedUnion3422 (a b : ℝ) : Prop := closedDirectedTotal a b ∨ closed3422 a b

def directedUnionUpper3422 (a : ℝ) : ℝ := max (totalDirectedUpper a) (upper3422 a)

def directedUnionUpperPieces3422 (a : ℝ) : ℝ :=
  if a ≤ 5 / 9 then (5 - 2 * a) / 7
  else if a ≤ 25 / 44 then (5 - 4 * a) / 5
  else upper3422Pieces a

theorem directedUnion3422_iff_upper (a b : ℝ) :
    directedUnion3422 a b ↔ 1 - a < b ∧ b < directedUnionUpper3422 a := by
  rw [directedUnion3422, directed_total_iff_upper, directed3422_iff_upper,
    directedUnionUpper3422, lt_max_iff, and_or_left]

theorem closedDirectedUnion3422_iff_upper (a b : ℝ) :
    closedDirectedUnion3422 a b ↔ 1 - a ≤ b ∧ b ≤ directedUnionUpper3422 a := by
  rw [closedDirectedUnion3422, closed_directed_total_iff_upper, closed3422_iff_upper,
    directedUnionUpper3422, le_max_iff, and_or_left]

theorem nine_eighths_upper_le_3422 (a : ℝ) : newUpper a ≤ upper3422 a := by
  have h₁ : newUpper a ≤ 6 / 11 := min_le_left _ _
  have h₂ : newUpper a ≤ 9 / 8 - a := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : newUpper a ≤ (4 - 5 * a) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  exact le_min h₁ (le_min (by linarith only [h₁, h₂]) h₃)

theorem directedUnionUpper3422_eq_pieces (a : ℝ) :
    directedUnionUpper3422 a = directedUnionUpperPieces3422 a := by
  unfold directedUnionUpper3422 directedUnionUpperPieces3422
  rw [total_directed_upper_eq_pieces]
  unfold totalDirectedUpperPieces
  split_ifs with h₁ h₂
  · exact max_eq_left ((min_le_left _ _).trans (by linarith))
  · exact max_eq_left ((min_le_left _ _).trans (by linarith))
  · rw [← new_upper_eq_pieces, max_eq_right (nine_eighths_upper_le_3422 a), upper3422_eq_pieces]

private theorem geom_union_left_right {a b : ℝ} (h : closedDirectedUnion3422 a b) :
    2 / 5 ≤ a ∧ a ≤ 2 / 3 := by
  rcases h with h | h
  · exact closed_directed_total_abscissa h
  · obtain ⟨hl, hr⟩ := closed3422_abscissa h
    exact ⟨by linarith, hr⟩

private theorem geom_union_lower_le_upper {a : ℝ} (hl : 2 / 5 ≤ a) (hr : a ≤ 2 / 3) :
    1 - a ≤ directedUnionUpper3422 a := by
  rw [directedUnionUpper3422_eq_pieces]
  unfold directedUnionUpperPieces3422 upper3422Pieces
  split_ifs <;> linarith

theorem closure_directedUnion3422 : closure {p : ℝ × ℝ | directedUnion3422 p.1 p.2} =
    {p | closedDirectedUnion3422 p.1 p.2} := by
  change closure ({p : ℝ × ℝ | directedTotal p.1 p.2} ∪ {p | directed3422 p.1 p.2}) =
    {p | closedDirectedTotal p.1 p.2} ∪ {p | closed3422 p.1 p.2}
  rw [closure_union, closure_directed_total, closure_directed3422]

/-- The closure as the strip bounded below by the sum line and above by the five affine pieces. -/
theorem closure_directed_union_six_vertices :
    closure {p : ℝ × ℝ | directedUnion3422 p.1 p.2} =
      {p | 2 / 5 ≤ p.1 ∧ p.1 ≤ 2 / 3 ∧ 1 - p.1 ≤ p.2 ∧
        p.2 ≤ directedUnionUpperPieces3422 p.1} := by
  rw [closure_directedUnion3422]
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    obtain ⟨hl, hr⟩ := geom_union_left_right h
    have h' := (closedDirectedUnion3422_iff_upper p.1 p.2).mp h
    rw [directedUnionUpper3422_eq_pieces] at h'
    exact ⟨hl, hr, h'.1, h'.2⟩
  · rintro ⟨_, _, hl, hr⟩
    exact (closedDirectedUnion3422_iff_upper p.1 p.2).mpr
      ⟨hl, (directedUnionUpper3422_eq_pieces p.1).symm ▸ hr⟩

def directed_union_vertices : Fin 6 → ℚ × ℚ :=
  ![(2 / 5, 3 / 5), (5 / 9, 5 / 9), (25 / 44, 6 / 11), vertex 1, vertex 2, vertex 3]

def directedUnionRealVertex (i : Fin 6) : ℝ × ℝ :=
  ((directed_union_vertices i).1, (directed_union_vertices i).2)

theorem directedUnion3422_isOpen : IsOpen {p : ℝ × ℝ | directedUnion3422 p.1 p.2} :=
  directed_total_isOpen.union directed3422_isOpen

theorem directed_union_frontier_iff (a b : ℝ) :
    (a, b) ∈ _root_.frontier {p : ℝ × ℝ | directedUnion3422 p.1 p.2} ↔
      2 / 5 ≤ a ∧ a ≤ 2 / 3 ∧ (b = 1 - a ∨ b = directedUnionUpper3422 a) := by
  rw [_root_.frontier, closure_directedUnion3422, directedUnion3422_isOpen.interior_eq]
  change (closedDirectedUnion3422 a b ∧ ¬ directedUnion3422 a b) ↔ _
  constructor
  · rintro ⟨hc, ho⟩
    obtain ⟨hla, hra⟩ := geom_union_left_right hc
    obtain ⟨hlb, hrb⟩ := (closedDirectedUnion3422_iff_upper a b).mp hc
    refine ⟨hla, hra, ?_⟩
    by_cases h : b = 1 - a
    · exact Or.inl h
    · apply Or.inr
      exact hrb.antisymm (le_of_not_gt fun hh => ho ((directedUnion3422_iff_upper a b).mpr
        ⟨lt_of_le_of_ne hlb (Ne.symm h), hh⟩))
  · rintro ⟨hl, hr, rfl | rfl⟩
    · exact ⟨(closedDirectedUnion3422_iff_upper a _).mpr ⟨le_rfl, geom_union_lower_le_upper hl hr⟩,
        fun h => lt_irrefl _ ((directedUnion3422_iff_upper a _).mp h).1⟩
    · exact ⟨(closedDirectedUnion3422_iff_upper a _).mpr ⟨geom_union_lower_le_upper hl hr, le_rfl⟩,
        fun h => lt_irrefl _ ((directedUnion3422_iff_upper a _).mp h).2⟩

private theorem geom_union_upper_graph (a b : ℝ) :
    (2 / 5 ≤ a ∧ a ≤ 2 / 3 ∧ b = directedUnionUpper3422 a) ↔
      (2 / 5 ≤ a ∧ a ≤ 5 / 9 ∧ b = -(2 / 7) * a + 5 / 7) ∨
      (5 / 9 ≤ a ∧ a ≤ 25 / 44 ∧ b = -(4 / 5) * a + 1) ∨
      (25 / 44 ≤ a ∧ a ≤ 421 / 726 ∧ b = 6 / 11) ∨
      (421 / 726 ≤ a ∧ a ≤ 1768 / 3037 ∧ b = -(264 / 713) * a + 542 / 713) ∨
      (1768 / 3037 ≤ a ∧ a ≤ 2 / 3 ∧ b = -(5 / 2) * a + 2) := by
  rw [directedUnionUpper3422_eq_pieces]
  unfold directedUnionUpperPieces3422 upper3422Pieces
  split_ifs with h₁ h₂ h₃ h₄
  · constructor
    · rintro ⟨hl, _, hb⟩
      exact Or.inl ⟨hl, h₁, by linarith⟩
    · rintro (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;>
        exact ⟨by linarith, by linarith, by linarith⟩
  · constructor
    · rintro ⟨_, _, hb⟩
      exact Or.inr (Or.inl ⟨by linarith, h₂, by linarith⟩)
    · rintro (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;>
        exact ⟨by linarith, by linarith, by linarith⟩
  · constructor
    · rintro ⟨_, _, hb⟩
      exact Or.inr (Or.inr (Or.inl ⟨by linarith, h₃, hb⟩))
    · rintro (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;>
        exact ⟨by linarith, by linarith, by linarith⟩
  · constructor
    · rintro ⟨_, _, hb⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, h₄, by linarith⟩)))
    · rintro (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;>
        exact ⟨by linarith, by linarith, by linarith⟩
  · constructor
    · rintro ⟨_, hr, hb⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, hr, by linarith⟩)))
    · rintro (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;>
        exact ⟨by linarith, by linarith, by linarith⟩

/-- The directed union has these six successive closed boundary segments. -/
theorem directed_union_frontier_segments :
    _root_.frontier {p : ℝ × ℝ | directedUnion3422 p.1 p.2} =
      segment ℝ (directedUnionRealVertex 0) (directedUnionRealVertex 1) ∪
      segment ℝ (directedUnionRealVertex 1) (directedUnionRealVertex 2) ∪
      segment ℝ (directedUnionRealVertex 2) (directedUnionRealVertex 3) ∪
      segment ℝ (directedUnionRealVertex 3) (directedUnionRealVertex 4) ∪
      segment ℝ (directedUnionRealVertex 4) (directedUnionRealVertex 5) ∪
      segment ℝ (directedUnionRealVertex 5) (directedUnionRealVertex 0) := by
  ext ⟨a, b⟩
  rw [directed_union_frontier_iff, segment_symm ℝ (directedUnionRealVertex 5) (directedUnionRealVertex 0)]
  simp only [Set.union_assoc, Set.mem_union]
  norm_num [directedUnionRealVertex, directed_union_vertices, vertex]
  rw [geom_affine_segment (m := -(2 / 7)) (c := 5 / 7) (by norm_num) (by norm_num) (by norm_num),
    geom_affine_segment (m := -(4 / 5)) (c := 1) (by norm_num) (by norm_num) (by norm_num),
    geom_affine_segment (m := 0) (c := 6 / 11) (by norm_num) (by norm_num) (by norm_num),
    geom_affine_segment (m := -(264 / 713)) (c := 542 / 713) (by norm_num) (by norm_num) (by norm_num),
    geom_affine_segment (m := -(5 / 2)) (c := 2) (by norm_num) (by norm_num) (by norm_num),
    geom_affine_segment (m := -1) (c := 1) (by norm_num) (by norm_num) (by norm_num)]
  simp only [and_or_left, geom_union_upper_graph, zero_mul, zero_add, neg_one_mul,
    show -a + 1 = 1 - a by ring]
  rw [or_comm (a := 2 / 5 ≤ a ∧ a ≤ 2 / 3 ∧ b = 1 - a)]
  simp only [or_assoc]

/-! ## Exact gain and product supremum of the symmetric union -/

def directedGain3422 (a b : ℝ) : Prop :=
  51 / 88 < a ∧ a < 7 / 12 ∧ 9 / 8 - a ≤ b ∧ b < upper3422 a

theorem nine_eighths_subset_3422 {a b : ℝ} (h : directedNew a b) : directed3422 a b := by
  obtain ⟨hl, hu⟩ := (directed_new_iff_upper a b).mp h
  exact (directed3422_iff_upper a b).mpr ⟨hl, hu.trans_le (nine_eighths_upper_le_3422 a)⟩

private theorem geom_old_sum_lt_nine {a b : ℝ} (h : directedTotal a b) : a + b < 9 / 8 := by
  rcases h with h | h
  · exact (old_sum_lt h).trans (by norm_num)
  · exact h.2.1

theorem new_directed_gain_iff (a b : ℝ) :
    directed3422 a b ∧ ¬ directedTotal a b ↔ directedGain3422 a b := by
  constructor
  · rintro ⟨h, hprev⟩
    have hsum : 9 / 8 ≤ a + b := le_of_not_gt fun hs =>
      hprev (Or.inr ⟨h.1, hs, h.2.1, h.2.2.1⟩)
    exact ⟨by linarith [h.2.1], by linarith [h.2.2.1], by linarith,
      ((directed3422_iff_upper a b).mp h).2⟩
  · rintro ⟨_, _, hl, hu⟩
    exact ⟨(directed3422_iff_upper a b).mpr ⟨by linarith, hu⟩,
      fun h => by linarith [geom_old_sum_lt_nine h]⟩

theorem directed_increment (a b : ℝ) :
    directedUnion3422 a b ∧ ¬ directedTotal a b ↔ directedGain3422 a b := by
  rw [← new_directed_gain_iff, directedUnion3422]
  exact ⟨fun ⟨h, hn⟩ => ⟨h.elim (fun h' => (hn h').elim) id, hn⟩,
    fun ⟨h, hn⟩ => ⟨Or.inr h, hn⟩⟩

theorem gain_includes_nine_eighths_boundary {a b : ℝ} (h : directed3422 a b)
    (hs : a + b = 9 / 8) : directedGain3422 a b := by
  exact (new_directed_gain_iff a b).mp ⟨h, fun h' => by linarith [geom_old_sum_lt_nine h']⟩

theorem gain_nine_eighths_boundary_witness : directedGain3422 (29 / 50) (109 / 200) ∧
    (29 / 50 : ℝ) + 109 / 200 = 9 / 8 := by
  refine ⟨gain_includes_nine_eighths_boundary ?_ (by norm_num), by norm_num⟩
  norm_num [directed3422]

theorem symmetric_gain_iff (a b : ℝ) : symmetric3422 a b ∧ ¬ symmetricTotal a b ↔
    directedGain3422 a b ∨ directedGain3422 b a := by
  constructor
  · rintro ⟨h | h, hn⟩
    · exact Or.inl ((directed_increment a b).mp ⟨h, fun ht => hn (Or.inl ht)⟩)
    · exact Or.inr ((directed_increment b a).mp ⟨h, fun ht => hn (Or.inr ht)⟩)
  · rintro (h | h)
    · exact ⟨Or.inl ((directed_increment a b).mpr h).1, fun ht => by
        rcases ht with ht | ht <;> linarith [geom_old_sum_lt_nine ht, h.2.2.1]⟩
    · exact ⟨Or.inr ((directed_increment b a).mpr h).1, fun ht => by
        rcases ht with ht | ht <;> linarith [geom_old_sum_lt_nine ht, h.2.2.1]⟩

theorem symmetric_gain_eq :
    {p : ℝ × ℝ | symmetric3422 p.1 p.2} \ {p | symmetricTotal p.1 p.2} =
      {p | directedGain3422 p.1 p.2} ∪ {p | directedGain3422 p.2 p.1} := by
  ext p
  exact symmetric_gain_iff p.1 p.2

private theorem geom_gain_ordered {a b : ℝ} (h : directedGain3422 a b) : b < a := by
  have hb := h.2.2.2.trans_le (min_le_left _ _ : upper3422 a ≤ 6 / 11)
  linarith [h.1]

theorem gain_disjoint_swap : Disjoint {p : ℝ × ℝ | directedGain3422 p.1 p.2}
    {p | directedGain3422 p.2 p.1} := by
  rw [Set.disjoint_left]
  intro p h h'
  exact (geom_gain_ordered h).asymm (geom_gain_ordered h')

private theorem geom_union_sum_lt {a b : ℝ} (h : directedUnion3422 a b) : a + b < 3422 / 3037 := by
  rcases h with h | h
  · exact (geom_old_sum_lt_nine h).trans (by norm_num)
  · exact product_lt h

theorem sum_sup_symmetric_union :
    IsLUB {r : ℝ | ∃ a b : ℝ, symmetric3422 a b ∧ r = a + b} (3422 / 3037) := by
  refine ⟨?_, ?_⟩
  · rintro r ⟨a, b, h | h, rfl⟩
    · exact (geom_union_sum_lt h).le
    · simpa only [add_comm] using (geom_union_sum_lt h).le
  · intro u hu
    apply product_supremum.2
    rintro r ⟨a, b, h, rfl⟩
    exact hu ⟨a, b, Or.inl (Or.inr h), rfl⟩

/-! ## The exact ledger and the two complete inverse replacements -/

def liftExponent (B : Block) : ℝ := B.t - B.S - B.G - 2 * B.j

def liftCut : ℝ := 1 / 200

def nonunitCut : ℝ := 5 / 88

theorem low_density_identity (B : Block) (lo : Low B) :
    B.Q0 + D1 B = (B.p - B.S) / 2 := by
  rw [D1, pp, max_eq_left (sub_nonneg.mpr lo)]
  ring

theorem old_density_sub_diag (B : Block) :
    oldDensity B - diagonalRow B = logU1 B := by
  unfold oldDensity diagonalRow logU1
  ring

theorem old_density_le_diag (B : Block) (h : logU1 B ≤ 0) :
    oldDensity B ≤ diagonalRow B := by
  linarith [old_density_sub_diag B]

theorem old_density_sub_length (B : Block) :
    oldDensity B = highLength B + B.k - B.Vd + m2 B - 4 * B.j := by
  unfold oldDensity highLength
  ring

private theorem m2_parent_majorant (B : Block) (hb : ExactBlock B) :
    m2 B ≤ 2 * B.j + B.S + B.G := by
  have hf : Rf B ≤ B.S + B.G := by
    unfold Rf pp
    exact max_le (by linarith [hb.j_lt_t]) (add_nonneg hb.S_nonneg hb.G_nonneg)
  exact (min_le_left _ _).trans (by linarith)

theorem low_old_density_deficits (B : Block) (hb : ExactBlock B) (lo : Low B) :
    oldDensity B ≤ B.a + 7 * B.b / 2 - 5 * B.p / 2 -
      (89 / 32) * lossJ B - lossT B - (25 / 32) * lossX B - (57 / 32) * lossK B -
      9 * B.S / 2 - 2 * B.G - B.Vd - B.RM := by
  have hd := low_density_identity B lo
  have hm := m2_parent_majorant B hb
  unfold oldDensity rowPrefix
  rw [bessel_deficit B hb]
  unfold commonPrefix Q lossJ lossT lossX lossK cStar x0 k0 nu
  linarith

theorem low_old_density_corner (B : Block) (hb : ExactBlock B) (lo : Low B) :
    oldDensity B ≤ B.a + 7 * B.b / 2 - 5 * B.p / 2 := by
  obtain ⟨hj, ht, hx, hk, _⟩ := block_losses_nonnegative B hb
  linarith [low_old_density_deficits B hb lo, hb.S_nonneg, hb.G_nonneg,
    hb.Vd_nonneg, hb.RM_nonneg]

theorem high_length_deficits (B : Block) (hb : ExactBlock B) (hi : High B) :
    highLength B = highCorner B - (153 / 32) * lossJ B - 2 * lossT B -
      (25 / 32) * (lossX B + lossK B) - 5 * B.S - 3 * B.G - B.RM - deltaQ B := by
  rw [high_deficit_identity B hb hi]
  unfold highDeficit nu
  ring

/-- The exact lifting identity (C), with the full coefficient of the parent term. -/
theorem corrected_lift_identity (B : Block) (hb : ExactBlock B) (hi : High B) :
    2 * liftExponent B + 8 * (B.a + B.b) - 9 * B.p - highLength B =
      (281 / 32) * lossJ B + (25 / 32) * (lossX B + lossK B) +
      3 * B.S + B.G + B.RM + deltaQ B := by
  rw [high_length_deficits B hb hi]
  unfold highCorner liftExponent lossJ lossT cStar
  ring

theorem high_lift_upper_length (B : Block) (hb : ExactBlock B) (hi : High B) :
    highLength B ≤ 2 * liftExponent B + 8 * (B.a + B.b) - 9 * B.p := by
  obtain ⟨hj, _, hx, hk, hq⟩ := block_losses_nonnegative B hb
  linarith [corrected_lift_identity B hb hi, hb.S_nonneg, hb.G_nonneg, hb.RM_nonneg]

theorem high_lift_geometric_gap (B : Block) (hb : ExactBlock B) (hi : High B) :
    3 * B.p / 2 - B.a - 3 * B.b / 2 + B.S / 2 < liftExponent B + B.j := by
  have hq : B.Q0 ≤ 2 * B.t - 2 * B.S - B.G := by
    have hh := hb.q0u_le
    unfold Q at hh
    linarith [hb.U_nonneg]
  have hj := hb.j_le
  unfold cStar at hj
  unfold High at hi
  unfold liftExponent
  linarith [hb.t_le]

theorem high_lift_plus_j (B : Block) (hb : ExactBlock B) (hi : High B)
    (hspace : 613 / 6074 ≤ 3 * B.p / 2 - B.a - 3 * B.b / 2) :
    613 / 6074 ≤ 3 * B.p / 2 - B.a - 3 * B.b / 2 + B.S / 2 ∧
      3 * B.p / 2 - B.a - 3 * B.b / 2 + B.S / 2 < liftExponent B + B.j :=
  ⟨by linarith [hb.S_nonneg], high_lift_geometric_gap B hb hi⟩

private theorem lift_positive_zero_fibre (B : Block) (h : 0 < liftExponent B + B.j) :
    Rf B = 0 ∧ max (liftExponent B) (-B.j) = liftExponent B := by
  unfold liftExponent at h
  refine ⟨?_, max_eq_left (by unfold liftExponent; linarith)⟩
  exact max_eq_right (by linarith : B.j - B.t + B.S + B.G ≤ 0)

theorem lift_plus_j_zero_fibre (B : Block) (h : 613 / 6074 < liftExponent B + B.j) :
    Rf B = 0 ∧ max (liftExponent B) (-B.j) = liftExponent B :=
  lift_positive_zero_fibre B (by linarith)

theorem high_density_spacing (B : Block) (hb : ExactBlock B)
    (hspace : 613 / 6074 ≤ 3 * B.p / 2 - B.a - 3 * B.b / 2) :
    613 / 6074 ≤ (B.p - B.S) / 2 - x0 B := by
  linarith [SpectralNineEighths.high_clearance B hb, hb.S_nonneg, hb.G_nonneg]

theorem high_density_actual_spacing (B : Block) (hi : High B) (logTwo pad : ℝ)
    (hspace : 613 / 6074 ≤ (B.p - B.S) / 2 - x0 B)
    (hx : B.x - B.U - B.RM ≤ x0 B + pad) (hbudget : logTwo + pad ≤ 613 / 6074) :
    B.x - B.U - B.RM + logTwo < B.Q0 := by
  unfold High at hi
  linarith

theorem high_small_lift_with_spacing (B : Block) (hb : ExactBlock B) (hi : High B)
    (hspace : 0 ≤ 3 * B.p / 2 - B.a - 3 * B.b / 2) :
    oldDensity B ≤ 3 * liftExponent B + 7 * B.a + 9 * B.b - 9 * B.p -
      B.S - B.Vd - lossK B := by
  have hr := high_lift_geometric_gap B hb hi
  have hf := (lift_positive_zero_fibre B (by linarith [hb.S_nonneg])).1
  have hm : m2 B ≤ 2 * B.j := by
    unfold m2
    rw [hf, add_zero]
    exact min_le_left _ _
  have hk : B.k = B.b - B.a + 2 * B.j + liftExponent B - B.S - lossK B := by
    unfold liftExponent lossK k0
    ring
  calc
    oldDensity B = highLength B + B.k - B.Vd + m2 B - 4 * B.j :=
      old_density_sub_length B
    _ ≤ 3 * liftExponent B + 7 * B.a + 9 * B.b - 9 * B.p -
        B.S - B.Vd - lossK B := by
      linarith [high_lift_upper_length B hb hi]

theorem high_small_lift (B : Block) (hb : ExactBlock B) (hi : High B)
    (hspace : 613 / 6074 ≤ 3 * B.p / 2 - B.a - 3 * B.b / 2) :
    oldDensity B ≤ 3 * liftExponent B + 7 * B.a + 9 * B.b - 9 * B.p -
      B.S - B.Vd - lossK B :=
  high_small_lift_with_spacing B hb hi (by linarith)

theorem high_small_fixed_margin (B : Block) (hb : ExactBlock B) (hi : High B)
    (hspace : 613 / 6074 ≤ 3 * B.p / 2 - B.a - 3 * B.b / 2)
    (hl : liftExponent B ≤ liftCut) (hcorner : 7 * B.a + 9 * B.b - 9 * B.p ≤ -71 / 3037) :
    oldDensity B ≤ -5089 / 607400 := by
  have h := high_small_lift B hb hi hspace
  have hk := (block_losses_nonnegative B hb).2.2.2.1
  unfold liftCut at hl
  linarith [hb.S_nonneg, hb.Vd_nonneg]

/-! ## Active, physical length, Hecke and original index tests -/

theorem active_length_j_bound (B : Block) (hb : ExactBlock B) (hi : High B) :
    highLength B ≤ 4 * B.j - (B.p - B.b) - (25 / 32) * lossJ B := by
  obtain ⟨_, ht, hx, hk, hq⟩ := block_losses_nonnegative B hb
  rw [high_length_deficits B hb hi]
  unfold highCorner
  have hj : lossJ B = B.a + B.b - B.p - B.j := rfl
  linarith [hb.S_nonneg, hb.G_nonneg, hb.RM_nonneg]

theorem active_j_lower (B : Block) (hb : ExactBlock B) (hi : High B)
    (tol : ℝ) (hactive : -tol ≤ highLength B) (hpb : 5 / 11 ≤ B.p - B.b) :
    5 / 44 - tol / 4 ≤ B.j := by
  have hj := (block_losses_nonnegative B hb).1
  linarith [active_length_j_bound B hb hi]

theorem nonunit_cut_margins :
    nonunitCut - 157 / 3037 = 1369 / 267256 ∧
      7451 / 75925 - nonunitCut = 276063 / 6681400 := by
  norm_num [nonunitCut]

theorem high_length_le_corner (B : Block) (hb : ExactBlock B) (hi : High B) :
    highLength B ≤ highCorner B := by
  obtain ⟨hj, ht, hx, hk, hq⟩ := block_losses_nonnegative B hb
  linarith [high_length_deficits B hb hi, hb.S_nonneg, hb.G_nonneg, hb.RM_nonneg]

theorem large_nonunit_margin (B : Block) (hb : ExactBlock B) (hi : High B)
    (z ld tol : ℝ) (htol : tol < 5 / 22) (hactive : -tol ≤ highLength B)
    (hcorner : highCorner B ≤ 157 / 3037) (hpb : 5 / 11 ≤ B.p - B.b)
    (hld : nonunitCut ≤ ld) :
    highLength B - 2 * z - min ld B.j ≤ -1369 / 267256 - 2 * z := by
  have hj := active_j_lower B hb hi tol hactive hpb
  have hj' : nonunitCut ≤ B.j := by unfold nonunitCut; linarith
  have hm := le_min hld hj'
  linarith [high_length_le_corner B hb hi, nonunit_cut_margins.1]

theorem physical_length_deficits (B : Block) (hb : ExactBlock B) (hi : High B) :
    depthRatio B - highLength B =
      4 * B.p - 2 * B.a - 5 * B.b + 2 * lossT B + (121 / 32) * lossJ B +
      (57 / 32) * lossK B - (7 / 32) * lossX B +
      6 * B.S + 3 * B.G + (deltaQ B - B.U) + B.Vd := by
  rw [high_length_row B hi, bessel_deficit B hb]
  unfold depthRatio lossT lossJ lossK cStar k0 nu
  ring

theorem active_physical_depth (B : Block) (hb : ExactBlock B) (hi : High B) (tol : ℝ)
    (hactive : -tol ≤ highLength B) (hcorner : highCorner B ≤ 157 / 3037)
    (hgap : 342 / 3037 ≤ 4 * B.p - 2 * B.a - 5 * B.b) :
    7451 / 75925 - (7 / 25) * tol ≤ depthRatio B - highLength B := by
  obtain ⟨hj, ht, hx, hk, hq⟩ := block_losses_nonnegative B hb
  have hx' : (25 / 32) * lossX B ≤ 157 / 3037 + tol := by
    linarith [high_length_deficits B hb hi, hb.S_nonneg, hb.G_nonneg, hb.RM_nonneg]
  have hu : B.U ≤ deltaQ B := by unfold deltaQ; linarith [hb.q0u_le]
  linarith [physical_length_deficits B hb hi, hb.S_nonneg, hb.G_nonneg, hb.Vd_nonneg]

theorem physical_margin (B : Block) (hb : ExactBlock B) (hi : High B)
    (h tol padOmega : ℝ) (htol : 0 ≤ tol) (hactive : -tol ≤ highLength B)
    (hcorner : highCorner B ≤ 157 / 3037) (hgap : 342 / 3037 ≤ 4 * B.p - 2 * B.a - 5 * B.b)
    (homega : RetainedOmega B h padOmega) :
    7451 / 75925 - (32 / 25) * tol - padOmega ≤ depthRatio B + h := by
  have hd := active_physical_depth B hb hi tol hactive hcorner hgap
  unfold RetainedOmega pp at homega
  rcases le_total 0 (highLength B) with hr | hr
  · rw [max_eq_left hr] at homega
    linarith
  · rw [max_eq_right hr] at homega
    linarith

theorem small_nonunit_physical_guard (B : Block) (hb : ExactBlock B) (hi : High B)
    (h tol padOmega ld1 ld2 : ℝ) (htol : 0 ≤ tol) (hactive : -tol ≤ highLength B)
    (hcorner : highCorner B ≤ 157 / 3037) (hgap : 342 / 3037 ≤ 4 * B.p - 2 * B.a - 5 * B.b)
    (homega : RetainedOmega B h padOmega) (hsmall : SmallNonunits ld1 ld2)
    (hbudget : (32 / 25) * tol + padOmega < 276063 / 6681400) :
    PhysicalLength B h ld1 ld2 := by
  have hm := physical_margin B hb hi h tol padOmega htol hactive hcorner hgap homega
  obtain ⟨_, h1, _, h2⟩ := hsmall
  exact ⟨by linarith, by linarith⟩

theorem small_hecke_nonnegative (B : Block) (z : ℝ) (hz : 0 ≤ z)
    (he : 4 * z ≤ logU1 B) : 0 ≤ logU1 B - 2 * z :=
  SpectralNineEighths.hecke_small_log_nonnegative B z hz he

/-- The frozen integer conductor condition supplies the logarithmic physical-length guard. -/
theorem physical_conductor_packet (B : Block) (h ld1 ld2 lc ll : ℝ)
    (c f d₁ d₂ : ℕ) (hc : 0 < c) (hd₁ : d₁ ∣ c) (hd₂ : d₂ ∣ c)
    (hf : f ∣ c / d₁.lcm d₂) (logIndex : ℕ → ℝ) (hmono : Monotone logIndex)
    (hlog₁ : logIndex (c / d₁) = lc - ld1) (hlog₂ : logIndex (c / d₂) = lc - ld2)
    (hp : PhysicalLength B h ld1 ld2) (hscale : lc - 2 * ll = depthRatio B + h) :
    logIndex f / 2 < lc - ll - ld1 ∧ logIndex f / 2 < lc - ll - ld2 := by
  obtain ⟨_, _, _, _, hbound₁, hbound₂⟩ :=
    SpectralNineEighths.packet_conductor_divisibilities c f d₁ d₂ hc hd₁ hd₂ hf
  apply SpectralNineEighths.physical_conductor_clearance B h ld1 ld2 lc ll (logIndex f) hp hscale
  · rw [← hlog₁]
    exact hmono hbound₁
  · rw [← hlog₂]
    exact hmono hbound₂

theorem original_index_ratio_padded (B : Block) (a₀ b₀ : ℝ) (hsub : SubblockOf B a₀ b₀)
    (hb₀ : b₀ ≤ 6 / 11)
    (padC padT padK logDelta logK : ℝ) (hC : -padC ≤ cStar B) (hT : B.t ≤ B.b / 2 + padT)
    (hK : logK ≤ k0 B + padK) (hS : 0 ≤ B.S) (hG : 0 ≤ B.G) (hDelta : 0 ≤ logDelta) :
    7 / 11 - padC - padT - padK ≤ B.p - B.S + logDelta - logK := by
  rcases hsub.scales with ⟨lam, mu, d₀, _, hm, hd, he⟩
  have hb := congrArg (fun s : ℝ × ℝ × ℝ => s.2.1) he
  have hp := congrArg (fun s : ℝ × ℝ × ℝ => s.2.2) he
  dsimp [shrink] at hb hp
  unfold cStar at hC
  unfold k0 at hK
  linarith

theorem original_index_ratio_7_11 (B : Block) (hb : ExactBlock B) (a₀ b₀ : ℝ)
    (hsub : SubblockOf B a₀ b₀) (hb₀ : b₀ ≤ 6 / 11) :
    7 / 11 ≤ B.p - B.S - B.k := by
  simpa using original_index_ratio_padded B a₀ b₀ hsub hb₀ 0 0 0 0 B.k
    (by simpa using hb.j_nonneg.trans hb.j_le) (by simpa using hb.t_le)
    (by simpa using hb.k_le) hb.S_nonneg hb.G_nonneg le_rfl

theorem original_index_separation (B : Block) (a₀ b₀ : ℝ) (hsub : SubblockOf B a₀ b₀)
    (hb₀ : b₀ ≤ 6 / 11) (padC padT padK logDelta logK : ℝ)
    (hC : -padC ≤ cStar B) (hT : B.t ≤ B.b / 2 + padT) (hK : logK ≤ k0 B + padK)
    (hS : 0 ≤ B.S) (hG : 0 ≤ B.G) (hDelta : 0 ≤ logDelta)
    (hbudget : padC + padT + padK < 7 / 11) :
    logK < B.p - B.S + logDelta := by
  linarith [original_index_ratio_padded B a₀ b₀ hsub hb₀ padC padT padK logDelta logK
    hC hT hK hS hG hDelta]

/-! ## Exact signed, progression, and reverse-tail expansions -/

theorem signed_primary_deficits (B : Block) (hb : ExactBlock B) (hi : High B) (z : ℝ) :
    rawSignedPrimary B z =
      11 * B.b / 2 - 3 * B.p - (89 / 32) * (lossJ B + lossK B) -
      3 * lossT B - (25 / 32) * lossX B - 8 * B.S - 7 * B.G / 2 -
      2 * B.Vd - B.RM - 4 * z := by
  unfold rawSignedPrimary logLe
  rw [high_length_row B hi, bessel_deficit B hb]
  unfold lossJ lossT lossX lossK cStar x0 k0 nu
  ring

theorem conductor_progression_deficits (B : Block) (hb : ExactBlock B) (hi : High B)
    (z h lf tol : ℝ) (hcut : lf ≤ conductorCut B z tol) :
    logProgressionRatio B z h lf ≤
      4 * B.a + 17 * B.b / 2 - 7 * B.p + h + 2 * tol -
      (105 / 16) * lossJ B - 5 * lossT B - (41 / 16) * (lossX B + lossK B) -
      12 * B.S - 7 * B.G - B.U - B.Vd - 3 * B.RM - 2 * z := by
  unfold logProgressionRatio logH logLe logU1
  unfold conductorCut logLe at hcut
  rw [high_length_row B hi, bessel_deficit B hb] at hcut
  unfold deltaQ Q lossJ lossT lossX lossK cStar x0 k0 nu at *
  linarith

theorem inverse_tail_deficits (B : Block) (hb : ExactBlock B) (hi : High B) (z h : ℝ) :
    inverseTailRow B z h =
      B.a + 9 * B.b / 2 - 3 * B.p - (25 / 32) * h -
      (89 / 32) * lossJ B - 3 * lossT B - (25 / 32) * lossX B - (57 / 32) * lossK B -
      7 * B.S - 4 * B.G - deltaQ B - B.RM - B.Vd - 3 * z := by
  unfold inverseTailRow logLe
  rw [high_length_row B hi, bessel_deficit B hb]
  unfold lossJ lossT lossX lossK cStar x0 k0 nu s0
  ring

theorem inverse_tail_with_hecke (B : Block) (hb : ExactBlock B) (hi : High B)
    (z h : ℝ) :
    inverseTailRow B z h ≤ B.a + 9 * B.b / 2 - 3 * B.p - (25 / 32) * h - 3 * z := by
  obtain ⟨hj, ht, hx, hk, hq⟩ := block_losses_nonnegative B hb
  linarith [inverse_tail_deficits B hb hi z h, hb.S_nonneg, hb.G_nonneg, hb.RM_nonneg, hb.Vd_nonneg]

theorem far_conductor_fallback (B : Block) (z lf tol : ℝ) (hfar : conductorCut B z tol < lf) :
    conductorFallbackRow B z lf < -tol - 2 * z := by
  unfold conductorCut at hfar
  unfold conductorFallbackRow
  linarith

/-! ## Contributions and the decision tree -/

/-- The seventeen contributions of Paper 13, §6.2, in their table order. -/
inductive Contribution where
  | typeIZero | typeIWeil | outerDiagonal | outerZero
  | diagonal | continuous | oldDensity | oldTail | highLength | largeNonunit
  | discardedOmega | lowGcd | highGcd | signedPrimary | signedWithProgression
  | inverseTail | conductorFallback
  deriving DecidableEq

def Contribution.generator : Contribution → RowGenerator
  | .typeIZero => .typeIZero
  | .typeIWeil => .typeIWeil
  | .outerDiagonal => .outerDiagonal
  | .outerZero => .outerZero
  | .diagonal => .diagonal
  | .continuous => .continuous
  | .oldDensity => .oldDensity
  | .oldTail => .oldTail
  | .highLength => .highLength
  | .largeNonunit => .largeNonunit
  | .discardedOmega => .discardedOmega
  | .lowGcd => .lowGcd
  | .highGcd => .highGcd
  | .signedPrimary => .signedPrimary
  | .signedWithProgression => .signedWithProgression
  | .inverseTail => .inverseTail
  | .conductorFallback => .conductorFallback

def rawRow (row : Contribution) (B : Block) (z h lf tol ld : ℝ) : ℝ :=
  rowGeneratorValue row.generator B z h lf tol ld

/-- Sufficient hypotheses for each individual row estimate. The actual routing
test below supplies these conditions before any comparison with an exact block. -/
def Retained (row : Contribution) (B : Block) (z h lf tol ld hstar : ℝ) : Prop :=
  match row with
  | .typeIZero | .typeIWeil | .outerDiagonal | .outerZero | .diagonal | .continuous => True
  | .oldDensity =>
    Low B ∨ (High B ∧ B.t - B.S - B.G - 2 * B.j ≤ 1 / 200) ∨ logU1 B ≤ 0
  | .oldTail => 0 ≤ logU1 B
  | .highLength => High B ∧ highLength B < -tol
  | .largeNonunit => High B ∧ -tol ≤ highLength B ∧ 5 / 88 ≤ ld
  | .discardedOmega => High B ∧ highLength B + tol < -h
  | .lowGcd => Low B
  | .highGcd => High B
  | .signedPrimary => High B
  | .signedWithProgression => High B ∧ h < hstar ∧ lf ≤ conductorCut B z tol
  | .inverseTail => High B ∧ hstar ≤ h
  | .conductorFallback => High B ∧ conductorCut B z tol < lf

/-- A terminal estimate in Proposition 5.1. The diagonal and continuous
contributions are estimated separately. -/
inductive AnalyticRoute where
  | lowInverse | highDiagonal | groupedLargeHecke | highSmallLift | inactiveLength
  | wholeFarLayer | discardedOmega | largeNonunit | conductorFallback | signedProgression
  deriving DecidableEq

/-- Actual exponent data. The cut for the large-\(\Omega_H\) test is expressed
in logarithmic units. Nonunit and conductor data are read only on near layers. -/
structure RouteData where
  block : Block
  z : ℝ
  h : ℝ
  hstar : ℝ
  tol : ℝ
  omegaCut : ℝ
  ld1 : ℝ
  ld2 : ℝ
  lf : ℝ

/-- Logarithmic comparison \(e \le e_*=U_1^{1/4}\). -/
def RouteData.smallHecke (d : RouteData) : Prop := 4 * d.z ≤ logU1 d.block

def RouteData.smallLift (d : RouteData) : Prop :=
  d.block.t - d.block.S - d.block.G - 2 * d.block.j ≤ 1 / 200

def RouteData.active (d : RouteData) : Prop := -d.tol ≤ highLength d.block

def RouteData.far (d : RouteData) : Prop := d.hstar ≤ d.h

def RouteData.discard (d : RouteData) : Prop :=
  d.omegaCut < -d.h ∧ highLength d.block + d.tol < -d.h

def RouteData.largeDivisor (d : RouteData) : Prop := 5 / 88 ≤ max d.ld1 d.ld2

def RouteData.conductorNear (d : RouteData) : Prop :=
  d.lf ≤ conductorCut d.block d.z d.tol

def groupedData (d : RouteData) : Prop := High d.block ∧ 0 ≤ logU1 d.block

def smallData (d : RouteData) : Prop := groupedData d ∧ d.smallHecke

def geometricData (d : RouteData) : Prop := smallData d ∧ ¬d.smallLift

def activeData (d : RouteData) : Prop := geometricData d ∧ d.active

def nearData (d : RouteData) : Prop := activeData d ∧ ¬d.far

def retainedNearData (d : RouteData) : Prop := nearData d ∧ ¬d.discard

def packetData (d : RouteData) : Prop := retainedNearData d ∧ ¬d.largeDivisor

/-- Endpoint-sensitive predicates for the leaves of the actual routing tree. -/
def routeGuard (d : RouteData) : AnalyticRoute → Prop
  | .lowInverse => Low d.block
  | .highDiagonal => High d.block ∧ logU1 d.block < 0
  | .groupedLargeHecke => groupedData d ∧ ¬d.smallHecke
  | .highSmallLift => smallData d ∧ d.smallLift
  | .inactiveLength => geometricData d ∧ ¬d.active
  | .wholeFarLayer => activeData d ∧ d.far
  | .discardedOmega => nearData d ∧ d.discard
  | .largeNonunit => retainedNearData d ∧ d.largeDivisor
  | .conductorFallback => packetData d ∧ ¬d.conductorNear
  | .signedProgression => packetData d ∧ d.conductorNear

/-- The order matches the analytic cuts. In particular the whole far layer
returns before the predicate reads its nonunit or conductor data. -/
def selectRoute (d : RouteData) : AnalyticRoute := by
  classical
  exact if Low d.block then .lowInverse
  else if logU1 d.block < 0 then .highDiagonal
  else if ¬d.smallHecke then .groupedLargeHecke
  else if d.smallLift then .highSmallLift
  else if ¬d.active then .inactiveLength
  else if d.far then .wholeFarLayer
  else if d.discard then .discardedOmega
  else if d.largeDivisor then .largeNonunit
  else if ¬d.conductorNear then .conductorFallback
  else .signedProgression

theorem route_guard_iff_select (d : RouteData) (route : AnalyticRoute) :
    routeGuard d route ↔ selectRoute d = route := by
  classical
  unfold selectRoute
  split_ifs <;> cases route <;>
    simp_all [routeGuard, packetData, retainedNearData, nearData, activeData,
      geometricData, smallData, groupedData, Low, High, not_lt, not_le]

theorem exhaustive_case_routing (d : RouteData) : ∃! route, routeGuard d route := by
  refine ⟨selectRoute d, (route_guard_iff_select _ _).mpr rfl, ?_⟩
  intro route hr
  exact ((route_guard_iff_select _ _).mp hr).symm

/-- The actual Hecke group, selected via the fourth-power cutoff, gives the
post-selection density guard and its equality case. -/
theorem route_small_hecke_density (d : RouteData) (hz : 0 ≤ d.z) (he : d.smallHecke) :
    0 ≤ logU1 d.block - 2 * d.z ∧
    (logU1 d.block - 2 * d.z = 0 ↔ d.z = 0 ∧ logU1 d.block = 0) := by
  unfold RouteData.smallHecke at he
  exact ⟨by linarith, ⟨fun heq => ⟨by linarith, by linarith⟩,
    fun ⟨hz0, hu0⟩ => by simp [hz0, hu0]⟩⟩

/-- The same guard on positive actual scales. The input fourth-power comparison
is the exact comparison against \(e_*\), before deriving \(U_e\ge1\). -/
theorem small_hecke_actual_density (e U₁ : ℝ) (he : 1 ≤ e) (hcut : e ^ 4 ≤ U₁) :
    1 ≤ U₁ / e ^ 2 ∧ (U₁ / e ^ 2 = 1 ↔ e = 1 ∧ U₁ = 1) := by
  have he' : 0 < e := by linarith
  have hsq : 0 < e ^ 2 := pow_pos he' 2
  have hsq1 : 1 ≤ e ^ 2 := by nlinarith [sq_nonneg (e - 1)]
  have hsq4 : e ^ 2 ≤ e ^ 4 := by
    calc
      e ^ 2 = e ^ 2 * 1 := by ring
      _ ≤ e ^ 2 * e ^ 2 := mul_le_mul_of_nonneg_left hsq1 hsq.le
      _ = e ^ 4 := by ring
  refine ⟨(le_div_iff₀ hsq).mpr (by simpa using hsq4.trans hcut), ?_⟩
  constructor
  · intro hh
    have hu : U₁ = e ^ 2 := by
      simpa using (div_eq_iff hsq.ne').mp hh
    have hrev : e ^ 2 ≤ 1 := by
      apply le_of_mul_le_mul_left _ hsq
      calc
        e ^ 2 * e ^ 2 = e ^ 4 := by ring
        _ ≤ U₁ := hcut
        _ = e ^ 2 * 1 := by simp [hu]
    have heq : e = 1 := by nlinarith [sq_nonneg (e - 1)]
    exact ⟨heq, by simp [hu, heq]⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- All junction equalities of Proposition 5.1. Earlier strict tests are
recorded at each junction since later variables do not decide earlier routes. -/
theorem case_routing_equalities (d : RouteData) :
    (d.block.Q0 = (d.block.p - d.block.S) / 2 → routeGuard d .lowInverse) ∧
    (High d.block → logU1 d.block = 0 →
      (d.smallHecke ↔ d.z ≤ 0) ∧ (0 < d.z → routeGuard d .groupedLargeHecke)) ∧
    (4 * d.z = logU1 d.block → d.smallHecke) ∧
    (0 ≤ d.z → d.smallHecke → logU1 d.block - 2 * d.z = 0 →
      d.z = 0 ∧ logU1 d.block = 0) ∧
    (High d.block → 0 ≤ logU1 d.block → d.smallHecke →
      d.block.t - d.block.S - d.block.G - 2 * d.block.j = 1 / 200 →
      routeGuard d .highSmallLift) ∧
    (highLength d.block = -d.tol → d.active) ∧
    (High d.block → 0 ≤ logU1 d.block → d.smallHecke → ¬d.smallLift →
      d.active → d.h = d.hstar → routeGuard d .wholeFarLayer) ∧
    ((-d.h = d.omegaCut ∨ -d.h = highLength d.block + d.tol) → ¬d.discard) ∧
    (High d.block → 0 ≤ logU1 d.block → d.smallHecke → ¬d.smallLift →
      d.active → ¬d.far → ¬d.discard →
      (d.ld1 = 5 / 88 ∨ d.ld2 = 5 / 88) → routeGuard d .largeNonunit) ∧
    (High d.block → 0 ≤ logU1 d.block → d.smallHecke → ¬d.smallLift →
      d.active → ¬d.far → ¬d.discard → ¬d.largeDivisor →
      d.lf = conductorCut d.block d.z d.tol → routeGuard d .signedProgression) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro he
    exact he.le
  · intro hi hu
    constructor
    · unfold RouteData.smallHecke
      constructor <;> intro hz <;> linarith
    · intro hz
      exact ⟨⟨hi, hu.ge⟩, fun hs => by
        unfold RouteData.smallHecke at hs
        linarith⟩
  · intro he
    exact he.le
  · intro hz hs he
    exact ((route_small_hecke_density d hz hs).2.mp he)
  · intro hi hu he hℓ
    exact ⟨⟨⟨hi, hu⟩, he⟩, hℓ.le⟩
  · intro he
    exact he.ge
  · intro hi hu he hn ha hh
    exact ⟨⟨⟨⟨⟨hi, hu⟩, he⟩, hn⟩, ha⟩, hh.ge⟩
  · intro he hd
    rcases he with he | he
    · exact (ne_of_lt hd.1) he.symm
    · exact (ne_of_lt hd.2) he.symm
  · intro hi hu he hn ha hh ho hd
    refine ⟨⟨⟨⟨⟨⟨⟨hi, hu⟩, he⟩, hn⟩, ha⟩, hh⟩, ho⟩, ?_⟩
    rcases hd with hd | hd
    · exact hd.ge.trans (le_max_left _ _)
    · exact hd.ge.trans (le_max_right _ _)
  · intro hi hu he hn ha hh ho hd hf
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hi, hu⟩, he⟩, hn⟩, ha⟩, hh⟩, ho⟩, hd⟩, hf.le⟩

def AnalyticRoute.contribution : AnalyticRoute → Contribution
  | .lowInverse | .highDiagonal | .highSmallLift => .oldDensity
  | .groupedLargeHecke => .oldTail
  | .inactiveLength => .highLength
  | .wholeFarLayer => .inverseTail
  | .discardedOmega => .discardedOmega
  | .largeNonunit => .largeNonunit
  | .conductorFallback => .conductorFallback
  | .signedProgression => .signedWithProgression

/-- Connecting the terminal decision to the guard needed by its row estimate. -/
theorem routed_contribution_guard (d : RouteData) (route : AnalyticRoute)
    (hr : routeGuard d route) :
    Retained route.contribution d.block d.z d.h d.lf d.tol (max d.ld1 d.ld2) d.hstar := by
  cases route
  · exact Or.inl hr
  · exact Or.inr (Or.inr hr.2.le)
  · exact hr.1.2
  · exact Or.inr (Or.inl ⟨hr.1.1.1, hr.2⟩)
  · exact ⟨hr.1.1.1.1, lt_of_not_ge hr.2⟩
  · exact ⟨hr.1.1.1.1.1, hr.2⟩
  · exact ⟨hr.1.1.1.1.1.1, hr.2.2⟩
  · exact ⟨hr.1.1.1.1.1.1.1, hr.1.1.1.2, hr.2⟩
  · exact ⟨hr.1.1.1.1.1.1.1.1, lt_of_not_ge hr.2⟩
  · exact ⟨hr.1.1.1.1.1.1.1.1, lt_of_not_ge hr.1.1.1.2, hr.2⟩


/-- Passing the complement of the discard test supplies the near-layer budget. -/
theorem retained_near_omega (d : RouteData) (hkeep : ¬d.discard) :
    RetainedOmega d.block d.h (max d.omegaCut d.tol) := by
  unfold RetainedOmega pp
  by_cases hlarge : d.omegaCut < -d.h
  · have hr : -d.h ≤ highLength d.block + d.tol :=
      le_of_not_gt fun hr => hkeep ⟨hlarge, hr⟩
    exact hr.trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  · calc
      -d.h ≤ d.omegaCut := le_of_not_gt hlarge
      _ ≤ max d.omegaCut d.tol := le_max_left _ _
      _ ≤ max (highLength d.block) 0 + max d.omegaCut d.tol :=
        le_add_of_nonneg_left (le_max_right _ _)

theorem retained_small_nonunits (d : RouteData) (hsmall : ¬d.largeDivisor)
    (hd₁ : 0 ≤ d.ld1) (hd₂ : 0 ≤ d.ld2) : SmallNonunits d.ld1 d.ld2 := by
  have hh : max d.ld1 d.ld2 < 5 / 88 := lt_of_not_ge hsmall
  exact ⟨hd₁, (le_max_left _ _).trans_lt hh, hd₂, (le_max_right _ _).trans_lt hh⟩

/-- The far decision is a decision on the whole layer, with any packet data. -/
theorem whole_far_layer_packet_irrelevant (d : RouteData) (ld₁ ld₂ lf : ℝ) :
    routeGuard { d with ld1 := ld₁, ld2 := ld₂, lf := lf } .wholeFarLayer ↔
      routeGuard d .wholeFarLayer := Iff.rfl


/-! ## The seventeen rational corner rows -/

def oldLowCorner (a b p : ℝ) : ℝ := a + 7 * b / 2 - 5 * p / 2

def oldSmallLiftCorner (a b p : ℝ) : ℝ := 3 / 200 + 7 * a + 9 * b - 9 * p

def signedCorner (b p : ℝ) : ℝ := 11 * b / 2 - 3 * p

def progressionCorner (a b p : ℝ) : ℝ := 4 * a + 17 * b / 2 - 7 * p

def farCorner (a b p : ℝ) : ℝ := a + 9 * b / 2 - 3 * p

/-- Defaults are old-density low and grouped large-Hecke high.
The other alternatives only change the relevant row. -/
inductive CornerCase where
  | standard | oldSmallLift | oldAbsorbed | largeHeckeLow

def cornerUpper (row : Contribution) (choice : CornerCase) (a b p z h tol : ℝ) : ℝ :=
  let copt := min (typeIClearanceB a b p) (typeIClearanceA a b p)
  match row with
  | .typeIZero => 4 * (b - p)
  | .typeIWeil | .outerDiagonal => -2 * copt
  | .outerZero => -2 * copt + 2 * (a - p)
  | .diagonal => diagonalCorner a b p
  | .continuous => continuousCorner a b p
  | .oldDensity =>
    match choice with
    | .oldSmallLift => oldSmallLiftCorner a b p
    | .oldAbsorbed => diagonalCorner a b p
    | _ => oldLowCorner a b p
  | .oldTail =>
    match choice with
    | .largeHeckeLow => continuousCorner a b p
    | _ => oldLowCorner a b p
  | .highLength | .discardedOmega | .conductorFallback => -tol - 2 * z
  | .largeNonunit => 4 * a + 5 * b - 5 * p - 5 / 88 - 2 * z
  | .lowGcd => lowGcdCorner a b p
  | .highGcd => highGcdCorner a b p
  | .signedPrimary => signedCorner b p - 4 * z
  | .signedWithProgression => signedCorner b p - 4 * z + (progressionCorner a b p + h + 2 * tol)
  | .inverseTail => farCorner a b p - 25 * h / 32 - 3 * z

def rowTable (row : Contribution) (choice : CornerCase) (i : Fin 4) (z h tol : ℝ) : ℝ :=
  match row with
  | .typeIZero => ![-20 / 11, -20 / 11, -5532 / 3037, -8 / 3] i
  | .typeIWeil | .outerDiagonal => ![-4 / 11, -7 / 1089, 0, 0] i
  | .outerZero => ![-16 / 11, -922 / 1089, -2538 / 3037, -2 / 3] i
  | .diagonal => ![-43 / 352, -563 / 23232, -1189 / 48592, -19 / 64] i
  | .continuous => ![-2 / 11, -41 / 726, -171 / 3037, -1 / 2] i
  | .oldDensity =>
    match choice with
    | .oldSmallLift => ![-1967 / 2200, -1211 / 72600, -5089 / 607400, -791 / 600] i
    | .oldAbsorbed => ![-43 / 352, -563 / 23232, -1189 / 48592, -19 / 64] i
    | _ => ![-3 / 22, -4 / 363, -71 / 6074, -2 / 3] i
  | .oldTail =>
    match choice with
    | .largeHeckeLow => ![-2 / 11, -41 / 726, -171 / 3037, -1 / 2] i
    | _ => ![-3 / 22, -4 / 363, -71 / 6074, -2 / 3] i
  | .highLength | .discardedOmega | .conductorFallback => -tol - 2 * z
  | .largeNonunit => ![-45 / 88, -29 / 2904, -1369 / 267256, -191 / 264] i - 2 * z
  | .lowGcd => ![-123 / 352, -1657 / 23232, -1699 / 24296, -51 / 64] i
  | .highGcd => ![-107 / 352, -601 / 23232, -615 / 24296, -185 / 192] i
  | .signedPrimary => ![0, 0, -14 / 3037, -7 / 6] i - 4 * z
  | .signedWithProgression => ![-6 / 11, -16 / 363, -142 / 3037, -8 / 3] i + h + 2 * tol - 4 * z
  | .inverseTail => ![-1 / 11, 25 / 726, 100 / 3037, -5 / 6] i - 25 * h / 32 - 3 * z

/-- Exact values of the conditional envelopes, in units of \(4E\).
The three threshold rows have identical caps in all columns. -/
theorem row_vertex_table (row : Contribution) (choice : CornerCase) (i : Fin 4) (z h tol : ℝ) :
    cornerUpper row choice (realVertex i).1 (realVertex i).2 1 z h tol =
      rowTable row choice i z h tol := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  cases row <;> cases choice <;> rcases hi with rfl | rfl | rfl | rfl <;>
    norm_num [cornerUpper, rowTable, realVertex, vertex, oldLowCorner, oldSmallLiftCorner,
      signedCorner, progressionCorner, farCorner, diagonalCorner, continuousCorner,
      lowGcdCorner, highGcdCorner, typeIClearanceB, typeIClearanceA, pp, nu, min_def, max_def] <;> ring

theorem progression_corner_table (i : Fin 4) :
    progressionCorner (realVertex i).1 (realVertex i).2 1 = ![-6 / 11, -16 / 363, -128 / 3037, -3 / 2] i := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> norm_num [progressionCorner, realVertex, vertex]

theorem activity_and_depth_corner_table (i : Fin 4) :
    4 * (realVertex i).1 + 5 * (realVertex i).2 - 5 = ![-5 / 11, 17 / 363, 157 / 3037, -2 / 3] i ∧
    4 - 2 * (realVertex i).1 - 5 * (realVertex i).2 = ![4 / 11, 41 / 363, 342 / 3037, 1] i := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> norm_num [realVertex, vertex]

/-! ## Corner contractions and the parent-dependent transition -/

/-- The affine corner forms in (6.1). The separate lift-cut offset is constant. -/
inductive AffineCorner
  | continuous | lowOld | smallLift | lowGcd | highGcd | activity | signed | progression | inverse

def AffineCorner.coefficients : AffineCorner → ℝ × ℝ × ℝ
  | .continuous => (1, 5 / 2, 3 / 2)
  | .lowOld => (1, 7 / 2, 2)
  | .smallLift => (7, 9, 7)
  | .lowGcd => (71 / 32, 277 / 64, 181 / 64)
  | .highGcd => (71 / 32, 341 / 64, 213 / 64)
  | .activity => (4, 5, 4)
  | .signed => (0, 11 / 2, 5 / 2)
  | .progression => (4, 17 / 2, 11 / 2)
  | .inverse => (1, 9 / 2, 5 / 2)

def AffineCorner.value (c : AffineCorner) (a b p : ℝ) : ℝ :=
  match c with
  | .continuous => continuousCorner a b p
  | .lowOld => a + 7 * b / 2 - 5 * p / 2
  | .smallLift => 7 * a + 9 * b - 9 * p
  | .lowGcd => lowGcdCorner a b p
  | .highGcd => highGcdCorner a b p
  | .activity => 4 * a + 5 * b - 5 * p
  | .signed => 11 * b / 2 - 3 * p
  | .progression => 4 * a + 17 * b / 2 - 7 * p
  | .inverse => a + 9 * b / 2 - 3 * p

theorem affine_contracts (c : AffineCorner) (a₀ b₀ lam μ δ : ℝ)
    (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) :
    let (a, b, p) := shrink a₀ b₀ lam μ δ
    let (A, B, C) := c.coefficients
    c.value a b p = c.value a₀ b₀ 1 - (A * lam + B * μ + C * δ) ∧
      c.value a b p ≤ c.value a₀ b₀ 1 := by
  cases c <;> dsimp [shrink, AffineCorner.value, AffineCorner.coefficients,
    continuousCorner, lowGcdCorner, highGcdCorner, nu] <;>
    constructor <;> first | (ring_nf; done) | linarith

theorem diag_contracts (a₀ b₀ lam μ δ : ℝ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) :
    let (a, b, p) := shrink a₀ b₀ lam μ δ
    diagonalCorner a b p ≤
      diagonalCorner a₀ b₀ 1 - 25 * lam / 32 - 89 * μ / 64 - 57 * δ / 64 :=
  common_diagonal_contracts a₀ b₀ lam μ δ hμ hδ

theorem opt_clearance_contracts (a₀ b₀ lam μ δ : ℝ) :
    let (a, b, p) := shrink a₀ b₀ lam μ δ
    typeIClearanceB a b p = typeIClearanceB a₀ b₀ 1 + lam + 2 * μ / 3 + 2 * δ / 3 ∧
      typeIClearanceA a b p = typeIClearanceA a₀ b₀ 1 + 5 * lam / 3 + 2 * μ / 3 + δ :=
  ⟨typeI_clearance_B_increment _ _ _ _ _, typeI_clearance_A_increment _ _ _ _ _⟩

def hMinus (a b p : ℝ) : ℝ := (32 / 25) * (a + 9 * b / 2 - 3 * p)
def hPlus (a b p : ℝ) : ℝ := 7 * p - 4 * a - 17 * b / 2
def edgeCut (a b : ℝ) : ℝ := hPlus a b 1

def parentSwitch (a b : ℝ) : ℝ := (max 0 (hMinus a b 1) + hPlus a b 1) / 2

theorem switch_width (a b p : ℝ) :
    hPlus a b p - hMinus a b p = (542 * p - 264 * a - 713 * b) / 50 := by
  unfold hMinus hPlus
  ring

theorem switch_contraction (a₀ b₀ lam μ δ : ℝ) :
    let (a, b, p) := shrink a₀ b₀ lam μ δ
    hMinus a b p = hMinus a₀ b₀ 1 - (32 / 25) * (lam + 9 * μ / 2 + 5 * δ / 2) ∧
      hPlus a b p = hPlus a₀ b₀ 1 + 4 * lam + 17 * μ / 2 + 11 * δ / 2 := by
  dsimp [shrink, hMinus, hPlus]
  constructor <;> ring

theorem switch_survives_subblocks (B : Block) (a₀ b₀ hstar : ℝ)
    (hsub : SubblockOf B a₀ b₀) (hlo : hMinus a₀ b₀ 1 < hstar)
    (hhi : hstar < hPlus a₀ b₀ 1) :
    hMinus B.a B.b B.p < hstar ∧ hstar < hPlus B.a B.b B.p := by
  obtain ⟨lam, μ, δ, hlam, hμ, hδ, heq⟩ := hsub.scales
  rcases Prod.mk.inj heq with ⟨ha, hbp⟩
  rcases Prod.mk.inj hbp with ⟨hb, hp⟩
  have h := switch_contraction a₀ b₀ lam μ δ
  simp only [shrink, ← ha, ← hb, ← hp] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem choose_parent_switch (a b : ℝ) (hwall : 5 * a + 2 * b ≤ 4)
    (hsplice : 264 * a + 713 * b < 542) :
    0 < parentSwitch a b ∧ hMinus a b 1 < parentSwitch a b ∧
      parentSwitch a b < hPlus a b 1 := by
  have hw := switch_width a b 1
  have hpos : 0 < hPlus a b 1 := by unfold hPlus; linarith
  have hab : hMinus a b 1 < hPlus a b 1 := by linarith
  have hm : max 0 (hMinus a b 1) < hPlus a b 1 := max_lt_iff.mpr ⟨hpos, hab⟩
  unfold parentSwitch
  exact ⟨by linarith [le_max_left 0 (hMinus a b 1)],
    by linarith [le_max_right 0 (hMinus a b 1)], by linarith⟩

theorem edge_switch_equal (a b : ℝ) (he : 264 * a + 713 * b = 542) :
    hMinus a b 1 = edgeCut a b := by
  unfold edgeCut
  linarith [switch_width a b 1]

theorem edge_switch_endpoints :
    edgeCut (421 / 726) (6 / 11) = 16 / 363 ∧
      edgeCut (1768 / 3037) (1654 / 3037) = 128 / 3037 := by
  norm_num [edgeCut, hPlus]

theorem edge_inward_guards (a b η : ℝ) (he : 264 * a + 713 * b = 542) :
    hPlus (a - η) (b - η) 1 = edgeCut a b + 25 * η / 2 ∧
      hMinus (a - η) (b - η) 1 = edgeCut a b - (32 / 25) * (11 * η / 2) := by
  have heq := edge_switch_equal a b he
  unfold edgeCut hMinus hPlus at *
  exact ⟨by ring, by linarith⟩

/-! ## Uniform parent estimates -/

structure ParentCorners (a b : ℝ) : Prop where
  continuous : continuousCorner a b 1 ≤ -1 / 1000
  diagonal : diagonalCorner a b 1 ≤ -1 / 1000
  lowOld : a + 7 * b / 2 - 5 / 2 ≤ -1 / 1000
  lowGcd : lowGcdCorner a b 1 ≤ -1 / 1000
  highGcd : highGcdCorner a b 1 ≤ -1 / 1000
  liftBase : 7 * a + 9 * b - 9 ≤ -71 / 3037
  activity : 4 * a + 5 * b - 5 ≤ 157 / 3037
  depth : 342 / 3037 ≤ 4 - 2 * a - 5 * b
  spacing : 613 / 6074 ≤ 3 / 2 - a - 3 * b / 2

theorem parent_corners (a b : ℝ) (hsum : 1 ≤ a + b) (hcap : b ≤ 6 / 11)
    (hwall : 5 * a + 2 * b ≤ 4) (hsplice : 264 * a + 713 * b ≤ 542) :
    ParentCorners a b := by
  have hdiag : diagonalCorner a b 1 ≤ -1 / 1000 := by
    unfold diagonalCorner pp nu
    by_cases hb : (1 : ℝ) / 2 - b ≤ 0
    · rw [max_eq_right hb]
      linarith
    · rw [max_eq_left (le_of_not_ge hb)]
      linarith
  refine ⟨?_, hdiag, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold continuousCorner; linarith
  · linarith
  · unfold lowGcdCorner nu; linarith
  · unfold highGcdCorner nu; linarith
  · linarith
  · linarith
  · linarith
  · linarith

private theorem subblock_coordinates (A : Block) (a b : ℝ) (hsub : SubblockOf A a b) :
    ∃ lam μ δ : ℝ, 0 ≤ lam ∧ 0 ≤ μ ∧ 0 ≤ δ ∧
      A.a = a - lam - δ ∧ A.b = b - μ - δ ∧ A.p = 1 - δ := by
  obtain ⟨lam, μ, δ, hlam, hμ, hδ, h⟩ := hsub.scales
  change (A.a, A.b, A.p) = (a - lam - δ, b - μ - δ, 1 - δ) at h
  exact ⟨lam, μ, δ, hlam, hμ, hδ, congrArg Prod.fst h,
    congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) h,
    congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) h⟩

/-- Intermediate corner bounds for a true subblock. These do not compare raw ledger values. -/
structure SubblockCorners (A : Block) (a b : ℝ) : Prop where
  continuous : continuousCorner A.a A.b A.p ≤ -1 / 1000
  diagonal : diagonalCorner A.a A.b A.p ≤ -1 / 1000
  lowOld : A.a + 7 * A.b / 2 - 5 * A.p / 2 ≤ -1 / 1000
  lowGcd : lowGcdCorner A.a A.b A.p ≤ -1 / 1000
  highGcd : highGcdCorner A.a A.b A.p ≤ -1 / 1000
  liftBase : 7 * A.a + 9 * A.b - 9 * A.p ≤ -71 / 3037
  activity : highCorner A ≤ 157 / 3037
  depth : 342 / 3037 ≤ 4 * A.p - 2 * A.a - 5 * A.b
  spacing : 613 / 6074 ≤ 3 * A.p / 2 - A.a - 3 * A.b / 2
  signed : 11 * A.b / 2 - 3 * A.p ≤ 11 * b / 2 - 3
  bothCutoffs : hMinus A.a A.b A.p ≤ hMinus a b 1 ∧ hPlus a b 1 ≤ hPlus A.a A.b A.p
  pSubA : A.a - A.p ≤ a - 1
  pSubB : A.b - A.p ≤ b - 1
  optA : typeIClearanceA a b 1 ≤ typeIClearanceA A.a A.b A.p
  optB : typeIClearanceB a b 1 ≤ typeIClearanceB A.a A.b A.p

theorem subblock_corners (A : Block) (a b : ℝ) (h : ParentCorners a b)
    (hsub : SubblockOf A a b) : SubblockCorners A a b := by
  obtain ⟨lam, μ, δ, hlam, hμ, hδ, ha, hb, hp⟩ := subblock_coordinates A a b hsub
  have hdiag := diag_contracts a b lam μ δ hμ hδ
  simp only [shrink, ← ha, ← hb, ← hp] at hdiag
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have h0 := h.continuous; unfold continuousCorner at h0 ⊢; linarith
  · linarith [h.diagonal]
  · linarith [h.lowOld]
  · have h0 := h.lowGcd; unfold lowGcdCorner nu at h0 ⊢; linarith
  · have h0 := h.highGcd; unfold highGcdCorner nu at h0 ⊢; linarith
  · linarith [h.liftBase]
  · unfold highCorner; linarith [h.activity]
  · linarith [h.depth]
  · linarith [h.spacing]
  · linarith
  · unfold hMinus; linarith
  · unfold hPlus; linarith
  · linarith
  · linarith
  · unfold typeIClearanceA; linarith
  · unfold typeIClearanceB; linarith

/-! ## A common margin for the exact and padded row bounds -/

structure TransitionBudget (a b hstar tol : ℝ) : Prop where
  corners : ParentCorners a b
  aCap : a ≤ 2 / 3
  bCap : b ≤ 6 / 11
  tol_nonneg : 0 ≤ tol
  tol_le : tol ≤ 1 / 25000
  typeA : tol ≤ 2 * typeIClearanceA a b 1
  typeB : tol ≤ 2 * typeIClearanceB a b 1
  signed : 11 * b / 2 - 3 ≤ -tol
  near : hstar + 2 * tol ≤ hPlus a b 1
  far : (25 / 32) * (hMinus a b 1 - hstar) ≤ -tol

theorem positive_parent_budget (a b : ℝ) (hsum : 1 < a + b) (hcap : b < 6 / 11)
    (hwall : 5 * a + 2 * b < 4) (hsplice : 264 * a + 713 * b < 542) :
    ∃ tol, 0 < tol ∧ TransitionBudget a b (parentSwitch a b) tol := by
  obtain ⟨_, hlo, hhi⟩ := choose_parent_switch a b hwall.le hsplice
  let s := parentSwitch a b
  let tA := 2 * typeIClearanceA a b 1
  let tB := 2 * typeIClearanceB a b 1
  let tS := 3 - 11 * b / 2
  let tN := (hPlus a b 1 - s) / 2
  let tF := (25 / 32) * (s - hMinus a b 1)
  let tol : ℝ := min (1 / 25000) (min tA (min tB (min tS (min tN tF))))
  have hA : 0 < tA := by dsimp [tA, typeIClearanceA]; linarith
  have hB : 0 < tB := by dsimp [tB, typeIClearanceB]; linarith
  have hS : 0 < tS := by dsimp [tS]; linarith
  have hN : 0 < tN := by dsimp [tN, s]; linarith
  have hF : 0 < tF := by dsimp [tF, s]; linarith
  have ht : 0 < tol := by
    dsimp [tol]
    exact lt_min (by norm_num) (lt_min hA (lt_min hB (lt_min hS (lt_min hN hF))))
  have h₀ : tol ≤ (1 : ℝ) / 25000 := min_le_left _ _
  have h₁ : tol ≤ min tA (min tB (min tS (min tN tF))) := min_le_right _ _
  have h₂ := le_min_iff.mp h₁
  have h₃ := le_min_iff.mp h₂.2
  have h₄ := le_min_iff.mp h₃.2
  have h₅ := le_min_iff.mp h₄.2
  have hS' := h₄.1
  have hN' := h₅.1
  have hF' := h₅.2
  dsimp [tS] at hS'
  dsimp [tN, s] at hN'
  dsimp [tF, s] at hF'
  exact ⟨tol, ht, ⟨parent_corners a b hsum.le hcap.le hwall.le hsplice.le,
    by linarith, hcap.le, ht.le, h₀, h₂.1, h₃.1, by linarith,
    by linarith, by linarith⟩⟩

theorem edge_inward_budget (a b η : ℝ) (he : 264 * a + 713 * b = 542)
    (hlo : 1654 / 3037 ≤ b) (hhi : b ≤ 6 / 11)
    (hη : 0 < η) (hηmax : η ≤ 1 / 10 ^ 5) :
    TransitionBudget (a - η) (b - η) (edgeCut a b) (4 * η) := by
  have hwall : 5 * a + 2 * b ≤ 4 := by linarith
  have hsum : 817 / 726 ≤ a + b := by linarith
  have hopt : 499 / 9111 ≤ typeIClearanceB a b 1 := by
    unfold typeIClearanceB
    linarith
  have ⟨hn, hf⟩ := edge_inward_guards a b η he
  refine ⟨parent_corners (a - η) (b - η) (by linarith) (by linarith)
    (by linarith) (by linarith), by linarith, by linarith, by linarith,
    by linarith, ?_, ?_, by linarith, by linarith, by linarith⟩
  · unfold typeIClearanceA; linarith
  · unfold typeIClearanceB at hopt ⊢; linarith

/-- The physical and frequency endpoints used on the exact representative. -/
structure TranslatedScales (A B : Block) (pad : ℝ) : Prop where
  a_eq : B.a = A.a + 7 * pad
  b_eq : B.b = A.b + 12 * pad
  p_eq : B.p = A.p + 6 * pad

theorem exact_representative_scales (B : Block) (pad : ℝ) :
    TranslatedScales B (exactRepresentative B pad) pad :=
  ⟨rfl, rfl, rfl⟩

theorem exact_representative_unshifted (B : Block) :
    TranslatedScales B B 0 := ⟨by ring, by ring, by ring⟩

private theorem diagonal_translation (A B : Block) (pad : ℝ) (hp : 0 ≤ pad)
    (h : TranslatedScales A B pad) :
    diagonalCorner B.a B.b B.p ≤ diagonalCorner A.a A.b A.p + 25 * pad := by
  have hpp : pp (B.p / 2 - B.b) ≤ pp (A.p / 2 - A.b) := by
    unfold pp
    exact max_le_max (by linarith [h.p_eq, h.b_eq]) le_rfl
  unfold diagonalCorner nu
  linarith [h.a_eq, h.b_eq, h.p_eq]

private theorem depth_ratio_translation (B : Block) (pad : ℝ) :
    depthRatio (exactRepresentative B pad) = depthRatio B := rfl

/-! ## Coverage of the seventeen normalized contributions -/

/-- The enlarged algebraic tests on a representative. The true Hecke grouping
is performed by the router on the actual block. -/
private def RebasedGuard (row : Contribution) (B : Block)
    (z h lf tol ld hstar pad : ℝ) : Prop :=
  match row with
  | .oldDensity =>
    Low B ∨ (High B ∧ liftExponent B ≤ liftCut + 5 * pad) ∨ logU1 B ≤ 0
  | .oldTail => True
  | .largeNonunit => High B ∧ -(tol + 30 * pad) ≤ highLength B ∧ 5 / 88 ≤ ld
  | .signedWithProgression =>
    High B ∧ h < hstar ∧ lf ≤ conductorCut B z (tol + 30 * pad)
  | other => Retained other B z h lf tol ld hstar

private theorem bound_on_translated_scales (row : Contribution) (A B : Block)
    (a₀ b₀ z h lf tol ld hstar pad : ℝ)
    (hsub : SubblockOf A a₀ b₀) (hm : TranslatedScales A B pad)
    (hb : ExactBlock B) (hz : 0 ≤ z) (hp : 0 ≤ pad) (hpad : pad ≤ 1 / 1000000)
    (budget : TransitionBudget a₀ b₀ hstar tol)
    (hrow : RebasedGuard row B z h lf tol ld hstar pad) :
    rawRow row B z h lf tol ld ≤ -tol + 256 * pad := by
  have c := subblock_corners A a₀ b₀ budget.corners hsub
  obtain ⟨ha, hb', hp'⟩ := hm
  have htol := budget.tol_le
  have hbcap := budget.bCap
  have hacap := budget.aCap
  have hpA := c.pSubA
  have hpB := c.pSubB
  have hspacing : 0 ≤ 3 * B.p / 2 - B.a - 3 * B.b / 2 := by
    linarith [c.spacing]
  have hoptA : (tol - 24 * pad) / 2 ≤ typeIClearanceA B.a B.b B.p := by
    have hc := c.optA
    have ht := budget.typeA
    unfold typeIClearanceA at hc ht ⊢
    linarith
  have hoptB : (tol - 24 * pad) / 2 ≤ typeIClearanceB B.a B.b B.p := by
    have hc := c.optB
    have ht := budget.typeB
    unfold typeIClearanceB at hc ht ⊢
    linarith
  have hgap := le_min hoptB hoptA
  rw [cutoff_clearance_identity B] at hgap
  have hElementary : B.j - B.a ≤ B.b - B.p ∧
      B.j + rOpt B + B.a / 2 - B.b ≤ (cStar B - rOpt B) / 2 ∧
      (B.j - B.t) / 2 ≤ (cStar B - rOpt B) / 2 ∧
      B.j - B.t / 2 - B.b / 2 ≤ (cStar B - rOpt B) / 2 + (B.a - B.p) / 2 :=
    elementary_row_bounds B.a B.b B.p B.j B.t hb.j_le hb.ropt_le_t
  have hdiag : diagonalRow B ≤ -1 / 1000 + 25 * pad :=
    (diagonal_corner_bound B hb).trans ((diagonal_translation A B pad hp ⟨ha, hb', hp'⟩).trans
      (add_le_add_left c.diagonal _))
  have hcont : B.a + 5 * B.b / 2 - 2 * B.p ≤ -1 / 1000 + 25 * pad := by
    have hc := c.continuous
    unfold continuousCorner at hc
    linarith
  have hlow : B.a + 7 * B.b / 2 - 5 * B.p / 2 ≤ -1 / 1000 + 34 * pad := by
    linarith [c.lowOld]
  have hsigned : 11 * B.b / 2 - 3 * B.p ≤ -tol + 48 * pad := by
    linarith [c.signed, budget.signed]
  cases row <;> simp only [RebasedGuard, Retained, rawRow, Contribution.generator,
    rowGeneratorValue] at hrow ⊢
  case typeIZero => linarith [hElementary.1]
  case typeIWeil => linarith [hElementary.2.1]
  case outerDiagonal => linarith [hElementary.2.2.1]
  case outerZero => linarith [hElementary.2.2.2]
  case diagonal => linarith
  case continuous =>
    have hh := continuous_corner_bound B hb
    unfold continuousCorner at hh
    linarith
  case oldDensity =>
    rcases hrow with hlo | ⟨hhi, hlift⟩ | hu
    · linarith [low_old_density_corner B hb hlo]
    · have hh := high_small_lift_with_spacing B hb hhi hspacing
      unfold liftCut at hlift
      linarith [c.liftBase, hb.S_nonneg, hb.Vd_nonneg, sub_nonneg.mpr hb.k_le,
        show 0 ≤ lossK B from sub_nonneg.mpr hb.k_le]
    · linarith [old_density_le_diag B hu]
  case oldTail =>
    rcases le_total 0 (logU1 B) with hu | hu
    · rcases high_or_low B with hi | lo
      · linarith [large_e_high B hb hi hu]
      · linarith [large_e_low B hb lo hu]
    · unfold oldTail
      linarith
  case highLength => linarith [hrow.2]
  case largeNonunit =>
    obtain ⟨hi, hr, hld⟩ := hrow
    have hJ := active_length_j_bound B hb hi
    have hj : 5 / 88 ≤ B.j := by
      have hj₀ := hb.j_le
      unfold cStar at hj₀
      have hj' : 0 ≤ lossJ B := sub_nonneg.mpr hb.j_le
      linarith
    have hmin := le_min hld hj
    have hr' := high_length_le_corner B hb hi
    have hc := c.activity
    unfold highCorner at hr' hc
    linarith
  case discardedOmega => linarith [hrow.2]
  case lowGcd =>
    have hh := low_gcd_corner_bound B hb hrow
    have hc := c.lowGcd
    unfold lowGcdCorner nu at hh hc
    linarith
  case highGcd =>
    have hh := high_gcd_corner_bound B hb hrow
    have hc := c.highGcd
    unfold highGcdCorner nu at hh hc
    linarith
  case signedPrimary => linarith [signed_primary B hb hrow z hz]
  case signedWithProgression =>
    obtain ⟨hi, hh, hcut⟩ := hrow
    have hn := c.bothCutoffs.2
    have hbt := budget.near
    unfold hPlus at hn hbt
    have hpr := signed_progression_algebra B hb hi z h lf (tol + 30 * pad) hcut
    linarith [signed_primary B hb hi z hz, hb.S_nonneg, hb.G_nonneg, hb.U_nonneg,
      hb.Vd_nonneg, hb.RM_nonneg]
  case inverseTail =>
    have hh := c.bothCutoffs.1
    have hbt := budget.far
    unfold hMinus at hh hbt
    linarith [inverse_tail_with_hecke B hb hrow.1 z h, hrow.2]
  case conductorFallback =>
    linarith [Spectral3422.far_conductor_fallback B z lf tol hrow.2]

theorem retained_exact_row_bound (row : Contribution) (B : Block)
    (a₀ b₀ z h lf tol ld hstar : ℝ) (hsub : SubblockOf B a₀ b₀)
    (hb : ExactBlock B) (hz : 0 ≤ z) (budget : TransitionBudget a₀ b₀ hstar tol)
    (hrow : Retained row B z h lf tol ld hstar) :
    rawRow row B z h lf tol ld ≤ -tol := by
  have h' : RebasedGuard row B z h lf tol ld hstar 0 := by
    cases row <;> simp only [RebasedGuard, Retained, liftExponent, liftCut, mul_zero,
      add_zero] at hrow ⊢ <;> assumption
  simpa only [mul_zero, add_zero] using
    bound_on_translated_scales row B B a₀ b₀ z h lf tol ld hstar 0 hsub
      (exact_representative_unshifted B) hb hz le_rfl (by norm_num) budget h'

theorem raw_row_lipschitz (row : Contribution) (B C : Block)
    (z h lf tol ld pad : ℝ) (hp : 0 ≤ pad)
    (hdist : ∀ i, |blockRowValues B z h lf tol ld i - blockRowValues C z h lf tol ld i| ≤ pad) :
    |rawRow row B z h lf tol ld - rawRow row C z h lf tol ld| ≤ 128 * pad :=
  (raw_row_padding row.generator B C z h lf tol ld pad hp hdist).trans
    (mul_le_mul_of_nonneg_right (row_generator_slope_bound row.generator) hp)

theorem representative_raw_row (row : Contribution) (B : Block)
    (z h lf tol ld pad : ℝ) (hp : 0 ≤ pad) :
    |rawRow row B z h lf tol ld - rawRow row (exactRepresentative B pad) z h lf tol ld| ≤
      1536 * pad := by
  have h' := raw_row_lipschitz row B (exactRepresentative B pad) z h lf tol ld
    (12 * pad) (by linarith) (exact_representative_distance B z h lf tol ld pad hp)
  linarith

theorem exact_representative_lift_change (B : Block) (pad : ℝ) :
    liftExponent (exactRepresentative B pad) = liftExponent B + 5 * pad := by
  dsimp [liftExponent, exactRepresentative]
  ring

theorem exact_representative_hecke (B : Block) (pad : ℝ)
    (hp : 0 ≤ pad) : logU1 (exactRepresentative B pad) ≤ logU1 B := by
  unfold logU1 exactRepresentative
  split_ifs <;> linarith

theorem padded_rows_budget (row : Contribution) (B : Block)
    (a₀ b₀ z h lf tol ld hstar pad : ℝ) (hsub : SubblockOf B a₀ b₀)
    (hb : PaddedBlock B pad) (hz : 0 ≤ z) (hpad : pad ≤ 1 / 1000000)
    (budget : TransitionBudget a₀ b₀ hstar tol)
    (hrow : Retained row B z h lf tol ld hstar) :
    rawRow row B z h lf tol ld ≤ -tol + 1792 * pad := by
  let C := exactRepresentative B pad
  have hp := hb.pad_nonneg
  have hC : ExactBlock C := exact_representative_block B pad hb
  have ⟨hi, lo⟩ := exact_representative_density B pad hp
  have hbound (r : Contribution) (hr : RebasedGuard r C z h lf tol ld hstar pad) :
      rawRow r B z h lf tol ld ≤ -tol + 1792 * pad := by
    have hr' := bound_on_translated_scales r B C a₀ b₀ z h lf tol ld hstar pad hsub
      (exact_representative_scales B pad) hC hz hp hpad budget hr
    have herr := (abs_le.mp (representative_raw_row r B z h lf tol ld pad hp)).2
    change rawRow r B z h lf tol ld - rawRow r C z h lf tol ld ≤ 1536 * pad at herr
    linarith
  cases row <;> simp only [Retained] at hrow
  case typeIZero => exact hbound .typeIZero trivial
  case typeIWeil => exact hbound .typeIWeil trivial
  case outerDiagonal => exact hbound .outerDiagonal trivial
  case outerZero => exact hbound .outerZero trivial
  case diagonal => exact hbound .diagonal trivial
  case continuous => exact hbound .continuous trivial
  case oldDensity =>
    apply hbound .oldDensity
    rcases hrow with hlo | ⟨hhi, hlift⟩ | hu
    · exact Or.inl (lo.mpr hlo)
    · refine Or.inr (Or.inl ⟨hi.mpr hhi, ?_⟩)
      change liftExponent C ≤ liftCut + 5 * pad
      rw [exact_representative_lift_change]
      exact add_le_add_left hlift (5 * pad)
    · exact Or.inr (Or.inr ((exact_representative_hecke B pad hp).trans hu))
  case oldTail => exact hbound .oldTail trivial
  case highLength =>
    simp only [rawRow, Contribution.generator, rowGeneratorValue]
    linarith [hrow.2]
  case largeNonunit =>
    obtain ⟨hhi, hr, hld⟩ := hrow
    apply hbound .largeNonunit
    refine ⟨hi.mpr hhi, ?_, hld⟩
    change -(tol + 30 * pad) ≤ highLength (exactRepresentative B pad)
    have hnear := (exact_representative_high_length B pad hp hhi).1
    linarith
  case discardedOmega =>
    simp only [rawRow, Contribution.generator, rowGeneratorValue]
    linarith [hrow.2]
  case lowGcd => exact hbound .lowGcd (lo.mpr hrow)
  case highGcd => exact hbound .highGcd (hi.mpr hrow)
  case signedPrimary => exact hbound .signedPrimary (hi.mpr hrow)
  case signedWithProgression =>
    obtain ⟨hhi, hh, hf⟩ := hrow
    exact hbound .signedWithProgression ⟨hi.mpr hhi, hh,
      exact_representative_conductor_near B z lf tol pad hp hhi hf⟩
  case inverseTail => exact hbound .inverseTail ⟨hi.mpr hrow.1, hrow.2⟩
  case conductorFallback =>
    simp only [rawRow, Contribution.generator, rowGeneratorValue]
    linarith [Spectral3422.far_conductor_fallback B z lf tol hrow.2]

theorem edge_inward_rows_le_neg_four_eta (row : Contribution) (B : Block)
    (a b η z h lf ld : ℝ) (he : frontier a b) (hη : 0 < η) (hηmax : η ≤ 1 / 10 ^ 5)
    (hsub : SubblockOf B (a - η) (b - η)) (hb : ExactBlock B) (hz : 0 ≤ z)
    (hrow : Retained row B z h lf (4 * η) ld (edgeCut a b)) :
    rawRow row B z h lf (4 * η) ld ≤ -4 * η := by
  obtain ⟨hs, hlo, hhi⟩ := (frontier_iff_ordinate a b).mp he
  have hh := retained_exact_row_bound row B (a - η) (b - η) z h lf (4 * η) ld (edgeCut a b)
    hsub hb hz (edge_inward_budget a b η hs hlo hhi hη hηmax) hrow
  linarith

theorem edge_inward_padded_rows (row : Contribution) (B : Block)
    (a b η z h lf ld pad : ℝ) (he : frontier a b) (hη : 0 < η) (hηmax : η ≤ 1 / 10 ^ 5)
    (hsub : SubblockOf B (a - η) (b - η)) (hb : PaddedBlock B pad) (hz : 0 ≤ z)
    (hpad : pad ≤ 1 / 1000000)
    (hrow : Retained row B z h lf (4 * η) ld (edgeCut a b)) :
    rawRow row B z h lf (4 * η) ld ≤ -4 * η + 1792 * pad := by
  obtain ⟨hs, hlo, hhi⟩ := (frontier_iff_ordinate a b).mp he
  have hh := padded_rows_budget row B (a - η) (b - η) z h lf (4 * η) ld (edgeCut a b) pad
    hsub hb hz hpad (edge_inward_budget a b η hs hlo hhi hη hηmax) hrow
  linarith

theorem absorb_row_padding (E η pad ε : ℝ)
    (hrow : 4 * E ≤ -4 * η + 1792 * pad) (hpad : 448 * pad ≤ ε) :
    E ≤ -η + ε := by linarith

/-- The actual-scale version of the fourth-root cutoff used by the router. -/
def heckeCutoff (U₁ : ℝ) : ℝ := Real.sqrt (Real.sqrt U₁)

theorem hecke_cutoff_equiv (e U₁ : ℝ) (he : 0 ≤ e) (hU : 0 ≤ U₁) :
    e ≤ heckeCutoff U₁ ↔ e ^ 4 ≤ U₁ := by
  have hf : (heckeCutoff U₁) ^ 4 = U₁ := by
    unfold heckeCutoff
    calc
      (Real.sqrt (Real.sqrt U₁)) ^ 4 = ((Real.sqrt (Real.sqrt U₁)) ^ 2) ^ 2 := by ring
      _ = U₁ := by rw [Real.sq_sqrt (Real.sqrt_nonneg U₁), Real.sq_sqrt hU]
  calc
    e ≤ heckeCutoff U₁ ↔ e ^ 4 ≤ (heckeCutoff U₁) ^ 4 :=
      (pow_le_pow_iff_left₀ he (Real.sqrt_nonneg _) (by decide : (4 : ℕ) ≠ 0)).symm
    _ ↔ e ^ 4 ≤ U₁ := by rw [hf]

theorem small_hecke_cutoff_density (e U₁ : ℝ) (he : 1 ≤ e) (hU : 0 ≤ U₁)
    (hcut : e ≤ heckeCutoff U₁) :
    1 ≤ U₁ / e ^ 2 ∧ (U₁ / e ^ 2 = 1 ↔ e = 1 ∧ U₁ = 1) :=
  small_hecke_actual_density e U₁ he ((hecke_cutoff_equiv e U₁ (by linarith) hU).mp hcut)

/-- The selected terminal contribution uses the budget for that same actual route. -/
theorem routed_exact_row_bound (d : RouteData) (route : AnalyticRoute) (a₀ b₀ : ℝ)
    (hsub : SubblockOf d.block a₀ b₀) (hb : ExactBlock d.block) (hz : 0 ≤ d.z)
    (budget : TransitionBudget a₀ b₀ d.hstar d.tol) (hr : routeGuard d route) :
    rawRow route.contribution d.block d.z d.h d.lf d.tol (max d.ld1 d.ld2) ≤ -d.tol :=
  retained_exact_row_bound _ _ _ _ _ _ _ _ _ _ hsub hb hz budget
    (routed_contribution_guard d route hr)

theorem routed_padded_row_bound (d : RouteData) (route : AnalyticRoute) (a₀ b₀ pad : ℝ)
    (hsub : SubblockOf d.block a₀ b₀) (hb : PaddedBlock d.block pad) (hz : 0 ≤ d.z)
    (hpad : pad ≤ 1 / 1000000)
    (budget : TransitionBudget a₀ b₀ d.hstar d.tol) (hr : routeGuard d route) :
    rawRow route.contribution d.block d.z d.h d.lf d.tol (max d.ld1 d.ld2) ≤
      -d.tol + 1792 * pad :=
  padded_rows_budget _ _ _ _ _ _ _ _ _ _ _ hsub hb hz hpad budget
    (routed_contribution_guard d route hr)

theorem edge_cut_range (a b : ℝ) (he : frontier a b) :
    128 / 3037 ≤ edgeCut a b ∧ edgeCut a b ≤ 16 / 363 := by
  obtain ⟨hs, hlo, hhi⟩ := (frontier_iff_ordinate a b).mp he
  unfold edgeCut hPlus
  exact ⟨by linarith, by linarith⟩

theorem subblock_high_small_margin (B : Block) (a₀ b₀ : ℝ) (hp : ParentCorners a₀ b₀)
    (hsub : SubblockOf B a₀ b₀) (hb : ExactBlock B) (hi : High B)
    (hlift : liftExponent B ≤ liftCut) : oldDensity B ≤ -5089 / 607400 := by
  have c := subblock_corners B a₀ b₀ hp hsub
  exact high_small_fixed_margin B hb hi c.spacing hlift c.liftBase

/-- A padded physical margin measured on the actual layer, using the exact
representative only to compare the length deficit. -/
theorem padded_active_physical_margin (B : Block) (a₀ b₀ pad tol h padOmega : ℝ)
    (hparent : ParentCorners a₀ b₀) (hsub : SubblockOf B a₀ b₀)
    (hb : PaddedBlock B pad) (hi : High B) (htol : 0 ≤ tol) (hact : -tol ≤ highLength B)
    (homega : RetainedOmega B h padOmega) :
    7451 / 75925 - (32 / 25) * tol - padOmega - 105 * pad ≤ depthRatio B + h := by
  let C := exactRepresentative B pad
  have c := subblock_corners B a₀ b₀ hparent hsub
  have hp := hb.pad_nonneg
  have hC : ExactBlock C := exact_representative_block B pad hb
  have hhi : High C := (exact_representative_density B pad hp).1.mpr hi
  obtain ⟨ha, hb', hp'⟩ := exact_representative_scales B pad
  have hr : highLength B - 30 * pad ≤ highLength C :=
    (exact_representative_high_length B pad hp hi).1
  obtain ⟨hJ, hT, _, hK, hQ⟩ := block_losses_nonnegative C hC
  have hX : (25 / 32) * lossX C ≤ 157 / 3037 + tol + 88 * pad := by
    have hh := high_length_deficits C hC hhi
    have hc := c.activity
    unfold highCorner at hc hh
    linarith [hC.S_nonneg, hC.G_nonneg, hC.RM_nonneg]
  have hU : C.U ≤ deltaQ C := by unfold deltaQ; linarith [hC.q0u_le]
  have hdepth : depthRatio C - highLength B ≥
      7451 / 75925 - (7 / 25) * tol - 105 * pad := by
    linarith [physical_length_deficits C hC hhi, c.depth, hC.S_nonneg, hC.G_nonneg,
      hC.Vd_nonneg]
  change depthRatio (exactRepresentative B pad) - highLength B ≥ _ at hdepth
  rw [depth_ratio_translation] at hdepth
  unfold RetainedOmega pp at homega
  rcases le_total 0 (highLength B) with hpos | hneg
  · rw [max_eq_left hpos] at homega
    linarith
  · rw [max_eq_right hneg] at homega
    linarith

theorem padded_physical_length_guard (B : Block) (a₀ b₀ pad tol h padOmega ld1 ld2 : ℝ)
    (hparent : ParentCorners a₀ b₀) (hsub : SubblockOf B a₀ b₀)
    (hb : PaddedBlock B pad) (hi : High B) (htol : 0 ≤ tol) (hact : -tol ≤ highLength B)
    (homega : RetainedOmega B h padOmega) (hsmall : SmallNonunits ld1 ld2)
    (hbudget : (32 / 25) * tol + padOmega + 105 * pad < 276063 / 6681400) :
    PhysicalLength B h ld1 ld2 := by
  have hh := padded_active_physical_margin B a₀ b₀ pad tol h padOmega
    hparent hsub hb hi htol hact homega
  obtain ⟨_, hd1, _, hd2⟩ := hsmall
  exact ⟨by linarith, by linarith⟩

end
end Spectral3422
