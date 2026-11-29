module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Finite certificate for the spectral nine-eighths region

The normalized rows are the exponents in the nonzero frequency argument.
The finite inequalities take the trace, Fourier and spectral estimates
from the paper as inputs.
-/

set_option autoImplicit false

@[expose] public section

namespace SpectralNineEighths
noncomputable section

/-! ## The exact exponent ledger -/

def pp (x : ℝ) : ℝ := max x 0

def nu : ℝ := 7 / 64

def s0 : ℝ := 25 / 32

def hStar : ℝ := 39 / 880

structure Block where
  a : ℝ
  b : ℝ
  p : ℝ
  j : ℝ
  t : ℝ
  S : ℝ
  G : ℝ
  Q0 : ℝ
  U : ℝ
  Vd : ℝ
  RM : ℝ
  x : ℝ
  k : ℝ

def cStar (B : Block) : ℝ := B.a + B.b - B.p

def rOpt (B : Block) : ℝ := min (B.b / 3) ((B.p - 2 * B.a + B.b) / 3)

def Q (B : Block) : ℝ := 2 * B.t - 2 * B.S - B.G

def x0 (B : Block) : ℝ := B.j + B.t - B.S - B.G

def k0 (B : Block) : ℝ := B.b + B.t - B.a - 2 * B.S - B.G

def Rf (B : Block) : ℝ := pp (B.j - B.t + B.S + B.G)

def m2 (B : Block) : ℝ := min (2 * B.j + Rf B) (B.x + 2 * Rf B)

def D1 (B : Block) : ℝ := pp ((B.p - B.S) / 2 - B.Q0)

def B1 (B : Block) : ℝ := pp (2 * (Q B + B.b - B.t) - (B.p - B.S) - B.x - B.k)

def commonPrefix (B : Block) : ℝ := 2 * (B.t - B.b - 2 * B.S - B.G)

def rowPrefix (B : Block) : ℝ :=
  commonPrefix B + 2 * (B.Q0 - Q B) + B.U + B.Vd + D1 B + 2 * nu * B1 B

structure ExactBlock (B : Block) : Prop where
  a_pos : 0 < B.a
  b_pos : 0 < B.b
  p_pos : 0 < B.p
  a_gt_half_b : B.b / 2 < B.a
  ropt_pos : 0 < rOpt B
  ropt_le_t : rOpt B ≤ B.t
  t_le : B.t ≤ B.b / 2
  j_nonneg : 0 ≤ B.j
  j_le : B.j ≤ cStar B
  j_lt_t : B.j < B.t
  S_nonneg : 0 ≤ B.S
  G_nonneg : 0 ≤ B.G
  Q0_nonneg : 0 ≤ B.Q0
  U_nonneg : 0 ≤ B.U
  Vd_nonneg : 0 ≤ B.Vd
  RM_nonneg : 0 ≤ B.RM
  x_nonneg : 0 ≤ B.x
  k_nonneg : 0 ≤ B.k
  sg_le : B.S + B.G ≤ B.t
  q0u_le : B.Q0 + B.U ≤ Q B
  q0v_le : B.Q0 + B.Vd ≤ Q B
  x_le : B.x ≤ x0 B
  k_le : B.k ≤ k0 B

def High (B : Block) : Prop := (B.p - B.S) / 2 < B.Q0

def Low (B : Block) : Prop := B.Q0 ≤ (B.p - B.S) / 2

def deltaQ (B : Block) : ℝ := Q B - B.Q0

def lossJ (B : Block) : ℝ := cStar B - B.j

def lossT (B : Block) : ℝ := B.b / 2 - B.t

def lossX (B : Block) : ℝ := x0 B - B.x

def lossK (B : Block) : ℝ := k0 B - B.k

def logU1 (B : Block) : ℝ := B.x + B.k - B.U - B.Vd - B.RM - B.Q0

def depthRatio (B : Block) : ℝ := B.x - B.k + B.Vd - B.U - B.RM

def highCorner (B : Block) : ℝ := 4 * B.a + 5 * B.b - 5 * B.p

def highLength (B : Block) : ℝ :=
  rowPrefix B + (4 * B.j + B.k + B.x - B.U - B.Vd - B.RM - B.Q0)

def lowLength (B : Block) : ℝ := highLength B

def highDeficit (B : Block) : ℝ :=
  (5 - 2 * nu) * lossJ B + 2 * lossT B + (1 - 2 * nu) * (lossX B + lossK B) +
    5 * B.S + 3 * B.G + B.RM + deltaQ B

def RetainedOmega (B : Block) (h padOmega : ℝ) : Prop := -h ≤ pp (highLength B) + padOmega

def SmallNonunits (ld1 ld2 : ℝ) : Prop := 0 ≤ ld1 ∧ ld1 < 5 / 88 ∧ 0 ≤ ld2 ∧ ld2 < 5 / 88

def PhysicalLength (B : Block) (h ld1 ld2 : ℝ) : Prop :=
  ld1 < depthRatio B + h ∧ ld2 < depthRatio B + h

def diagonalRow (B : Block) : ℝ := rowPrefix B + (B.k - B.Vd + m2 B)

def continuousRow (B : Block) : ℝ :=
  commonPrefix B + 2 * B.j + Rf B + B.k + pp (B.x - Q B) + pp (B.k - Q B)

def oldDensity (B : Block) : ℝ :=
  rowPrefix B + (2 * B.k + B.x + m2 B - B.U - 2 * B.Vd - B.RM - B.Q0)

def oldTail (B : Block) : ℝ := diagonalRow B + logU1 B / 2

def highGcd (B : Block) : ℝ := rowPrefix B + (4 * B.j + B.G + 2 * B.k - 2 * B.Vd - B.Q0)

def lowGcd (B : Block) : ℝ :=
  rowPrefix B + (4 * B.j + 2 * B.G - B.U + 2 * B.k - 2 * B.Vd - B.Q0)

def logLe (B : Block) (z : ℝ) : ℝ := B.k - B.Vd - z

def logH (B : Block) (z h : ℝ) : ℝ := h + logU1 B - 2 * z

def conductorCut (B : Block) (z tol : ℝ) : ℝ :=
  2 * (highLength B + logLe B z - 2 * B.j + deltaQ B / 2 + tol)

def conductorFallbackRow (B : Block) (z lf : ℝ) : ℝ :=
  highLength B - 2 * z + logLe B z - 2 * B.j + deltaQ B / 2 - lf / 2

def rawSignedPrimary (B : Block) (z : ℝ) : ℝ :=
  highLength B - 2 * z + (2 * logLe B z - 2 * B.j - (B.t - B.S - B.G) + deltaQ B + B.G / 2)

def logProgressionRatio (B : Block) (z h lf : ℝ) : ℝ :=
  lf + B.G + logH B z h + (B.t - B.S - B.G) - 2 * logLe B z

def inverseTailRow (B : Block) (z h : ℝ) : ℝ :=
  highLength B - 2 * z + (logLe B z - 2 * B.j - s0 * h)

def diagonalCorner (a b p : ℝ) : ℝ :=
  a + 5 * b / 2 - 2 * p + pp (p / 2 - b) + 2 * nu * (p - a - b / 2)

def continuousCorner (a b p : ℝ) : ℝ := a + 5 * b / 2 - 2 * p

def highGcdCorner (a b p : ℝ) : ℝ :=
  4 * (a + b - p) + b - 2 * a + 2 * nu * (a + 3 * b / 2 - p)

def lowGcdCorner (a b p : ℝ) : ℝ :=
  4 * (a + b - p) - 2 * a + p / 2 + 2 * nu * (a + 3 * b / 2 - p)

private theorem pp_mono {x y : ℝ} (h : x ≤ y) : pp x ≤ pp y :=
  max_le_max h le_rfl

private theorem pp_of_nonneg {x : ℝ} (h : 0 ≤ x) : pp x = x :=
  max_eq_left h

private theorem pp_of_nonpos {x : ℝ} (h : x ≤ 0) : pp x = 0 :=
  max_eq_right h

private theorem pp_add_nonneg_bound (x d : ℝ) (hd : 0 ≤ d) :
    pp (x + d) ≤ pp x + d := by
  apply max_le
  · exact add_le_add_left (le_max_left x 0) d
  · exact add_nonneg (le_max_right x 0) hd

private theorem positive_part_neg (x : ℝ) : x + pp (-x) = pp x := by
  rcases le_total 0 x with h | h
  · rw [pp, max_eq_right (by linarith : -x ≤ 0), pp, max_eq_left h]
    ring
  · rw [pp, max_eq_left (by linarith : 0 ≤ -x), pp, max_eq_right h]
    ring

private theorem first_density_high (B : Block) (hi : High B) : D1 B = 0 := by
  unfold High at hi
  exact max_eq_right (by linarith)

private theorem first_density_low (B : Block) (lo : Low B) :
    D1 B = (B.p - B.S) / 2 - B.Q0 := by
  exact max_eq_left (sub_nonneg.mpr lo)

theorem high_or_low (B : Block) : High B ∨ Low B :=
  lt_or_ge ((B.p - B.S) / 2) B.Q0

theorem block_losses_nonnegative (B : Block) (hb : ExactBlock B) :
    0 ≤ lossJ B ∧ 0 ≤ lossT B ∧ 0 ≤ lossX B ∧ 0 ≤ lossK B ∧ 0 ≤ deltaQ B := by
  refine ⟨sub_nonneg.mpr hb.j_le, sub_nonneg.mpr hb.t_le, sub_nonneg.mpr hb.x_le,
    sub_nonneg.mpr hb.k_le, sub_nonneg.mpr ?_⟩
  linarith [hb.q0u_le, hb.U_nonneg]

theorem bessel_deficit (B : Block) (hb : ExactBlock B) :
    B1 B = lossJ B + lossX B + lossK B := by
  obtain ⟨hj, _, hx, hk, _⟩ := block_losses_nonnegative B hb
  have h : 2 * (Q B + B.b - B.t) - (B.p - B.S) - B.x - B.k =
      lossJ B + lossX B + lossK B := by
    unfold Q lossJ cStar lossX x0 lossK k0
    ring
  unfold B1 pp
  rw [h, max_eq_left (by linarith : 0 ≤ lossJ B + lossX B + lossK B)]

private theorem fibre_loss_bound (B : Block) (hb : ExactBlock B) : Rf B ≤ B.S + B.G := by
  apply max_le <;> linarith [hb.j_lt_t, hb.S_nonneg, hb.G_nonneg]

theorem hecke_small_log_nonnegative (B : Block) (z : ℝ) (hz : 0 ≤ z)
    (he : 4 * z ≤ logU1 B) : 0 ≤ logU1 B - 2 * z := by
  linarith

theorem high_clearance (B : Block) (hb : ExactBlock B) :
    3 * B.p / 2 - B.a - 3 * B.b / 2 + B.S / 2 + B.G ≤ (B.p - B.S) / 2 - x0 B := by
  unfold x0
  linarith [show B.j ≤ B.a + B.b - B.p from hb.j_le, hb.t_le]

theorem high_clearance_retained (B : Block) (hb : ExactBlock B)
    (hclear : 9 / 88 ≤ 3 * B.p / 2 - B.a - 3 * B.b / 2) :
    9 / 88 ≤ (B.p - B.S) / 2 - x0 B := by
  linarith [high_clearance B hb, hb.S_nonneg, hb.G_nonneg]

theorem high_above_two_X1 (B : Block) (hb : ExactBlock B) (hi : High B) (logTwo : ℝ)
    (hclear : 9 / 88 ≤ 3 * B.p / 2 - B.a - 3 * B.b / 2) (htwo : logTwo < 9 / 88) :
    B.x - B.U - B.RM + logTwo < B.Q0 := by
  unfold High at hi
  linarith [high_clearance_retained B hb hclear, hb.x_le, hb.U_nonneg, hb.RM_nonneg]

theorem high_above_two_X1_padded (B : Block) (hi : High B) (logTwo pad : ℝ)
    (hclear : 9 / 88 ≤ (B.p - B.S) / 2 - x0 B)
    (hx : B.x - B.U - B.RM ≤ x0 B + pad) (htwo : logTwo < 9 / 88 - pad) :
    B.x - B.U - B.RM + logTwo < B.Q0 := by
  unfold High at hi
  linarith

theorem high_length_row (B : Block) (hi : High B) :
    highLength B =
      -2 * B.b - 2 * B.S - B.G - deltaQ B + 4 * B.j + B.k + B.x - B.RM + 2 * nu * B1 B := by
  unfold highLength rowPrefix commonPrefix deltaQ Q
  rw [first_density_high B hi]
  ring

theorem high_deficit_identity (B : Block) (hb : ExactBlock B) (hi : High B) :
    highLength B = highCorner B - highDeficit B := by
  rw [high_length_row B hi, bessel_deficit B hb]
  unfold highCorner highDeficit lossJ lossT lossX lossK cStar x0 k0
  ring

theorem active_deficit_budget (B : Block) (hb : ExactBlock B) (hi : High B) :
    2 * lossT B + 5 * B.S + 3 * B.G ≤ highCorner B - highLength B := by
  rw [high_deficit_identity B hb hi]
  obtain ⟨hj, _, hx, hk, hq⟩ := block_losses_nonnegative B hb
  unfold highDeficit nu
  linarith [hb.RM_nonneg]

theorem active_integer_lift (B : Block) (hb : ExactBlock B) (hi : High B) :
    9 * B.p / 2 - 4 * (B.a + B.b) + highLength B / 2 ≤ B.t - B.S - B.G - 2 * B.j := by
  have h := active_deficit_budget B hb hi
  unfold lossT highCorner at h
  linarith [show B.j ≤ B.a + B.b - B.p from hb.j_le, hb.S_nonneg, hb.G_nonneg]

theorem active_fibre_length (B : Block) (hb : ExactBlock B) (hi : High B) :
    4 * B.p - 2 * B.a - 5 * B.b - 2 * nu * lossX B ≤ depthRatio B - highLength B := by
  rw [high_length_row B hi, bessel_deficit B hb]
  obtain ⟨hj, _, _, hk, _⟩ := block_losses_nonnegative B hb
  have hq : B.U ≤ deltaQ B := by
    unfold deltaQ
    linarith [hb.q0u_le]
  unfold depthRatio nu
  linarith [show lossJ B = B.a + B.b - B.p - B.j from rfl,
    show lossK B = B.b + B.t - B.a - 2 * B.S - B.G - B.k from rfl,
    hb.t_le, hb.S_nonneg, hb.G_nonneg, hb.Vd_nonneg]

theorem active_endpoint_losses_with_corner_pad (B : Block) (hb : ExactBlock B) (hi : High B) (tol cornerPad : ℝ)
    (hactive : -tol ≤ highLength B) (hcorner : highCorner B ≤ 4 / 88 + cornerPad) :
    lossJ B ≤ (4 / 88 + cornerPad + tol) / (5 - 2 * nu) ∧
      lossX B ≤ (4 / 88 + cornerPad + tol) / (1 - 2 * nu) := by
  have heq := high_deficit_identity B hb hi
  obtain ⟨hj, ht, hx, hk, hq⟩ := block_losses_nonnegative B hb
  unfold highDeficit nu at heq
  unfold nu
  constructor
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 5 - 2 * (7 / 64))).2
    linarith [hb.S_nonneg, hb.G_nonneg, hb.RM_nonneg]
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 2 * (7 / 64))).2
    linarith [hb.S_nonneg, hb.G_nonneg, hb.RM_nonneg]

theorem active_endpoint_losses (B : Block) (hb : ExactBlock B) (hi : High B) (tol : ℝ)
    (hactive : -tol ≤ highLength B) (hcorner : highCorner B ≤ 4 / 88) :
    lossJ B ≤ (4 / 88 + tol) / (5 - 2 * nu) ∧
      lossX B ≤ (4 / 88 + tol) / (1 - 2 * nu) := by
  simpa using active_endpoint_losses_with_corner_pad B hb hi tol 0 hactive (by simpa using hcorner)

theorem active_j_clearance (B : Block) (hb : ExactBlock B) (hi : High B) (tol : ℝ)
    (htol : tol ≤ 1 / 1760) (hactive : -tol ≤ highLength B)
    (hcorner : highCorner B ≤ 4 / 88) (hpb : 5 / 11 ≤ B.p - B.b) :
    5 / 88 < B.j := by
  have hj := (active_endpoint_losses B hb hi tol hactive hcorner).1
  have hbudget := active_deficit_budget B hb hi
  have htn : 0 ≤ lossT B := (block_losses_nonnegative B hb).2.1
  unfold highCorner at hbudget
  unfold lossJ cStar nu at hj
  have hj' := (le_div_iff₀ (by norm_num : (0 : ℝ) < 5 - 2 * (7 / 64))).1 hj
  linarith [hb.S_nonneg, hb.G_nonneg, hj']

theorem active_cStar_lower (B : Block) (hb : ExactBlock B) (hi : High B) (tol : ℝ)
    (hactive : -tol ≤ highLength B) (hpb : 5 / 11 ≤ B.p - B.b) :
    5 / 44 - tol / 4 ≤ cStar B := by
  have hbudget := active_deficit_budget B hb hi
  have htn : 0 ≤ lossT B := (block_losses_nonnegative B hb).2.1
  unfold highCorner at hbudget
  unfold cStar
  linarith [hb.S_nonneg, hb.G_nonneg]

theorem large_nonunit_bound (B : Block) (hb : ExactBlock B) (hi : High B)
    (z ld tol : ℝ) (_hz : 0 ≤ z) (htol : tol ≤ 1 / 1760) (hactive : -tol ≤ highLength B)
    (hcorner : highCorner B ≤ 4 / 88) (hpb : 5 / 11 ≤ B.p - B.b) (hld : 5 / 88 ≤ ld) :
    highLength B - 2 * z - min ld B.j ≤ -1 / 88 - 2 * z := by
  have hj := active_j_clearance B hb hi tol htol hactive hcorner hpb
  have hmin : 5 / 88 ≤ min ld B.j := le_min hld hj.le
  have hbudget := active_deficit_budget B hb hi
  have htn : 0 ≤ lossT B := (block_losses_nonnegative B hb).2.1
  linarith [hb.S_nonneg, hb.G_nonneg]

theorem active_fibre_clearance (B : Block) (hb : ExactBlock B) (hi : High B) (tol : ℝ)
    (hactive : -tol ≤ highLength B) (hcorner : highCorner B ≤ 4 / 88)
    (hgap : 10 / 88 ≤ 4 * B.p - 2 * B.a - 5 * B.b) :
    (10 - 28 / 25) / 88 - (7 / 25) * tol ≤ depthRatio B - highLength B := by
  have hx := (active_endpoint_losses B hb hi tol hactive hcorner).2
  have hd := active_fibre_length B hb hi
  unfold nu at hx hd
  exact by
    have hx' := (le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 2 * (7 / 64))).1 hx
    linarith

theorem retained_fibre_clearance (B : Block) (hb : ExactBlock B) (hi : High B)
    (h tol padOmega : ℝ) (htol : 0 ≤ tol) (_hpad : 0 ≤ padOmega) (hactive : -tol ≤ highLength B)
    (hcorner : highCorner B ≤ 4 / 88) (hgap : 10 / 88 ≤ 4 * B.p - 2 * B.a - 5 * B.b)
    (homega : RetainedOmega B h padOmega) :
    (10 - 28 / 25) / 88 - (32 / 25) * tol - padOmega ≤ depthRatio B + h := by
  have hf := active_fibre_clearance B hb hi tol hactive hcorner hgap
  unfold RetainedOmega at homega
  rcases le_total 0 (highLength B) with hr | hr
  · rw [pp, max_eq_left hr] at homega
    linarith
  · rw [pp, max_eq_right hr] at homega
    linarith

theorem small_nonunits_physical_length (B : Block) (hb : ExactBlock B) (hi : High B)
    (h tol padOmega ld1 ld2 : ℝ) (htol : 0 ≤ tol) (hpad : 0 ≤ padOmega) (hactive : -tol ≤ highLength B)
    (hcorner : highCorner B ≤ 4 / 88) (hgap : 10 / 88 ≤ 4 * B.p - 2 * B.a - 5 * B.b)
    (homega : RetainedOmega B h padOmega) (hsmall : SmallNonunits ld1 ld2)
    (hbudget : (32 / 25) * tol + padOmega < (5 - 28 / 25) / 88) :
    PhysicalLength B h ld1 ld2 := by
  have hf := retained_fibre_clearance B hb hi h tol padOmega htol hpad hactive hcorner hgap homega
  obtain ⟨_, h1, _, h2⟩ := hsmall
  exact ⟨by linarith, by linarith⟩

theorem physical_conductor_clearance (B : Block) (h ld1 ld2 lc ll logf : ℝ)
    (hp : PhysicalLength B h ld1 ld2) (hscale : lc - 2 * ll = depthRatio B + h)
    (hf1 : logf ≤ lc - ld1) (hf2 : logf ≤ lc - ld2) :
    logf / 2 < lc - ll - ld1 ∧ logf / 2 < lc - ll - ld2 := by
  exact ⟨by linarith [hp.1], by linarith [hp.2]⟩

/-! ## From the primitive rows to their corners -/

private theorem diagonal_density_bound (B : Block) (hb : ExactBlock B) :
    2 * (B.Q0 - Q B) + B.U + D1 B ≤ pp ((B.p - B.S) / 2 - Q B) := by
  have hq : B.Q0 ≤ Q B := by linarith [hb.q0u_le, hb.U_nonneg]
  rcases high_or_low B with hi | lo
  · rw [first_density_high B hi]
    have hp : 0 ≤ pp ((B.p - B.S) / 2 - Q B) := le_max_right _ _
    linarith [hb.q0u_le]
  · rw [first_density_low B lo]
    have hp : (B.p - B.S) / 2 - Q B ≤ pp ((B.p - B.S) / 2 - Q B) := le_max_left _ _
    linarith [hb.q0u_le]

private theorem diagonal_x_endpoint (B : Block) :
    m2 B + 2 * nu * lossX B ≤ 2 * B.j + Rf B + 2 * nu * pp (B.t - B.S - B.G - B.j) := by
  have he : x0 B - (2 * B.j - Rf B) = pp (B.t - B.S - B.G - B.j) := by
    have hn : -(B.t - B.S - B.G - B.j) = B.j - B.t + B.S + B.G := by ring
    have h := positive_part_neg (B.t - B.S - B.G - B.j)
    rw [hn] at h
    unfold x0 Rf
    linarith
  unfold nu lossX m2
  rcases le_total (2 * B.j - Rf B) B.x with hx | hx
  · linarith [min_le_left (2 * B.j + Rf B) (B.x + 2 * Rf B)]
  · linarith [min_le_right (2 * B.j + Rf B) (B.x + 2 * Rf B)]

theorem diagonal_bound (B : Block) (hb : ExactBlock B) :
    diagonalRow B ≤ 2 * B.j + 3 * B.t - B.a - B.b + pp (B.p / 2 - 2 * B.t) +
      2 * nu * pp (cStar B - B.j) + 2 * nu * pp (B.t - B.j) := by
  have hD := diagonal_density_bound B hb
  have hm := diagonal_x_endpoint B
  have hR := fibre_loss_bound B hb
  have hD' : pp ((B.p - B.S) / 2 - Q B) ≤ pp (B.p / 2 - 2 * B.t) + (3 * B.S / 2 + B.G) := by
    have h : (B.p - B.S) / 2 - Q B = B.p / 2 - 2 * B.t + (3 * B.S / 2 + B.G) := by
      unfold Q
      ring
    rw [h]
    exact pp_add_nonneg_bound _ _ (by linarith [hb.S_nonneg, hb.G_nonneg])
  have ht := pp_mono (show B.t - B.S - B.G - B.j ≤ B.t - B.j by
    linarith [hb.S_nonneg, hb.G_nonneg])
  have hk : B.k = k0 B - lossK B := by unfold lossK; ring
  have hkn : 0 ≤ lossK B := (block_losses_nonnegative B hb).2.2.2.1
  unfold diagonalRow rowPrefix
  rw [bessel_deficit B hb, hk, pp_of_nonneg (sub_nonneg.mpr hb.j_le)]
  unfold commonPrefix k0 nu lossJ at *
  linarith [hb.S_nonneg, hb.G_nonneg, hb.Vd_nonneg]

theorem continuous_bound (B : Block) (hb : ExactBlock B) :
    continuousRow B ≤ 2 * B.j + 3 * B.t - B.a - B.b + pp (B.b - B.a - B.t) := by
  have hx : pp (B.x - Q B) ≤ B.S := by
    apply max_le
    · have h := hb.x_le
      unfold x0 Q at *
      linarith [hb.j_lt_t]
    · exact hb.S_nonneg
  have hk : pp (B.k - Q B) ≤ pp (B.b - B.a - B.t) := by
    apply pp_mono
    have h := hb.k_le
    unfold k0 Q at *
    linarith
  have hk0 := hb.k_le
  have hR := fibre_loss_bound B hb
  unfold continuousRow commonPrefix k0 at *
  linarith [hb.S_nonneg, hb.G_nonneg]

theorem high_gcd_bound (B : Block) (hb : ExactBlock B) (hi : High B) :
    highGcd B ≤ 4 * B.j + 2 * B.t - 2 * B.a + 2 * nu * pp (cStar B + B.t) := by
  obtain ⟨_, _, _, hk, _⟩ := block_losses_nonnegative B hb
  have hp := le_max_left (cStar B + B.t) (0 : ℝ)
  have he : lossJ B + lossX B = cStar B + B.t - B.S - B.G - B.x := by
    unfold lossJ lossX x0
    ring
  have hk0 : B.k = k0 B - lossK B := by unfold lossK; ring
  have hq := hb.q0u_le
  unfold highGcd rowPrefix
  rw [first_density_high B hi, bessel_deficit B hb, he, hk0]
  unfold commonPrefix Q k0 nu pp at *
  linarith [hb.S_nonneg, hb.G_nonneg, hb.Vd_nonneg, hb.x_nonneg]

theorem low_length_endpoint (B : Block) (hb : ExactBlock B) (lo : Low B) :
    lowLength B ≤ 5 * B.j - B.a - B.b + B.p / 2 + 2 * nu * pp (cStar B - B.j) -
      7 * B.S / 2 - 2 * B.G - B.RM := by
  obtain ⟨_, _, hx, hk, _⟩ := block_losses_nonnegative B hb
  have hx0 : B.x = x0 B - lossX B := by unfold lossX; ring
  have hk0 : B.k = k0 B - lossK B := by unfold lossK; ring
  unfold lowLength highLength rowPrefix
  rw [first_density_low B lo, bessel_deficit B hb, hx0, hk0, pp, max_eq_left (sub_nonneg.mpr hb.j_le)]
  unfold commonPrefix Q x0 k0 lossJ nu
  linarith

theorem low_length (B : Block) (hb : ExactBlock B) (lo : Low B) :
    lowLength B ≤ 4 * (B.a + B.b) - 9 * B.p / 2 := by
  have h := low_length_endpoint B hb lo
  rw [pp, max_eq_left (sub_nonneg.mpr hb.j_le)] at h
  unfold cStar nu at h
  linarith [show B.j ≤ B.a + B.b - B.p from hb.j_le, hb.S_nonneg, hb.G_nonneg, hb.RM_nonneg]

theorem low_gcd_endpoint (B : Block) (hb : ExactBlock B) (lo : Low B) :
    lowGcd B ≤ 4 * B.j - 2 * B.a + B.p / 2 + 2 * nu * pp (cStar B + B.t) -
      9 * B.S / 2 - B.Vd := by
  have hk := (block_losses_nonnegative B hb).2.2.2.1
  have hp := le_max_left (cStar B + B.t) (0 : ℝ)
  have he : lossJ B + lossX B = cStar B + B.t - B.S - B.G - B.x := by
    unfold lossJ lossX x0
    ring
  have hk0 : B.k = k0 B - lossK B := by unfold lossK; ring
  unfold lowGcd rowPrefix
  rw [first_density_low B lo, bessel_deficit B hb, he, hk0]
  unfold commonPrefix Q k0 nu pp at *
  linarith [hb.S_nonneg, hb.G_nonneg, hb.x_nonneg]

theorem low_gcd (B : Block) (hb : ExactBlock B) (lo : Low B) :
    lowGcd B ≤ 4 * B.j - 2 * B.a + B.p / 2 + 2 * nu * pp (cStar B + B.t) := by
  linarith [low_gcd_endpoint B hb lo, hb.S_nonneg, hb.Vd_nonneg]

theorem diagonal_corner_bound (B : Block) (hb : ExactBlock B) :
    diagonalRow B ≤ diagonalCorner B.a B.b B.p := by
  have h := diagonal_bound B hb
  rw [pp_of_nonneg (sub_nonneg.mpr hb.j_le), pp_of_nonneg (sub_nonneg.mpr hb.j_lt_t.le)] at h
  have ht := sub_nonneg.mpr hb.t_le
  have hP := pp_add_nonneg_bound (B.p / 2 - B.b) (2 * (B.b / 2 - B.t)) (by linarith)
  have he : B.p / 2 - B.b + 2 * (B.b / 2 - B.t) = B.p / 2 - 2 * B.t := by ring
  rw [he] at hP
  unfold diagonalCorner cStar nu at *
  linarith [show B.j ≤ B.a + B.b - B.p from hb.j_le]

theorem continuous_corner_bound (B : Block) (hb : ExactBlock B) :
    continuousRow B ≤ continuousCorner B.a B.b B.p := by
  have h := continuous_bound B hb
  have ht := sub_nonneg.mpr hb.t_le
  have hP := pp_add_nonneg_bound (B.b / 2 - B.a) (B.b / 2 - B.t) ht
  have he : B.b / 2 - B.a + (B.b / 2 - B.t) = B.b - B.a - B.t := by ring
  rw [he, pp_of_nonpos (sub_nonpos.mpr hb.a_gt_half_b.le)] at hP
  unfold continuousCorner
  linarith [show B.j ≤ B.a + B.b - B.p from hb.j_le, hb.t_le]

theorem high_gcd_corner_bound (B : Block) (hb : ExactBlock B) (hi : High B) :
    highGcd B ≤ highGcdCorner B.a B.b B.p := by
  have h := high_gcd_bound B hb hi
  have ht : 0 ≤ B.t := le_trans hb.ropt_pos.le hb.ropt_le_t
  have hc : 0 ≤ cStar B := hb.j_nonneg.trans hb.j_le
  rw [pp, max_eq_left (add_nonneg hc ht)] at h
  unfold highGcdCorner cStar nu at *
  linarith [show B.j ≤ B.a + B.b - B.p from hb.j_le, hb.t_le]

theorem low_gcd_corner_bound (B : Block) (hb : ExactBlock B) (lo : Low B) :
    lowGcd B ≤ lowGcdCorner B.a B.b B.p := by
  have h := low_gcd B hb lo
  have ht : 0 ≤ B.t := le_trans hb.ropt_pos.le hb.ropt_le_t
  have hc : 0 ≤ cStar B := hb.j_nonneg.trans hb.j_le
  rw [pp, max_eq_left (add_nonneg hc ht)] at h
  unfold lowGcdCorner cStar nu at *
  linarith [show B.j ≤ B.a + B.b - B.p from hb.j_le, hb.t_le]

theorem old_density_high_below_index (B : Block) (hb : ExactBlock B) (hi : High B)
    (hindex : B.Q0 ≤ B.x - B.U - B.RM) :
    oldDensity B ≤ 4 * B.j + 2 * B.t - 2 * B.a + 2 * nu * pp (cStar B + B.t) := by
  have hRf := fibre_loss_bound B hb
  have hm : m2 B ≤ 2 * B.j + B.S + B.G := by
    exact (min_le_left _ _).trans (by linarith)
  have hk := (block_losses_nonnegative B hb).2.2.2.1
  have hp := le_max_left (cStar B + B.t) (0 : ℝ)
  have he : lossJ B + lossX B = cStar B + B.t - B.S - B.G - B.x := by
    unfold lossJ lossX x0
    ring
  have hk0 : B.k = k0 B - lossK B := by unfold lossK; ring
  have hq := hb.q0u_le
  have hj := hb.j_lt_t
  have hx := hb.x_le
  unfold oldDensity rowPrefix
  rw [first_density_high B hi, bessel_deficit B hb, he, hk0]
  unfold commonPrefix Q k0 x0 nu pp at *
  linarith [hb.S_nonneg, hb.G_nonneg, hb.Vd_nonneg, hb.U_nonneg, hb.RM_nonneg, hb.x_nonneg]

private theorem old_tail_bound (B : Block) (hb : ExactBlock B) :
    oldTail B ≤ commonPrefix B - 2 * Q B + 3 * B.Q0 / 2 + B.U / 2 + D1 B +
      2 * B.j + B.S + B.G + 3 * k0 B / 2 + x0 B / 2 + 2 * nu * lossJ B := by
  obtain ⟨_, _, hx, hk, _⟩ := block_losses_nonnegative B hb
  have hRf := fibre_loss_bound B hb
  have hm : m2 B ≤ 2 * B.j + B.S + B.G := by
    exact (min_le_left _ _).trans (by linarith)
  have hx0 : B.x = x0 B - lossX B := by unfold lossX; ring
  have hk0 : B.k = k0 B - lossK B := by unfold lossK; ring
  unfold oldTail diagonalRow rowPrefix logU1
  rw [bessel_deficit B hb, hx0, hk0]
  unfold nu
  linarith [hb.Vd_nonneg, hb.RM_nonneg]

theorem large_e_high (B : Block) (hb : ExactBlock B) (hi : High B) (_hu : 0 ≤ logU1 B) :
    oldTail B ≤ B.a + 7 * B.b / 2 - 5 * B.p / 2 := by
  have h := old_tail_bound B hb
  rw [first_density_high B hi] at h
  have hq : 3 * B.Q0 / 2 + B.U / 2 ≤ 3 * Q B / 2 := by linarith [hb.q0u_le, hb.U_nonneg]
  unfold Q at hq
  unfold commonPrefix Q k0 x0 lossJ cStar nu at h
  linarith [show B.j ≤ B.a + B.b - B.p from hb.j_le, hb.t_le, hb.S_nonneg, hb.G_nonneg]

theorem large_e_low (B : Block) (hb : ExactBlock B) (lo : Low B) (_hu : 0 ≤ logU1 B) :
    oldTail B ≤ B.a + 5 * B.b / 2 - 2 * B.p := by
  have h := old_tail_bound B hb
  rw [first_density_low B lo] at h
  have hq := hb.q0u_le
  unfold Q at hq
  unfold commonPrefix Q k0 x0 lossJ cStar nu at h
  linarith [show B.j ≤ B.a + B.b - B.p from hb.j_le, hb.t_le, hb.S_nonneg, hb.G_nonneg]

theorem signed_primary_endpoint (B : Block) (hb : ExactBlock B) (hi : High B) (z : ℝ) :
    rawSignedPrimary B z ≤ 3 * B.j + 3 * B.t + B.b - 3 * B.a + 2 * nu * pp (cStar B - B.j) -
      8 * B.S - 7 * B.G / 2 - 2 * B.Vd - B.RM - 4 * z := by
  obtain ⟨_, _, hx, hk, _⟩ := block_losses_nonnegative B hb
  have hx0 : B.x = x0 B - lossX B := by unfold lossX; ring
  have hk0 : B.k = k0 B - lossK B := by unfold lossK; ring
  unfold rawSignedPrimary
  rw [high_length_row B hi, bessel_deficit B hb, hx0]
  unfold logLe
  rw [hk0, pp, max_eq_left (sub_nonneg.mpr hb.j_le)]
  unfold x0 k0 nu lossJ
  linarith

theorem signed_primary (B : Block) (hb : ExactBlock B) (hi : High B) (z : ℝ) (_hz : 0 ≤ z) :
    rawSignedPrimary B z ≤ 11 * B.b / 2 - 3 * B.p - 4 * z := by
  have h := signed_primary_endpoint B hb hi z
  rw [pp, max_eq_left (sub_nonneg.mpr hb.j_le)] at h
  unfold cStar nu at h
  linarith [show B.j ≤ B.a + B.b - B.p from hb.j_le, hb.t_le, hb.S_nonneg, hb.G_nonneg,
    hb.Vd_nonneg, hb.RM_nonneg]

theorem signed_progression_algebra (B : Block) (hb : ExactBlock B) (hi : High B)
    (z h lf tol : ℝ) (hcut : lf ≤ conductorCut B z tol) :
  logProgressionRatio B z h lf ≤ 4 * B.a + 17 * B.b / 2 - 7 * B.p -
      12 * B.S - 7 * B.G - B.U - B.Vd - 3 * B.RM - 2 * z + h + 2 * tol := by
  obtain ⟨_, _, hx, hk, _⟩ := block_losses_nonnegative B hb
  have hx0 : B.x = x0 B - lossX B := by unfold lossX; ring
  have hk0 : B.k = k0 B - lossK B := by unfold lossK; ring
  unfold conductorCut at hcut
  rw [high_length_row B hi, bessel_deficit B hb] at hcut
  unfold logProgressionRatio logH logU1 logLe
  unfold logLe at hcut
  rw [hx0, hk0] at hcut ⊢
  unfold deltaQ Q x0 k0 lossJ cStar nu at *
  linarith [show B.j ≤ B.a + B.b - B.p from hb.j_le, hb.t_le]

theorem signed_progression (B : Block) (hb : ExactBlock B) (hi : High B)
    (z h lf tol padOmega ld1 ld2 : ℝ)
    (_hz : 0 ≤ z) (_he : 4 * z ≤ logU1 B) (_hh : h ≤ hStar)
    (_htol : 0 ≤ tol) (_hactive : -tol ≤ highLength B)
    (_hpad : 0 ≤ padOmega) (_homega : RetainedOmega B h padOmega)
    (_hsmall : SmallNonunits ld1 ld2) (_hphysical : PhysicalLength B h ld1 ld2)
    (_hlift : 2 * B.j ≤ B.t - B.S - B.G)
    (_hlf : 0 ≤ lf) (hcut : lf ≤ conductorCut B z tol) :
    logProgressionRatio B z h lf ≤ 4 * B.a + 17 * B.b / 2 - 7 * B.p -
      12 * B.S - 7 * B.G - B.U - B.Vd - 3 * B.RM - 2 * z + h + 2 * tol :=
  signed_progression_algebra B hb hi z h lf tol hcut

theorem inverse_tail_algebra (B : Block) (hb : ExactBlock B) (hi : High B)
    (z h : ℝ) (hz : 0 ≤ z) :
    inverseTailRow B z h ≤ B.a + 9 * B.b / 2 - 3 * B.p - (25 / 32) * h := by
  obtain ⟨_, _, hx, hk, hq⟩ := block_losses_nonnegative B hb
  have hx0 : B.x = x0 B - lossX B := by unfold lossX; ring
  have hk0 : B.k = k0 B - lossK B := by unfold lossK; ring
  unfold inverseTailRow logLe
  rw [high_length_row B hi, bessel_deficit B hb, hx0, hk0]
  unfold x0 k0 lossJ cStar nu s0
  linarith [show B.j ≤ B.a + B.b - B.p from hb.j_le, hb.t_le, hb.S_nonneg, hb.G_nonneg,
    hb.RM_nonneg, hb.Vd_nonneg]

theorem inverse_tail (B : Block) (hb : ExactBlock B) (hi : High B)
    (z h tol : ℝ) (hz : 0 ≤ z) (_he : 4 * z ≤ logU1 B)
    (_hh : hStar ≤ h) (_htol : 0 ≤ tol) (_hactive : -tol ≤ highLength B)
    (_hlift : 2 * B.j ≤ B.t - B.S - B.G) :
    inverseTailRow B z h ≤ B.a + 9 * B.b / 2 - 3 * B.p - (25 / 32) * h :=
  inverse_tail_algebra B hb hi z h hz

theorem far_conductor_fallback (B : Block) (_hb : ExactBlock B) (_hi : High B)
    (z h lf tol padOmega ld1 ld2 : ℝ)
    (_hz : 0 ≤ z) (_he : 4 * z ≤ logU1 B) (_hh : h ≤ hStar)
    (_htol : 0 ≤ tol) (_hactive : -tol ≤ highLength B)
    (_hpad : 0 ≤ padOmega) (_homega : RetainedOmega B h padOmega)
    (_hsmall : SmallNonunits ld1 ld2) (_hphysical : PhysicalLength B h ld1 ld2)
    (_hlift : 2 * B.j ≤ B.t - B.S - B.G)
    (_hlf : 0 ≤ lf) (hfar : conductorCut B z tol < lf) :
    conductorFallbackRow B z lf < -tol - 2 * z := by
  unfold conductorCut at hfar
  unfold conductorFallbackRow
  linarith

theorem fallback_forces_cutoff (B : Block) (z lf tol : ℝ)
    (hrow : -tol - 2 * z ≤ conductorFallbackRow B z lf) :
    lf ≤ conductorCut B z tol := by
  unfold conductorFallbackRow at hrow
  unfold conductorCut
  linarith

/-! ## Active corner witnesses on the upper edge -/

/-- The loss-free old high-length block on the upper sum edge. -/
def upperEdgeCorner (theta : ℝ) : Block where
  a := 9 / 8 - theta
  b := theta
  p := 1
  j := 1 / 8
  t := theta / 2
  S := 0
  G := 0
  Q0 := theta
  U := 0
  Vd := 0
  RM := 0
  x := 1 / 8 + theta / 2
  k := 5 * theta / 2 - 9 / 8

theorem upper_edge_exact_block (theta : ℝ) (hl : 13 / 24 ≤ theta) (hu : theta ≤ 6 / 11) :
    ExactBlock (upperEdgeCorner theta) ∧ High (upperEdgeCorner theta) := by
  constructor
  · refine
      { a_pos := ?_, b_pos := ?_, p_pos := ?_, a_gt_half_b := ?_
        ropt_pos := ?ropt_pos, ropt_le_t := ?ropt_le_t, t_le := ?_
        j_nonneg := ?_, j_le := ?_, j_lt_t := ?_
        S_nonneg := ?_, G_nonneg := ?_, Q0_nonneg := ?_
        U_nonneg := ?_, Vd_nonneg := ?_, RM_nonneg := ?_
        x_nonneg := ?_, k_nonneg := ?_, sg_le := ?_
        q0u_le := ?_, q0v_le := ?_, x_le := ?_, k_le := ?_ }
    all_goals
      simp only [upperEdgeCorner, rOpt, cStar, Q, x0, k0]
    case ropt_pos => exact lt_min (by linarith) (by linarith)
    case ropt_le_t => exact (min_le_left _ _).trans (by linarith)
    all_goals linarith
  · unfold High upperEdgeCorner
    linarith

theorem upper_edge_corner_logs (theta : ℝ) (hl : 13 / 24 ≤ theta) (hu : theta ≤ 6 / 11) :
    let B := upperEdgeCorner theta
    deltaQ B = 0 ∧ B1 B = 0 ∧
      B.t - B.S - B.G = theta / 2 ∧ 2 * B.j = 1 / 4 ∧
      logU1 B = 2 * theta - 1 ∧ depthRatio B = 5 / 4 - 2 * theta ∧
      highLength B = theta - 1 / 2 := by
  obtain ⟨hb, hi⟩ := upper_edge_exact_block theta hl hu
  dsimp only
  have hB : B1 (upperEdgeCorner theta) = 0 := by
    rw [bessel_deficit _ hb]
    dsimp [lossJ, lossX, lossK, cStar, x0, k0, upperEdgeCorner]
    ring
  refine ⟨?_, hB, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [deltaQ, Q, upperEdgeCorner]
    ring
  · simp [upperEdgeCorner]
  · norm_num [upperEdgeCorner]
  · dsimp [logU1, upperEdgeCorner]
    ring
  · dsimp [depthRatio, upperEdgeCorner]
    ring
  · rw [high_length_row _ hi, hB]
    dsimp [deltaQ, Q, upperEdgeCorner]
    ring

theorem top_vertex_lift_exponents :
    let L := upperEdgeCorner (6 / 11)
    let R := upperEdgeCorner (13 / 24)
    L.t - L.S - L.G = 24 / 88 ∧ 2 * L.j = 22 / 88 ∧
      R.t - R.S - R.G = 13 / 48 ∧ 2 * R.j = 1 / 4 := by
  norm_num [upperEdgeCorner]

theorem upper_edge_conductor_transition (theta tol : ℝ)
    (hl : 13 / 24 ≤ theta) (hu : theta ≤ 6 / 11) :
    conductorCut (upperEdgeCorner theta) 0 tol = 7 * theta - 15 / 4 + 2 * tol := by
  obtain ⟨hq, _, _, _, _, _, hr⟩ := upper_edge_corner_logs theta hl hu
  unfold conductorCut
  rw [hr, hq]
  dsimp [logLe, upperEdgeCorner]
  ring

theorem left_top_conductor_transition (tol : ℝ) :
    conductorCut (upperEdgeCorner (6 / 11)) 0 tol = 6 / 88 + 2 * tol := by
  rw [upper_edge_conductor_transition _ _ (by norm_num) (by norm_num)]
  ring

theorem weight_two_tail_exponent : s0 = 1 - 2 * nu := by
  norm_num [s0, nu]

/-! ## Endpoint padding -/

/-- The original scale constraints with a uniform additive pad on each endpoint.
The ten logarithms remain nonnegative. The minimum defining the Type I cutoff is
allowed the same endpoint pad. -/
structure PaddedBlock (B : Block) (pad : ℝ) : Prop where
  pad_nonneg : 0 ≤ pad
  a_pos : 0 < B.a
  b_pos : 0 < B.b
  p_pos : 0 < B.p
  a_gt_half_b : B.b / 2 < B.a
  ropt_pos : 0 < rOpt B + pad
  ropt_le_t : rOpt B ≤ B.t + pad
  t_le : B.t ≤ B.b / 2 + pad
  j_nonneg : 0 ≤ B.j
  j_le : B.j ≤ cStar B + pad
  j_lt_t : B.j < B.t + pad
  S_nonneg : 0 ≤ B.S
  G_nonneg : 0 ≤ B.G
  Q0_nonneg : 0 ≤ B.Q0
  U_nonneg : 0 ≤ B.U
  Vd_nonneg : 0 ≤ B.Vd
  RM_nonneg : 0 ≤ B.RM
  x_nonneg : 0 ≤ B.x
  k_nonneg : 0 ≤ B.k
  sg_le : B.S + B.G ≤ B.t + pad
  q0u_le : B.Q0 + B.U ≤ Q B + pad
  q0v_le : B.Q0 + B.Vd ≤ Q B + pad
  x_le : B.x ≤ x0 B + pad
  k_le : B.k ≤ k0 B + pad

theorem padded_negative_endpoint_clearance (B : Block) (pad : ℝ) (h : PaddedBlock B pad) :
    -pad ≤ cStar B ∧ -pad ≤ x0 B ∧ -pad ≤ k0 B ∧ -pad ≤ Q B := by
  exact ⟨by linarith [h.j_le, h.j_nonneg], by linarith [h.x_le, h.x_nonneg],
    by linarith [h.k_le, h.k_nonneg], by linarith [h.q0u_le, h.Q0_nonneg, h.U_nonneg]⟩

theorem padded_high_above_two_X1 (B : Block) (pad logTwo : ℝ)
    (hb : PaddedBlock B pad) (hi : High B)
    (hclear : 9 / 88 ≤ 3 * B.p / 2 - B.a - 3 * B.b / 2)
    (htwo : logTwo < 9 / 88 - 3 * pad) :
    B.x - B.U - B.RM + logTwo < B.Q0 := by
  unfold High at hi
  have hj := hb.j_le
  have hx := hb.x_le
  unfold cStar at hj
  unfold x0 at hx
  linarith [hb.t_le, hb.S_nonneg, hb.G_nonneg, hb.U_nonneg, hb.RM_nonneg]

/-- A finite expression using affine operations, positive parts and minima. -/
inductive RowExpr (ι : Type) where
  | coordinate (i : ι)
  | constant (v : ℝ)
  | add (x y : RowExpr ι)
  | scale (c : ℝ) (x : RowExpr ι)
  | positive (x : RowExpr ι)
  | minimum (x y : RowExpr ι)

instance rowExprAdd (ι : Type) : Add (RowExpr ι) := ⟨RowExpr.add⟩
instance rowExprSub (ι : Type) : Sub (RowExpr ι) := ⟨fun x y => .add x (.scale (-1) y)⟩
instance rowExprScale (ι : Type) : HMul ℝ (RowExpr ι) (RowExpr ι) := ⟨RowExpr.scale⟩

def RowExpr.eval {ι : Type} (v : ι → ℝ) : RowExpr ι → ℝ
  | .coordinate i => v i
  | .constant c => c
  | .add x y => x.eval v + y.eval v
  | .scale c x => c * x.eval v
  | .positive x => pp (x.eval v)
  | .minimum x y => min (x.eval v) (y.eval v)

def RowExpr.slope {ι : Type} : RowExpr ι → ℝ
  | .coordinate _ => 1
  | .constant _ => 0
  | .add x y => x.slope + y.slope
  | .scale c x => |c| * x.slope
  | .positive x => x.slope
  | .minimum x y => max x.slope y.slope

theorem row_slope_nonnegative {ι : Type} (f : RowExpr ι) : 0 ≤ f.slope := by
  induction f with
  | coordinate => norm_num [RowExpr.slope]
  | constant => rfl
  | add x y hx hy => exact add_nonneg hx hy
  | scale c x hx => exact mul_nonneg (abs_nonneg c) hx
  | positive x hx => exact hx
  | minimum x y hx _ => exact hx.trans (le_max_left _ _)

theorem row_padding_lipschitz {ι : Type} (f : RowExpr ι) (v w : ι → ℝ) (pad : ℝ)
    (hp : 0 ≤ pad) (hpad : ∀ i, |v i - w i| ≤ pad) :
    |f.eval v - f.eval w| ≤ f.slope * pad := by
  induction f with
  | coordinate i => simpa [RowExpr.eval, RowExpr.slope] using hpad i
  | constant c => simp [RowExpr.eval, RowExpr.slope]
  | add x y hx hy =>
    simp only [RowExpr.eval, RowExpr.slope]
    rw [show x.eval v + y.eval v - (x.eval w + y.eval w) =
      (x.eval v - x.eval w) + (y.eval v - y.eval w) by ring, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hx hy)
  | scale c x hx =>
    simp only [RowExpr.eval, RowExpr.slope, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg c)
  | positive x hx =>
    simp only [RowExpr.eval, RowExpr.slope, pp]
    have hr := mul_nonneg (row_slope_nonnegative x) hp
    have ⟨hl, hu⟩ := abs_le.mp hx
    apply abs_le.mpr
    constructor
    · have h : max (x.eval w) 0 ≤ max (x.eval v) 0 + x.slope * pad :=
        max_le (by linarith [le_max_left (x.eval v) 0])
          (add_nonneg (le_max_right _ _) hr)
      linarith
    · have h : max (x.eval v) 0 ≤ max (x.eval w) 0 + x.slope * pad :=
        max_le (by linarith [le_max_left (x.eval w) 0])
          (add_nonneg (le_max_right _ _) hr)
      linarith
  | minimum x y hx hy =>
    simp only [RowExpr.eval, RowExpr.slope]
    have hx' := abs_le.mp (hx.trans (mul_le_mul_of_nonneg_right (le_max_left x.slope y.slope) hp))
    have hy' := abs_le.mp (hy.trans (mul_le_mul_of_nonneg_right (le_max_right x.slope y.slope) hp))
    apply abs_le.mpr
    constructor
    · have h : min (x.eval w) (y.eval w) - max x.slope y.slope * pad ≤ min (x.eval v) (y.eval v) :=
        le_min (by linarith [hx'.1, min_le_left (x.eval w) (y.eval w)])
          (by linarith [hy'.1, min_le_right (x.eval w) (y.eval w)])
      linarith
    · have h : min (x.eval v) (y.eval v) - max x.slope y.slope * pad ≤ min (x.eval w) (y.eval w) :=
        le_min (by linarith [hx'.2, min_le_left (x.eval v) (y.eval v)])
          (by linarith [hy'.2, min_le_right (x.eval v) (y.eval v)])
      linarith

/-- Parent, block and retained-layer coordinates used by the raw exponent rows. -/
inductive RowCoordinate where
  | a | b | p | j | t | S | G | Q0 | U | Vd | RM | x | k | z | h | lf | tol | ld

def blockRowValues (B : Block) (z h lf tol ld : ℝ) : RowCoordinate → ℝ
  | .a => B.a
  | .b => B.b
  | .p => B.p
  | .j => B.j
  | .t => B.t
  | .S => B.S
  | .G => B.G
  | .Q0 => B.Q0
  | .U => B.U
  | .Vd => B.Vd
  | .RM => B.RM
  | .x => B.x
  | .k => B.k
  | .z => z
  | .h => h
  | .lf => lf
  | .tol => tol
  | .ld => ld

inductive RowGenerator where
  | typeIZero | typeIWeil | outerDiagonal | outerZero
  | diagonal | continuous | oldDensity | oldTail | lowLength | highLength
  | largeNonunit | discardedOmega | lowGcd | highGcd | signedPrimary
  | progressionRatio | signedWithProgression | inverseTail | conductorCut | conductorFallback
  | highDensityGuard | liftGuard | depthGuard | omegaGuard | smallHeckeGuard

def rowGeneratorExpr (row : RowGenerator) : RowExpr RowCoordinate :=
  let a := RowExpr.coordinate .a
  let b := RowExpr.coordinate .b
  let p := RowExpr.coordinate .p
  let j := RowExpr.coordinate .j
  let t := RowExpr.coordinate .t
  let s := RowExpr.coordinate .S
  let g := RowExpr.coordinate .G
  let q₀ := RowExpr.coordinate .Q0
  let u := RowExpr.coordinate .U
  let v := RowExpr.coordinate .Vd
  let rm := RowExpr.coordinate .RM
  let x := RowExpr.coordinate .x
  let k := RowExpr.coordinate .k
  let z := RowExpr.coordinate .z
  let h := RowExpr.coordinate .h
  let lf := RowExpr.coordinate .lf
  let tol := RowExpr.coordinate .tol
  let ld := RowExpr.coordinate .ld
  let opt := RowExpr.minimum ((1 / 3 : ℝ) * b) ((1 / 3 : ℝ) * (p - (2 : ℝ) * a + b))
  let q := (2 : ℝ) * t - (2 : ℝ) * s - g
  let rf := RowExpr.positive (j - t + s + g)
  let m := RowExpr.minimum ((2 : ℝ) * j + rf) (x + (2 : ℝ) * rf)
  let d := RowExpr.positive ((1 / 2 : ℝ) * (p - s) - q₀)
  let bs := RowExpr.positive ((2 : ℝ) * (q + b - t) - (p - s) - x - k)
  let cb := (2 : ℝ) * (t - b - (2 : ℝ) * s - g)
  let pref := cb + (2 : ℝ) * (q₀ - q) + u + v + d + (2 * nu) * bs
  let len := pref + ((4 : ℝ) * j + k + x - u - v - rm - q₀)
  let diag := pref + (k - v + m)
  let logu := x + k - u - v - rm - q₀
  let w := k - v - z
  let lift := t - s - g - (2 : ℝ) * j
  let dq := q - q₀
  let primary := len - (2 : ℝ) * z +
    ((2 : ℝ) * w - (2 : ℝ) * j - (t - s - g) + dq + (1 / 2 : ℝ) * g)
  let progression := lf + g + (h + logu - (2 : ℝ) * z) + (t - s - g) - (2 : ℝ) * w
  match row with
  | .typeIZero => (4 : ℝ) * (j - a)
  | .typeIWeil => (4 : ℝ) * (j + opt + (1 / 2 : ℝ) * a - b)
  | .outerDiagonal => (2 : ℝ) * (j - t)
  | .outerZero => (4 : ℝ) * (j - (1 / 2 : ℝ) * t - (1 / 2 : ℝ) * b)
  | .diagonal => diag
  | .continuous => cb + (2 : ℝ) * j + rf + k + RowExpr.positive (x - q) + RowExpr.positive (k - q)
  | .oldDensity => pref + ((2 : ℝ) * k + x + m - u - (2 : ℝ) * v - rm - q₀)
  | .oldTail => diag + (1 / 2 : ℝ) * logu
  | .lowLength | .highLength => len
  | .largeNonunit => len - (2 : ℝ) * z - RowExpr.minimum ld j
  | .discardedOmega => len - (2 : ℝ) * z + h
  | .lowGcd => pref + ((4 : ℝ) * j + (2 : ℝ) * g - u + (2 : ℝ) * k - (2 : ℝ) * v - q₀)
  | .highGcd => pref + ((4 : ℝ) * j + g + (2 : ℝ) * k - (2 : ℝ) * v - q₀)
  | .signedPrimary => primary
  | .progressionRatio => progression
  | .signedWithProgression => primary + progression
  | .inverseTail => len - (2 : ℝ) * z + (w - (2 : ℝ) * j - s0 * h)
  | .conductorCut => (2 : ℝ) * (len + w - (2 : ℝ) * j + (1 / 2 : ℝ) * dq + tol)
  | .conductorFallback => len - (2 : ℝ) * z + w - (2 : ℝ) * j + (1 / 2 : ℝ) * dq - (1 / 2 : ℝ) * lf
  | .highDensityGuard => q₀ - (1 / 2 : ℝ) * (p - s)
  | .liftGuard => lift
  | .depthGuard => x - k + v - u - rm + h - ld
  | .omegaGuard => RowExpr.positive len + tol + h
  | .smallHeckeGuard => logu - (4 : ℝ) * z

def rowGeneratorValue (row : RowGenerator) (B : Block) (z h lf tol ld : ℝ) : ℝ :=
  match row with
  | .typeIZero => 4 * (B.j - B.a)
  | .typeIWeil => 4 * (B.j + rOpt B + B.a / 2 - B.b)
  | .outerDiagonal => 2 * (B.j - B.t)
  | .outerZero => 4 * (B.j - B.t / 2 - B.b / 2)
  | .diagonal => diagonalRow B
  | .continuous => continuousRow B
  | .oldDensity => oldDensity B
  | .oldTail => oldTail B
  | .lowLength => lowLength B
  | .highLength => highLength B
  | .largeNonunit => highLength B - 2 * z - min ld B.j
  | .discardedOmega => highLength B - 2 * z + h
  | .lowGcd => lowGcd B
  | .highGcd => highGcd B
  | .signedPrimary => rawSignedPrimary B z
  | .progressionRatio => logProgressionRatio B z h lf
  | .signedWithProgression => rawSignedPrimary B z + logProgressionRatio B z h lf
  | .inverseTail => inverseTailRow B z h
  | .conductorCut => conductorCut B z tol
  | .conductorFallback => conductorFallbackRow B z lf
  | .highDensityGuard => B.Q0 - (B.p - B.S) / 2
  | .liftGuard => B.t - B.S - B.G - 2 * B.j
  | .depthGuard => depthRatio B + h - ld
  | .omegaGuard => pp (highLength B) + tol + h
  | .smallHeckeGuard => logU1 B - 4 * z

private theorem row_eval_add {ι : Type} (v : ι → ℝ) (x y : RowExpr ι) :
    (x + y).eval v = x.eval v + y.eval v := rfl

private theorem row_eval_sub {ι : Type} (v : ι → ℝ) (x y : RowExpr ι) :
    (x - y).eval v = x.eval v - y.eval v := by
  change x.eval v + (-1) * y.eval v = _
  ring

private theorem row_eval_scale {ι : Type} (v : ι → ℝ) (c : ℝ) (x : RowExpr ι) :
    (c * x).eval v = c * x.eval v := rfl
private theorem coefficient_half (x : ℝ) : (1 / 2 : ℝ) * x = x / 2 := by ring
private theorem coefficient_third (x : ℝ) : (1 / 3 : ℝ) * x = x / 3 := by ring

theorem row_generator_eval (row : RowGenerator) (B : Block) (z h lf tol ld : ℝ) :
    (rowGeneratorExpr row).eval (blockRowValues B z h lf tol ld) =
      rowGeneratorValue row B z h lf tol ld := by
  cases row <;> simp only [rowGeneratorExpr, rowGeneratorValue, blockRowValues,
    row_eval_add, row_eval_sub, row_eval_scale, RowExpr.eval, coefficient_half, coefficient_third,
    diagonalRow, continuousRow, oldDensity, oldTail, lowLength, highLength, lowGcd, highGcd,
    rawSignedPrimary, logProgressionRatio, inverseTailRow, conductorCut, conductorFallbackRow,
    rowPrefix, commonPrefix, D1, B1, m2, Rf, Q, logU1, logLe, logH, depthRatio, deltaQ, rOpt]

theorem raw_row_padding (row : RowGenerator) (B C : Block) (z h lf tol ld pad : ℝ)
    (hp : 0 ≤ pad)
    (hdist : ∀ i, |blockRowValues B z h lf tol ld i - blockRowValues C z h lf tol ld i| ≤ pad) :
    |rowGeneratorValue row B z h lf tol ld - rowGeneratorValue row C z h lf tol ld| ≤
      (rowGeneratorExpr row).slope * pad := by
  simpa only [row_generator_eval] using
    row_padding_lipschitz (rowGeneratorExpr row) (blockRowValues B z h lf tol ld)
      (blockRowValues C z h lf tol ld) pad hp hdist

/-! ## Exact representatives for padded endpoints -/

/-- Expand the available endpoints to realize the block with exact inequalities.
The density split is preserved by translating the singleton level on the high side. -/
def exactRepresentative (B : Block) (pad : ℝ) : Block :=
  { B with
    a := B.a + 7 * pad
    b := B.b + 12 * pad
    p := B.p + 6 * pad
    t := B.t + 5 * pad
    Q0 := B.Q0 + if (B.p - B.S) / 2 < B.Q0 then 4 * pad else 0 }

private theorem exact_representative_level (B : Block) (pad : ℝ) (hpad : 0 ≤ pad) :
    B.Q0 ≤ (exactRepresentative B pad).Q0 ∧
      (exactRepresentative B pad).Q0 ≤ B.Q0 + 4 * pad := by
  unfold exactRepresentative
  split_ifs <;> constructor <;> linarith

theorem exact_representative_density (B : Block) (pad : ℝ) (hpad : 0 ≤ pad) :
    (High (exactRepresentative B pad) ↔ High B) ∧
      (Low (exactRepresentative B pad) ↔ Low B) := by
  constructor
  · unfold High exactRepresentative
    split_ifs <;> constructor <;> intro h <;> linarith
  · unfold Low exactRepresentative
    split_ifs <;> constructor <;> intro h <;> linarith

theorem exact_representative_margins (B : Block) (pad : ℝ) :
    cStar (exactRepresentative B pad) = cStar B + 13 * pad ∧
      x0 (exactRepresentative B pad) = x0 B + 5 * pad ∧
      k0 (exactRepresentative B pad) = k0 B + 10 * pad ∧
      Q (exactRepresentative B pad) = Q B + 10 * pad := by
  dsimp [cStar, x0, k0, Q, exactRepresentative]
  exact ⟨by ring, by ring, by ring, by ring⟩

private theorem exact_representative_cutoff (B : Block) (pad : ℝ) (hpad : 0 ≤ pad) :
    rOpt B + 4 * pad / 3 ≤ rOpt (exactRepresentative B pad) ∧
      rOpt (exactRepresentative B pad) ≤ rOpt B + 4 * pad := by
  let rB := B.b / 3
  let rA := (B.p - 2 * B.a + B.b) / 3
  have hr : rOpt B = min rB rA := rfl
  have hr' : rOpt (exactRepresentative B pad) = min (rB + 4 * pad) (rA + 4 * pad / 3) := by
    unfold rOpt exactRepresentative rB rA
    congr 1 <;> ring
  rw [hr, hr']
  refine ⟨le_min ?_ ?_, ?_⟩
  · linarith [min_le_left rB rA]
  · linarith [min_le_right rB rA]
  · rcases le_total rB rA with h | h
    · rw [min_eq_left h]
      exact min_le_left _ _
    · rw [min_eq_right h]
      linarith [min_le_right (rB + 4 * pad) (rA + 4 * pad / 3)]

theorem exact_representative_block (B : Block) (pad : ℝ) (hb : PaddedBlock B pad) :
    ExactBlock (exactRepresentative B pad) := by
  obtain ⟨hc, hx, hk, hq⟩ := exact_representative_margins B pad
  obtain ⟨hqlo, hqhi⟩ := exact_representative_level B pad hb.pad_nonneg
  obtain ⟨hrlo, hrhi⟩ := exact_representative_cutoff B pad hb.pad_nonneg
  refine
    { a_pos := ?_, b_pos := ?_, p_pos := ?_, a_gt_half_b := ?_
      ropt_pos := ?_, ropt_le_t := ?_, t_le := ?_
      j_nonneg := hb.j_nonneg, j_le := ?_, j_lt_t := ?_
      S_nonneg := hb.S_nonneg, G_nonneg := hb.G_nonneg, Q0_nonneg := ?_
      U_nonneg := hb.U_nonneg, Vd_nonneg := hb.Vd_nonneg, RM_nonneg := hb.RM_nonneg
      x_nonneg := hb.x_nonneg, k_nonneg := hb.k_nonneg, sg_le := ?_
      q0u_le := ?_, q0v_le := ?_, x_le := ?_, k_le := ?_ }
  · dsimp [exactRepresentative]; linarith [hb.a_pos, hb.pad_nonneg]
  · dsimp [exactRepresentative]; linarith [hb.b_pos, hb.pad_nonneg]
  · dsimp [exactRepresentative]; linarith [hb.p_pos, hb.pad_nonneg]
  · dsimp [exactRepresentative]; linarith [hb.a_gt_half_b, hb.pad_nonneg]
  · linarith [hb.ropt_pos, hb.pad_nonneg]
  · change rOpt (exactRepresentative B pad) ≤ B.t + 5 * pad
    linarith [hb.ropt_le_t]
  · dsimp [exactRepresentative]; linarith [hb.t_le]
  · rw [hc]
    exact hb.j_le.trans (by linarith [hb.pad_nonneg])
  · change B.j < B.t + 5 * pad
    exact hb.j_lt_t.trans_le (by linarith [hb.pad_nonneg])
  · exact hb.Q0_nonneg.trans hqlo
  · change B.S + B.G ≤ B.t + 5 * pad
    linarith [hb.sg_le, hb.pad_nonneg]
  · change (exactRepresentative B pad).Q0 + B.U ≤ Q (exactRepresentative B pad)
    linarith [hb.q0u_le, hb.pad_nonneg]
  · change (exactRepresentative B pad).Q0 + B.Vd ≤ Q (exactRepresentative B pad)
    linarith [hb.q0v_le, hb.pad_nonneg]
  · rw [hx]
    exact hb.x_le.trans (by linarith [hb.pad_nonneg])
  · rw [hk]
    exact hb.k_le.trans (by linarith [hb.pad_nonneg])

theorem exact_representative_distance (B : Block) (z h lf tol ld pad : ℝ) (hpad : 0 ≤ pad) :
    ∀ i, |blockRowValues B z h lf tol ld i -
      blockRowValues (exactRepresentative B pad) z h lf tol ld i| ≤ 12 * pad := by
  intro i
  obtain ⟨hlo, hhi⟩ := exact_representative_level B pad hpad
  cases i <;> simp only [blockRowValues] <;> apply abs_le.mpr <;> constructor
  all_goals
    first
    | linarith only [hlo, hhi, hpad]
    | dsimp [exactRepresentative]
      linarith only [hpad]

theorem exact_representative_row_padding (row : RowGenerator) (B : Block)
    (z h lf tol ld pad : ℝ) (hpad : 0 ≤ pad) :
    |rowGeneratorValue row B z h lf tol ld -
      rowGeneratorValue row (exactRepresentative B pad) z h lf tol ld| ≤
        (rowGeneratorExpr row).slope * (12 * pad) :=
  raw_row_padding row B (exactRepresentative B pad) z h lf tol ld (12 * pad)
    (by linarith) (exact_representative_distance B z h lf tol ld pad hpad)

theorem exact_representative_active (B : Block) (tol pad : ℝ) (hpad : 0 ≤ pad)
    (hactive : -tol ≤ highLength B) :
    -(tol + (rowGeneratorExpr .highLength).slope * (12 * pad)) ≤
      highLength (exactRepresentative B pad) := by
  have hclose := exact_representative_row_padding .highLength B 0 0 0 tol 0 pad hpad
  change |highLength B - highLength (exactRepresentative B pad)| ≤ _ at hclose
  linarith [(abs_le.mp hclose).2]

theorem exact_representative_lift (B : Block) (pad : ℝ) (hpad : 0 ≤ pad)
    (hlift : 2 * B.j ≤ B.t - B.S - B.G) :
    let C := exactRepresentative B pad
    2 * C.j ≤ C.t - C.S - C.G := by
  dsimp [exactRepresentative]
  linarith

private theorem exact_representative_deltaQ_high (B : Block) (pad : ℝ) (hi : High B) :
    deltaQ (exactRepresentative B pad) = deltaQ B + 6 * pad := by
  have hq := (exact_representative_margins B pad).2.2.2
  unfold deltaQ
  rw [hq]
  change Q B + 10 * pad - (B.Q0 + if (B.p - B.S) / 2 < B.Q0 then 4 * pad else 0) =
    Q B - B.Q0 + 6 * pad
  rw [ite_eq_left (show (B.p - B.S) / 2 < B.Q0 from hi)]
  ring

theorem exact_representative_high_length (B : Block) (pad : ℝ) (hpad : 0 ≤ pad) (hi : High B) :
    highLength B - 30 * pad ≤ highLength (exactRepresentative B pad) ∧
      highLength (exactRepresentative B pad) ≤ highLength B := by
  have hi' := (exact_representative_density B pad hpad).1.mpr hi
  have hq := exact_representative_deltaQ_high B pad hi
  let arg := 2 * (Q B + B.b - B.t) - (B.p - B.S) - B.x - B.k
  have hb : B1 B = pp arg := rfl
  have hb' : B1 (exactRepresentative B pad) = pp (arg + 28 * pad) := by
    unfold B1 exactRepresentative arg Q
    congr 1
    ring
  have hlo := pp_mono (show arg ≤ arg + 28 * pad by linarith)
  have hhi := pp_add_nonneg_bound arg (28 * pad) (by linarith)
  rw [high_length_row B hi, high_length_row _ hi', hb, hb', hq]
  dsimp [exactRepresentative, nu]
  constructor <;> linarith

theorem exact_representative_conductor_near (B : Block) (z lf tol pad : ℝ)
    (hpad : 0 ≤ pad) (hi : High B) (hcut : lf ≤ conductorCut B z tol) :
    lf ≤ conductorCut (exactRepresentative B pad) z (tol + 30 * pad) := by
  have hr := (exact_representative_high_length B pad hpad hi).1
  have hq := exact_representative_deltaQ_high B pad hi
  unfold conductorCut at hcut ⊢
  rw [hq]
  have hle : logLe (exactRepresentative B pad) z = logLe B z := rfl
  rw [hle]
  change lf ≤ 2 * (highLength (exactRepresentative B pad) + logLe B z - 2 * B.j +
    (deltaQ B + 6 * pad) / 2 + (tol + 30 * pad))
  linarith

theorem exact_representative_retained_omega (B : Block) (h padOmega pad : ℝ)
    (hpad : 0 ≤ pad) (hi : High B) (homega : RetainedOmega B h padOmega) :
    RetainedOmega (exactRepresentative B pad) h (padOmega + 30 * pad) := by
  have hr := (exact_representative_high_length B pad hpad hi).1
  have hmono := pp_mono (show highLength B ≤ highLength (exactRepresentative B pad) + 30 * pad by
    linarith)
  have hadd := pp_add_nonneg_bound (highLength (exactRepresentative B pad)) (30 * pad) (by linarith)
  unfold RetainedOmega at *
  linarith

/-! ## Prime-local exponents and the finite residue graph (Appendix A.2) -/

/-- Radius exponent of the second residue class on the side of a prime dividing
one of the coprime factors. All differences of valuations are taken in `ℝ`. -/
def localDegreeRadius (a s d : ℕ) : ℝ := pp ((s : ℝ) + (d : ℝ) - (a : ℝ))

theorem local_degree_identity (a s d : ℕ) :
    let r := localDegreeRadius a s d
    r - pp ((d : ℝ) - (a : ℝ)) - min (a : ℝ) (d : ℝ) = r - (d : ℝ) ∧
      0 ≤ r - pp ((d : ℝ) - (a : ℝ)) := by
  dsimp only
  constructor
  · by_cases h : (d : ℝ) ≤ (a : ℝ)
    · rw [pp, max_eq_right (sub_nonpos.mpr h), min_eq_right h]
      ring
    · rw [pp, max_eq_left (sub_nonneg.mpr (le_of_not_ge h)),
        min_eq_left (le_of_not_ge h)]
      ring
  · apply sub_nonneg.mpr
    apply max_le_max_right
    have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
    linarith

/-- The two-fibre exponent (A), obtained after dividing out the eligibility
divisors from the weighted degree bounds. -/
def localEdgeExponent (a s D₁ D₂ : ℕ) : ℝ :=
  (localDegreeRadius a s D₁ - (D₁ : ℝ) + localDegreeRadius a s D₂ - (D₂ : ℝ)) / 2

theorem local_edge_exponent (a s D₁ D₂ : ℕ) :
    localEdgeExponent a s D₁ D₂ =
      ((localDegreeRadius a s D₁ - pp ((D₁ : ℝ) - (a : ℝ)) - min (a : ℝ) (D₁ : ℝ)) +
       (localDegreeRadius a s D₂ - pp ((D₂ : ℝ) - (a : ℝ)) - min (a : ℝ) (D₂ : ℝ))) / 2 := by
  rw [(local_degree_identity a s D₁).1, (local_degree_identity a s D₂).1]
  unfold localEdgeExponent
  ring

/-- Cauchy–Schwarz on the finite edge set, regrouped by its two endpoint maps.
Each degree is the cardinality of the appropriate fibre of the edge set. -/
theorem weighted_edges_cauchy {V W : Type*} [DecidableEq V] [DecidableEq W]
    (left : Finset V) (right : Finset W) (edges : Finset (V × W))
    (hleft : ∀ e ∈ edges, e.1 ∈ left) (hright : ∀ e ∈ edges, e.2 ∈ right)
    (n₁ : V → ℝ) (n₂ : W → ℝ) (hn₁ : ∀ v, 0 ≤ n₁ v) (hn₂ : ∀ w, 0 ≤ n₂ w) :
    (∑ e ∈ edges, √(n₁ e.1 * n₂ e.2)) ≤
      √(∑ v ∈ left, ((edges.filter fun e => e.1 = v).card : ℝ) * n₁ v) *
      √(∑ w ∈ right, ((edges.filter fun e => e.2 = w).card : ℝ) * n₂ w) := by
  have hl :
      (∑ v ∈ left, ((edges.filter fun e => e.1 = v).card : ℝ) * n₁ v) =
        ∑ e ∈ edges, n₁ e.1 := by
    rw [← Finset.sum_fiberwise_of_maps_to hleft (fun e => n₁ e.1)]
    apply Finset.sum_congr rfl
    intro v _
    trans ∑ e ∈ edges.filter (fun e => e.1 = v), n₁ v
    · rw [Finset.sum_const, nsmul_eq_mul]
    · apply Finset.sum_congr rfl
      intro e he
      rw [(Finset.mem_filter.mp he).2]
  have hr :
      (∑ w ∈ right, ((edges.filter fun e => e.2 = w).card : ℝ) * n₂ w) =
        ∑ e ∈ edges, n₂ e.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to hright (fun e => n₂ e.2)]
    apply Finset.sum_congr rfl
    intro w _
    trans ∑ e ∈ edges.filter (fun e => e.2 = w), n₂ w
    · rw [Finset.sum_const, nsmul_eq_mul]
    · apply Finset.sum_congr rfl
      intro e he
      rw [(Finset.mem_filter.mp he).2]
  rw [hl, hr]
  simpa only [Real.sqrt_mul (hn₁ _)] using
    (Real.sum_sqrt_mul_sqrt_le edges
      (f := fun e => n₁ e.1) (g := fun e => n₂ e.2) (fun e => hn₁ e.1) (fun e => hn₂ e.2))

/-- The eligible integers in the full signed support. Any extra support or class
restrictions only decrease the count. -/
def eligibleMultiples (M d : ℕ) : Finset ℤ :=
  (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter fun h => h ≠ 0 ∧ (d : ℤ) ∣ h

/-- Excluding the origin gives the signed bound `2 * (M / d)` with no additive
rounding term. -/
theorem eligible_multiples_count (M d : ℕ) (hd : 0 < d) :
    (eligibleMultiples M d).card ≤ 2 * (M / d) := by
  let target := (Finset.Icc (-(↑(M / d) : ℤ)) (↑(M / d) : ℤ)).erase 0
  have habs (h : ℤ) (hh : h ∈ eligibleMultiples M d) : (h / (d : ℤ)).natAbs ≤ M / d := by
    obtain ⟨hI, _, hdiv⟩ := Finset.mem_filter.mp hh
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
    have hM : h.natAbs ≤ M := by omega
    have hmul := Int.ediv_mul_cancel hdiv
    apply (Nat.le_div_iff_mul_le hd).mpr
    calc
      (h / (d : ℤ)).natAbs * d = ((h / (d : ℤ)) * (d : ℤ)).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      _ = h.natAbs := by rw [hmul]
      _ ≤ M := hM
  have hmap : Set.MapsTo (fun h : ℤ => h / (d : ℤ)) (eligibleMultiples M d) target := by
    intro h hh
    have h' : h ∈ eligibleMultiples M d := hh
    obtain ⟨_, hn, hdiv⟩ := Finset.mem_filter.mp h'
    have hmul := Int.ediv_mul_cancel hdiv
    have hn' : h / (d : ℤ) ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hmul
      exact hn hmul.symm
    have hb := habs h hh
    change h / (d : ℤ) ∈ target
    exact Finset.mem_erase.mpr ⟨hn', Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hinj : Set.InjOn (fun h : ℤ => h / (d : ℤ)) (eligibleMultiples M d) := by
    intro h hh k hk heq
    have hh' : h ∈ eligibleMultiples M d := hh
    have hk' : k ∈ eligibleMultiples M d := hk
    have hmul := Int.ediv_mul_cancel (Finset.mem_filter.mp hh').2.2
    have kmul := Int.ediv_mul_cancel (Finset.mem_filter.mp hk').2.2
    exact hmul.symm.trans ((congrArg (fun x : ℤ => x * (d : ℤ)) heq).trans kmul)
  have hcard := Finset.card_le_card_of_injOn _ hmap hinj
  have hd' : (0 : ℤ) ≤ (↑(M / d) : ℤ) := Int.natCast_nonneg _
  have hzero : (0 : ℤ) ∈ Finset.Icc (-(↑(M / d) : ℤ)) (↑(M / d) : ℤ) :=
    Finset.mem_Icc.mpr ⟨neg_nonpos.mpr hd', hd'⟩
  rwa [show target.card = 2 * (M / d) by
    rw [Finset.card_erase_of_mem hzero, Int.card_Icc]
    omega] at hcard

theorem eligible_multiples_empty (M d : ℕ) (hd : M < d) :
    eligibleMultiples M d = ∅ := by
  apply Finset.card_eq_zero.mp
  have hc := eligible_multiples_count M d (by omega)
  rw [Nat.div_eq_of_lt hd, mul_zero] at hc
  exact Nat.eq_zero_of_le_zero hc

/-- Counting actual class populations over supported nonzero multiples, even
when some eligible classes are empty. -/
theorem eligible_class_population {V : Type*} [DecidableEq V]
    (M d : ℕ) (hd : 0 < d) (support : Finset ℤ) (vertices : Finset V)
    (toClass : ℤ → V) (hsupported : support ⊆ eligibleMultiples M d)
    (hclass : ∀ h ∈ support, toClass h ∈ vertices) :
    (∑ v ∈ vertices, (support.filter fun h => toClass h = v).card) ≤ 2 * (M / d) := by
  calc
    _ = support.card := by
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
        (Finset.sum_fiberwise_of_maps_to hclass fun _ => (1 : ℕ))
    _ ≤ (eligibleMultiples M d).card := Finset.card_le_card hsupported
    _ ≤ _ := eligible_multiples_count M d hd

/-- Reducing a fibre product equality modulo a common divisor of the conductor
and `α`, then removing the signs and the unit `β`, leaves the product of the
two first coordinates. The roles reverse on the other coprime factor. -/
theorem fibre_product_congruence
    (α β f m D₁ D₂ σ₁ σ₂ z₁ z₂ z₁' z₂' h₁ h₂ h₁' h₂' q₁ q₂ q₁' q₂' : ℤ)
    (hm : 0 < m) (hmf : m ∣ f) (hmα : m ∣ α) (hβ : Int.gcd m β = 1)
    (hs₁ : σ₁ * σ₁ = 1) (hs₂ : σ₂ * σ₂ = 1)
    (hfibre₁ : D₁ * z₁ = σ₁ * (β * h₁ - α * q₁))
    (hfibre₂ : D₂ * z₂ = σ₂ * (β * h₂ - α * q₂))
    (hfibre₁' : D₁ * z₁' = σ₁ * (β * h₁' - α * q₁'))
    (hfibre₂' : D₂ * z₂' = σ₂ * (β * h₂' - α * q₂'))
    (hproduct : z₁ * z₂ ≡ z₁' * z₂' [ZMOD f]) :
    h₁ * h₂ ≡ h₁' * h₂' [ZMOD m] := by
  have hreduce (D z σ h q : ℤ) (hσ : σ * σ = 1)
      (hline : D * z = σ * (β * h - α * q)) :
      σ * (D * z) ≡ β * h [ZMOD m] := by
    have hzero : α * q ≡ 0 [ZMOD m] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hmα q)
    rw [hline, ← mul_assoc, hσ, one_mul]
    simpa using (Int.ModEq.refl (β * h)).sub hzero
  have hfactor :
      (σ₁ * (D₁ * z₁)) * (σ₂ * (D₂ * z₂)) ≡
        (σ₁ * (D₁ * z₁')) * (σ₂ * (D₂ * z₂')) [ZMOD m] := by
    convert (hproduct.of_dvd hmf).mul_left ((σ₁ * D₁) * (σ₂ * D₂)) using 1 <;> ring
  have hfirst := (hreduce D₁ z₁ σ₁ h₁ q₁ hs₁ hfibre₁).mul
    (hreduce D₂ z₂ σ₂ h₂ q₂ hs₂ hfibre₂)
  have hsecond := (hreduce D₁ z₁' σ₁ h₁' q₁' hs₁ hfibre₁').mul
    (hreduce D₂ z₂' σ₂ h₂' q₂' hs₂ hfibre₂')
  have hsquare : β * (β * (h₁ * h₂)) ≡ β * (β * (h₁' * h₂')) [ZMOD m] := by
    convert hfirst.symm.trans (hfactor.trans hsecond) using 1 <;> ring
  have hcancel {x y : ℤ} (h : β * x ≡ β * y [ZMOD m]) : x ≡ y [ZMOD m] := by
    simpa only [hβ, Nat.cast_one, Int.ediv_one] using Int.ModEq.cancel_left_div_gcd hm h
  exact hcancel (hcancel hsquare)

/-- The exponent from (A), the square root of the collision factor, and
`1 / √f`, measured relative to `1 / √(αβ)`. -/
def localCollisionExponent (a s D₁ D₂ : ℕ) : ℝ :=
  localEdgeExponent a s D₁ D₂ + ((a : ℝ) - min (s : ℝ) (a : ℝ)) / 2 -
    (s : ℝ) / 2 + (a : ℝ) / 2

private theorem local_radius_sub (a s d : ℕ) :
    localDegreeRadius a s d - (d : ℝ) = -min ((a : ℝ) - (s : ℝ)) (d : ℝ) := by
  unfold localDegreeRadius pp
  by_cases h : (d : ℝ) ≤ (a : ℝ) - (s : ℝ)
  · rw [max_eq_right (by linarith), min_eq_right h]
    ring
  · have h' := lt_of_not_ge h
    rw [max_eq_left (by linarith), min_eq_left h'.le]
    ring

theorem local_collision_exponent (a s D₁ D₂ : ℕ) :
    (a ≤ s → localCollisionExponent a s D₁ D₂ = ((s : ℝ) - (a : ℝ)) / 2) ∧
    (s < a → localCollisionExponent a s D₁ D₂ =
        (a : ℝ) - (s : ℝ) -
          (min ((a : ℝ) - (s : ℝ)) (D₁ : ℝ) + min ((a : ℝ) - (s : ℝ)) (D₂ : ℝ)) / 2 ∧
      localCollisionExponent a s D₁ D₂ ≤ (a : ℝ) - (s : ℝ)) := by
  constructor
  · intro hs
    have hs' : (a : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have h₁ : 0 ≤ (s : ℝ) + (D₁ : ℝ) - (a : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) D₁]
    have h₂ : 0 ≤ (s : ℝ) + (D₂ : ℝ) - (a : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) D₂]
    unfold localCollisionExponent localEdgeExponent localDegreeRadius pp
    rw [min_eq_right hs', max_eq_left h₁, max_eq_left h₂]
    ring
  · intro hs
    have hs' : (s : ℝ) ≤ (a : ℝ) := by exact_mod_cast hs.le
    have hrow : localCollisionExponent a s D₁ D₂ =
        (a : ℝ) - (s : ℝ) -
          (min ((a : ℝ) - (s : ℝ)) (D₁ : ℝ) + min ((a : ℝ) - (s : ℝ)) (D₂ : ℝ)) / 2 := by
      unfold localCollisionExponent localEdgeExponent
      rw [min_eq_left hs']
      linarith [local_radius_sub a s D₁, local_radius_sub a s D₂]
    refine ⟨hrow, ?_⟩
    rw [hrow]
    have h₁ := le_min (sub_nonneg.mpr hs') (Nat.cast_nonneg (α := ℝ) D₁)
    have h₂ := le_min (sub_nonneg.mpr hs') (Nat.cast_nonneg (α := ℝ) D₂)
    linarith

/-- Signed local excess of the modulus over the relevant coprime factor. -/
def localXi (a cp : ℕ) : ℝ := (cp : ℝ) - (a : ℝ)

/-- Local exponent of `F = c/f`. -/
def localConductorExponent (s cp : ℕ) : ℝ := (cp : ℝ) - (s : ℝ)

/-- The normalized local primary exponent after multiplication by
`d₁d₂ / F²`. -/
def localPrimaryExponent (a s D₁ D₂ cp v₁ v₂ : ℕ) : ℝ :=
  localCollisionExponent a s D₁ D₂ + (v₁ : ℝ) + (v₂ : ℝ) -
    2 * localConductorExponent s cp

theorem local_primary_empty_branch (a s cp : ℕ) (hsc : s ≤ cp) :
    ¬ (a ≤ s ∧ localXi a cp < 0) := by
  rintro ⟨has, hneg⟩
  have hac : (a : ℝ) ≤ (cp : ℝ) := by exact_mod_cast has.trans hsc
  exact (not_lt_of_ge (sub_nonneg.mpr hac)) hneg

private theorem valuation_min_loss_mono (z : ℝ) {u v : ℝ} (h : u ≤ v) :
    u - min z u / 2 ≤ v - min z v / 2 := by
  by_cases hv : v ≤ z
  · rw [min_eq_right (h.trans hv), min_eq_right hv]
    linarith
  · have hz : z ≤ v := le_of_not_ge hv
    by_cases hu : u ≤ z
    · rw [min_eq_right hu, min_eq_left hz]
      linarith
    · rw [min_eq_left (le_of_not_ge hu), min_eq_left hz]
      linarith

theorem local_primary_E (a s D₁ D₂ cp v₁ v₂ : ℕ) (hsc : s ≤ cp)
    (hv₁ : (v₁ : ℝ) ≤ localConductorExponent s cp)
    (hv₂ : (v₂ : ℝ) ≤ localConductorExponent s cp) (hD₁ : v₁ ≤ D₁) (hD₂ : v₂ ≤ D₂) :
    localPrimaryExponent a s D₁ D₂ cp v₁ v₂ ≤
      pp (localXi a cp) / 2 + pp (-localXi a cp) := by
  have hsc' : (s : ℝ) ≤ (cp : ℝ) := by exact_mod_cast hsc
  rcases le_or_gt a s with has | hsa
  · have hxi : 0 ≤ localXi a cp :=
      le_of_not_gt fun h => local_primary_empty_branch a s cp hsc ⟨has, h⟩
    unfold localPrimaryExponent
    rw [(local_collision_exponent a s D₁ D₂).1 has, pp, max_eq_left hxi,
      pp, max_eq_right (neg_nonpos.mpr hxi)]
    unfold localXi
    linarith
  · let z : ℝ := (a : ℝ) - (s : ℝ)
    let F := localConductorExponent s cp
    have hD₁' : (v₁ : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD₁
    have hD₂' : (v₂ : ℝ) ≤ (D₂ : ℝ) := by exact_mod_cast hD₂
    have hmin₁ := min_le_min_left z hD₁'
    have hmin₂ := min_le_min_left z hD₂'
    have hloss₁ := valuation_min_loss_mono z hv₁
    have hloss₂ := valuation_min_loss_mono z hv₂
    have hmain : localPrimaryExponent a s D₁ D₂ cp v₁ v₂ ≤ z - min z F := by
      unfold localPrimaryExponent
      rw [((local_collision_exponent a s D₁ D₂).2 hsa).1]
      linarith [show z = (a : ℝ) - (s : ℝ) from rfl, show F = localConductorExponent s cp from rfl]
    rcases le_or_gt a cp with hac | hca
    · have hac' : (a : ℝ) ≤ (cp : ℝ) := by exact_mod_cast hac
      have hxi : 0 ≤ localXi a cp := sub_nonneg.mpr hac'
      have hzF : z ≤ F := by dsimp [z, F, localConductorExponent]; linarith
      rw [min_eq_left hzF] at hmain
      rw [pp, max_eq_left hxi, pp, max_eq_right (neg_nonpos.mpr hxi)]
      linarith
    · have hca' : (cp : ℝ) ≤ (a : ℝ) := by exact_mod_cast hca.le
      have hxi : localXi a cp ≤ 0 := sub_nonpos.mpr hca'
      have hFz : F ≤ z := by dsimp [z, F, localConductorExponent]; linarith
      rw [min_eq_right hFz] at hmain
      rw [pp, max_eq_right hxi, pp, max_eq_left (neg_nonneg.mpr hxi)]
      dsimp [z, F, localConductorExponent, localXi] at *
      linarith

theorem local_progression_loss (a s D₁ D₂ cp : ℕ) (hsc : s ≤ cp) :
    localCollisionExponent a s D₁ D₂ ≤
      pp (localXi a cp) / 2 + pp (-localXi a cp) + localConductorExponent s cp := by
  have hsc' : (s : ℝ) ≤ (cp : ℝ) := by exact_mod_cast hsc
  have hpos : 0 ≤ pp (localXi a cp) := le_max_right _ _
  have hneg : -localXi a cp ≤ pp (-localXi a cp) := le_max_left _ _
  rcases le_or_gt a s with has | hsa
  · have has' : (a : ℝ) ≤ (s : ℝ) := by exact_mod_cast has
    have hxi : 0 ≤ localXi a cp := by unfold localXi; linarith
    rw [(local_collision_exponent a s D₁ D₂).1 has, pp, max_eq_left hxi,
      pp, max_eq_right (neg_nonpos.mpr hxi)]
    unfold localXi localConductorExponent
    linarith
  · have hbound := ((local_collision_exponent a s D₁ D₂).2 hsa).2
    unfold localXi at hneg hpos ⊢
    unfold localConductorExponent
    linarith

theorem local_primary_off_support (s cp v₁ v₂ : ℕ)
    (hv₁ : (v₁ : ℝ) ≤ localConductorExponent s cp)
    (hv₂ : (v₂ : ℝ) ≤ localConductorExponent s cp) :
    (v₁ : ℝ) + (v₂ : ℝ) - 2 * localConductorExponent s cp ≤ 0 := by
  linarith

/-- The two powers bounding the summands in the local gcd estimate, after
majorizing the totient by the full prime power. The split uses signed integers. -/
theorem local_low_gcd_exponent (a b i : ℕ) (hi : i ≤ a) :
    let e := (i : ℤ) - 2 * min (a : ℤ) ((b : ℤ) + (i : ℤ))
    (b + i ≤ a → e = -(2 * (b : ℤ)) - (i : ℤ)) ∧
    (a ≤ b + i → e = (i : ℤ) - 2 * (a : ℤ)) ∧
    e ≤ -min (a : ℤ) (b : ℤ) := by
  dsimp only
  have hi' : (i : ℤ) ≤ (a : ℤ) := by exact_mod_cast hi
  have hlo (h : b + i ≤ a) : (b : ℤ) + (i : ℤ) ≤ (a : ℤ) := by exact_mod_cast h
  have hhi (h : a ≤ b + i) : (a : ℤ) ≤ (b : ℤ) + (i : ℤ) := by exact_mod_cast h
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · rw [min_eq_right (hlo h)]
    ring
  · rw [min_eq_left (hhi h)]
  · rcases le_total (b + i) a with hlo' | hhi'
    · rw [min_eq_right (hlo hlo')]
      have hm := min_le_right (a : ℤ) (b : ℤ)
      omega
    · rw [min_eq_left (hhi hhi')]
      have hm := min_le_left (a : ℤ) (b : ℤ)
      omega

/-- Rational normalization in (D). The two totient ratios remain explicit
multipliers here. -/
theorem normalization_D (L c d₁ d₂ b₁ b₂ f liftRatio densityRatio : ℚ)
    (hL : L ≠ 0) (hc : c ≠ 0) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hf : f ≠ 0) :
    let Y₁ := c / (L * d₁)
    let Y₂ := c / (L * d₂)
    L ^ 2 / c * liftRatio * densityRatio * (Y₁ * Y₂ / (b₁ * b₂ * f)) =
      (liftRatio * densityRatio / (d₁ * d₂ * f / c)) / (b₁ * b₂) := by
  dsimp only
  by_cases hb₁ : b₁ = 0
  · simp [hb₁]
  by_cases hb₂ : b₂ = 0
  · simp [hb₂]
  field_simp

/-- In (D) the product of the two totient ratios supplies the external density
bound with constant `K`. -/
theorem normalization_D_bound (L c d₁ d₂ b₁ b₂ f liftRatio densityRatio K : ℚ)
    (hL : 0 < L) (hc : 0 < c) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hf : 0 < f)
    (hDensity : liftRatio * densityRatio ≤ K * (d₁ * d₂ * f / c)) :
    let Y₁ := c / (L * d₁)
    let Y₂ := c / (L * d₂)
    L ^ 2 / c * liftRatio * densityRatio * (Y₁ * Y₂ / (b₁ * b₂ * f)) ≤
      K / (b₁ * b₂) := by
  dsimp only
  rw [normalization_D L c d₁ d₂ b₁ b₂ f liftRatio densityRatio
    hL.ne' hc.ne' hd₁.ne' hd₂.ne' hf.ne']
  apply div_le_div_of_nonneg_right _ (mul_nonneg hb₁.le hb₂.le)
  exact (div_le_iff₀ (div_pos (mul_pos (mul_pos hd₁ hd₂) hf) hc)).mpr hDensity

theorem dual_product_normalization (L c d₁ d₂ b₁ b₂ f : ℚ) (hc : c ≠ 0) (hf : f ≠ 0) :
    let F := c / f
    let Λ₁ := L * d₁ * b₁ * f / c
    let Λ₂ := L * d₂ * b₂ * f / c
    Λ₁ * Λ₂ = L ^ 2 * d₁ * d₂ * b₁ * b₂ / F ^ 2 := by
  dsimp only
  field_simp

open Set Filter
open scoped Topology

/-! ## Directed regions and upper envelopes -/

def directedSpectral (a b : ℝ) : Prop :=
  1 < a + b ∧ 5 * a + 2 * b < 4 ∧ 2 * a + 9 * b < 6

def directedImproved (a b : ℝ) : Prop :=
  1 < a + b ∧ 5 * a + 2 * b < 4 ∧ 2 * a + 7 * b < 5 ∧ 4 * a + 5 * b < 5

def directedOld (a b : ℝ) : Prop := directedSpectral a b ∨ directedImproved a b

def directedNew (a b : ℝ) : Prop :=
  1 < a + b ∧ a + b < 9 / 8 ∧ b < 6 / 11 ∧ 5 * a + 2 * b < 4

def directedTotal (a b : ℝ) : Prop := directedOld a b ∨ directedNew a b

def symmetricOld (a b : ℝ) : Prop := directedOld a b ∨ directedOld b a

def symmetricTotal (a b : ℝ) : Prop := directedTotal a b ∨ directedTotal b a

def closedSpectral (a b : ℝ) : Prop :=
  1 ≤ a + b ∧ 5 * a + 2 * b ≤ 4 ∧ 2 * a + 9 * b ≤ 6

def closedImproved (a b : ℝ) : Prop :=
  1 ≤ a + b ∧ 5 * a + 2 * b ≤ 4 ∧ 2 * a + 7 * b ≤ 5 ∧ 4 * a + 5 * b ≤ 5

def closedOld (a b : ℝ) : Prop := closedSpectral a b ∨ closedImproved a b

def closedNew (a b : ℝ) : Prop :=
  1 ≤ a + b ∧ a + b ≤ 9 / 8 ∧ b ≤ 6 / 11 ∧ 5 * a + 2 * b ≤ 4

def closedDirectedTotal (a b : ℝ) : Prop := closedOld a b ∨ closedNew a b

def oldUpper (a : ℝ) : ℝ :=
  min ((4 - 5 * a) / 2) (max ((6 - 2 * a) / 9) (min ((5 - 2 * a) / 7) ((5 - 4 * a) / 5)))

def newUpper (a : ℝ) : ℝ := min (6 / 11) (min (9 / 8 - a) ((4 - 5 * a) / 2))

def totalDirectedUpper (a : ℝ) : ℝ := max (oldUpper a) (newUpper a)

def oldUpperPieces (a : ℝ) : ℝ :=
  if a ≤ 5 / 9 then (5 - 2 * a) / 7
  else if a ≤ 15 / 26 then (5 - 4 * a) / 5
  else if a ≤ 24 / 41 then (6 - 2 * a) / 9
  else (4 - 5 * a) / 2

def newUpperPieces (a : ℝ) : ℝ :=
  if a ≤ 51 / 88 then 6 / 11
  else if a ≤ 7 / 12 then 9 / 8 - a
  else (4 - 5 * a) / 2

def totalDirectedUpperPieces (a : ℝ) : ℝ :=
  if a ≤ 5 / 9 then (5 - 2 * a) / 7
  else if a ≤ 25 / 44 then (5 - 4 * a) / 5
  else newUpperPieces a

theorem directedNew_closed {a b : ℝ} (h : directedNew a b) : closedNew a b :=
  ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

theorem directed_old_iff_upper (a b : ℝ) :
    directedOld a b ↔ 1 - a < b ∧ b < oldUpper a := by
  simp only [directedOld, directedSpectral, directedImproved, oldUpper, lt_min_iff, lt_max_iff]
  constructor
  · rintro (⟨hsum, hr, hs⟩ | ⟨hsum, hr, hi, hj⟩)
    · exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
    · exact ⟨by linarith, by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨hsum, hr, hs | ⟨hi, hj⟩⟩
    · exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem closed_old_iff_upper (a b : ℝ) :
    closedOld a b ↔ 1 - a ≤ b ∧ b ≤ oldUpper a := by
  simp only [closedOld, closedSpectral, closedImproved, oldUpper, le_min_iff, le_max_iff]
  constructor
  · rintro (⟨hsum, hr, hs⟩ | ⟨hsum, hr, hi, hj⟩)
    · exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
    · exact ⟨by linarith, by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨hsum, hr, hs | ⟨hi, hj⟩⟩
    · exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem directed_new_iff_upper (a b : ℝ) :
    directedNew a b ↔ 1 - a < b ∧ b < newUpper a := by
  simp only [directedNew, newUpper, lt_min_iff]
  constructor
  · rintro ⟨hl, hs, hb, hr⟩
    exact ⟨by linarith, hb, by linarith, by linarith⟩
  · rintro ⟨hl, hb, hs, hr⟩
    exact ⟨by linarith, by linarith, hb, by linarith⟩

theorem closed_new_iff_upper (a b : ℝ) :
    closedNew a b ↔ 1 - a ≤ b ∧ b ≤ newUpper a := by
  simp only [closedNew, newUpper, le_min_iff]
  constructor
  · rintro ⟨hl, hs, hb, hr⟩
    exact ⟨by linarith, hb, by linarith, by linarith⟩
  · rintro ⟨hl, hb, hs, hr⟩
    exact ⟨by linarith, by linarith, hb, by linarith⟩

theorem directed_total_iff_upper (a b : ℝ) :
    directedTotal a b ↔ 1 - a < b ∧ b < totalDirectedUpper a := by
  rw [directedTotal, directed_old_iff_upper, directed_new_iff_upper, totalDirectedUpper,
    lt_max_iff, and_or_left]

theorem closed_directed_total_iff_upper (a b : ℝ) :
    closedDirectedTotal a b ↔ 1 - a ≤ b ∧ b ≤ totalDirectedUpper a := by
  rw [closedDirectedTotal, closed_old_iff_upper, closed_new_iff_upper, totalDirectedUpper,
    le_max_iff, and_or_left]

theorem old_upper_eq_pieces (a : ℝ) : oldUpper a = oldUpperPieces a := by
  unfold oldUpper oldUpperPieces
  split_ifs with h₁ h₂ h₃
  · rw [min_eq_left (show (5 - 2 * a) / 7 ≤ (5 - 4 * a) / 5 by linarith),
      max_eq_right (show (6 - 2 * a) / 9 ≤ (5 - 2 * a) / 7 by linarith),
      min_eq_right (show (5 - 2 * a) / 7 ≤ (4 - 5 * a) / 2 by linarith)]
  · rw [min_eq_right (show (5 - 4 * a) / 5 ≤ (5 - 2 * a) / 7 by linarith),
      max_eq_right (show (6 - 2 * a) / 9 ≤ (5 - 4 * a) / 5 by linarith),
      min_eq_right (show (5 - 4 * a) / 5 ≤ (4 - 5 * a) / 2 by linarith)]
  · rw [min_eq_right (show (5 - 4 * a) / 5 ≤ (5 - 2 * a) / 7 by linarith),
      max_eq_left (show (5 - 4 * a) / 5 ≤ (6 - 2 * a) / 9 by linarith),
      min_eq_right (show (6 - 2 * a) / 9 ≤ (4 - 5 * a) / 2 by linarith)]
  · rw [min_eq_right (show (5 - 4 * a) / 5 ≤ (5 - 2 * a) / 7 by linarith),
      max_eq_left (show (5 - 4 * a) / 5 ≤ (6 - 2 * a) / 9 by linarith),
      min_eq_left (show (4 - 5 * a) / 2 ≤ (6 - 2 * a) / 9 by linarith)]

theorem new_upper_eq_pieces (a : ℝ) : newUpper a = newUpperPieces a := by
  unfold newUpper newUpperPieces
  split_ifs with h₁ h₂
  · exact le_antisymm (min_le_left _ _) (le_min le_rfl (le_min (by linarith) (by linarith)))
  · rw [min_eq_left (show 9 / 8 - a ≤ (4 - 5 * a) / 2 by linarith),
      min_eq_right (show 9 / 8 - a ≤ 6 / 11 by linarith)]
  · rw [min_eq_right (show (4 - 5 * a) / 2 ≤ 9 / 8 - a by linarith),
      min_eq_right (show (4 - 5 * a) / 2 ≤ 6 / 11 by linarith)]

theorem new_upper_exceeds_old_iff (a : ℝ) :
    oldUpper a < newUpper a ↔ 25 / 44 < a ∧ a < 24 / 41 := by
  rw [old_upper_eq_pieces, new_upper_eq_pieces]
  unfold oldUpperPieces newUpperPieces
  split_ifs <;> constructor <;> intro h <;> first
    | obtain ⟨_, _⟩ := h; linarith
    | exact ⟨by linarith, by linarith⟩

theorem total_directed_upper_eq_pieces (a : ℝ) :
    totalDirectedUpper a = totalDirectedUpperPieces a := by
  unfold totalDirectedUpper totalDirectedUpperPieces
  by_cases h₁ : a ≤ 5 / 9
  · have h := (new_upper_exceeds_old_iff a).not.mpr (fun h => by linarith [h.1])
    rw [max_eq_left (le_of_not_gt h), old_upper_eq_pieces]
    simp [oldUpperPieces, h₁]
  · by_cases h₂ : a ≤ 25 / 44
    · have h := (new_upper_exceeds_old_iff a).not.mpr (fun h => by linarith [h.1])
      rw [max_eq_left (le_of_not_gt h), old_upper_eq_pieces]
      simp [oldUpperPieces, h₁, h₂, show a ≤ 15 / 26 by linarith]
    · have hn : oldUpper a ≤ newUpper a := by
        by_cases h₃ : a < 24 / 41
        · exact ((new_upper_exceeds_old_iff a).mpr ⟨lt_of_not_ge h₂, h₃⟩).le
        · rw [new_upper_eq_pieces, newUpperPieces, ite_eq_right (by linarith),
            ite_eq_right (by linarith)]
          exact min_le_left _ _
      rw [max_eq_right hn, new_upper_eq_pieces, ite_eq_right h₁, ite_eq_right h₂]

theorem closed_new_abscissa {a b : ℝ} (h : closedNew a b) : 5 / 11 ≤ a ∧ a ≤ 2 / 3 := by
  rcases h with ⟨hl, _, hb, hr⟩
  exact ⟨by linarith, by linarith⟩

theorem closed_directed_total_abscissa {a b : ℝ} (h : closedDirectedTotal a b) :
    2 / 5 ≤ a ∧ a ≤ 2 / 3 := by
  rcases h with (⟨hl, hr, hs⟩ | ⟨hl, hr, hi, _⟩) | h
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩
  · obtain ⟨hl, hr⟩ := closed_new_abscissa h
    exact ⟨by linarith, hr⟩

private theorem new_lower_le_upper {a : ℝ} (hl : 5 / 11 ≤ a) (hr : a ≤ 2 / 3) :
    1 - a ≤ newUpper a := by
  unfold newUpper
  exact le_min (by linarith) (le_min (by linarith) (by linarith))

private theorem total_lower_le_upper {a : ℝ} (hl : 2 / 5 ≤ a) (hr : a ≤ 2 / 3) :
    1 - a ≤ totalDirectedUpper a := by
  rw [total_directed_upper_eq_pieces]
  unfold totalDirectedUpperPieces newUpperPieces
  split_ifs <;> linarith

/-! ## Closure by contraction to a strict interior point -/

private def towardsInterior (a b t : ℝ) : ℝ × ℝ :=
  ((1 - t) * a + t * (11 / 20), (1 - t) * b + t * (53 / 100))

private theorem interior_blend_lt {u v c t : ℝ} (hu : u ≤ c) (hv : v < c)
    (ht₀ : 0 < t) (ht₁ : t ≤ 1) : (1 - t) * u + t * v < c := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr hu),
    mul_pos ht₀ (sub_pos.mpr hv)]

theorem new_interior_contraction {a b t : ℝ} (h : closedNew a b)
    (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    directedNew ((1 - t) * a + t * (11 / 20)) ((1 - t) * b + t * (53 / 100)) := by
  rcases h with ⟨hl, hs, hb, hr⟩
  unfold directedNew
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := interior_blend_lt (u := -(a + b)) (v := -(11 / 20 + 53 / 100))
        (c := -1) (by linarith) (by norm_num) ht₀ ht₁
    nlinarith only [h]
  · have h := interior_blend_lt hs (v := 11 / 20 + 53 / 100) (by norm_num) ht₀ ht₁
    nlinarith only [h]
  · exact interior_blend_lt hb (by norm_num) ht₀ ht₁
  · have h := interior_blend_lt hr (v := 5 * (11 / 20) + 2 * (53 / 100))
        (by norm_num) ht₀ ht₁
    nlinarith only [h]

private theorem old_interior_contraction {a b t : ℝ} (h : closedOld a b)
    (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    directedOld (towardsInterior a b t).1 (towardsInterior a b t).2 := by
  have hl : 1 ≤ a + b := h.elim And.left And.left
  have hr : 5 * a + 2 * b ≤ 4 := h.elim (fun h => h.2.1) (fun h => h.2.1)
  have hl' : 1 < (towardsInterior a b t).1 + (towardsInterior a b t).2 := by
    have h := interior_blend_lt (u := -(a + b)) (v := -(11 / 20 + 53 / 100))
      (c := -1) (by linarith) (by norm_num) ht₀ ht₁
    unfold towardsInterior
    nlinarith only [h]
  have hr' : 5 * (towardsInterior a b t).1 + 2 * (towardsInterior a b t).2 < 4 := by
    have h := interior_blend_lt hr (v := 5 * (11 / 20) + 2 * (53 / 100))
      (by norm_num) ht₀ ht₁
    unfold towardsInterior
    nlinarith only [h]
  rcases h with ⟨_, _, hs⟩ | ⟨_, _, hf, hj⟩
  · refine Or.inl ⟨hl', hr', ?_⟩
    have h := interior_blend_lt hs (v := 2 * (11 / 20) + 9 * (53 / 100))
      (by norm_num) ht₀ ht₁
    unfold towardsInterior
    nlinarith only [h]
  · refine Or.inr ⟨hl', hr', ?_, ?_⟩
    · have h := interior_blend_lt hf (v := 2 * (11 / 20) + 7 * (53 / 100))
        (by norm_num) ht₀ ht₁
      unfold towardsInterior
      nlinarith only [h]
    · have h := interior_blend_lt hj (v := 4 * (11 / 20) + 5 * (53 / 100))
        (by norm_num) ht₀ ht₁
      unfold towardsInterior
      nlinarith only [h]

private theorem mem_closure_of_contraction {s : Set (ℝ × ℝ)} {a b : ℝ}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, towardsInterior a b t ∈ s) : (a, b) ∈ closure s := by
  have hc : Continuous (towardsInterior a b) := by unfold towardsInterior; fun_prop
  have h₀ : Tendsto (towardsInterior a b) (𝓝[>] (0 : ℝ)) (𝓝 (towardsInterior a b 0)) :=
    (hc.continuousAt (x := (0 : ℝ))).continuousWithinAt
  have hh : Tendsto (towardsInterior a b) (𝓝[>] (0 : ℝ)) (𝓝 (a, b)) := by
    simpa [towardsInterior] using h₀
  refine mem_closure_of_tendsto hh ?_
  have hi : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT_of_mem ⟨le_rfl, by norm_num⟩
  exact Filter.mem_of_superset hi fun t ht => h t ht

private theorem continuous_new_upper : Continuous newUpper := by
  unfold newUpper
  exact continuous_const.min ((by fun_prop : Continuous fun a : ℝ => 9 / 8 - a).min (by fun_prop))

private theorem continuous_old_upper : Continuous oldUpper := by
  unfold oldUpper
  exact (by fun_prop : Continuous fun a : ℝ => (4 - 5 * a) / 2).min
    ((by fun_prop : Continuous fun a : ℝ => (6 - 2 * a) / 9).max
      ((by fun_prop : Continuous fun a : ℝ => (5 - 2 * a) / 7).min (by fun_prop)))

private theorem continuous_lower : Continuous (fun ab : ℝ × ℝ => 1 - ab.1) :=
  continuous_const.sub continuous_fst

theorem directed_new_isOpen : IsOpen {ab : ℝ × ℝ | directedNew ab.1 ab.2} := by
  simp only [directed_new_iff_upper]
  exact (isOpen_lt continuous_lower continuous_snd).inter
    (isOpen_lt continuous_snd (continuous_new_upper.comp continuous_fst))

theorem directed_total_isOpen : IsOpen {ab : ℝ × ℝ | directedTotal ab.1 ab.2} := by
  simp only [directed_total_iff_upper, totalDirectedUpper]
  exact (isOpen_lt continuous_lower continuous_snd).inter
    (isOpen_lt continuous_snd ((continuous_old_upper.max continuous_new_upper).comp continuous_fst))

theorem closure_directed_new :
    closure {ab : ℝ × ℝ | directedNew ab.1 ab.2} = {ab | closedNew ab.1 ab.2} := by
  apply Subset.antisymm
  · apply closure_minimal (fun _ h => directedNew_closed h)
    simp only [closed_new_iff_upper]
    exact (isClosed_le continuous_lower continuous_snd).inter
      (isClosed_le continuous_snd (continuous_new_upper.comp continuous_fst))
  · rintro ⟨a, b⟩ h
    exact mem_closure_of_contraction fun t ht => new_interior_contraction h ht.1 ht.2.le

theorem closure_directed_total :
    closure {ab : ℝ × ℝ | directedTotal ab.1 ab.2} = {ab | closedDirectedTotal ab.1 ab.2} := by
  apply Subset.antisymm
  · apply closure_minimal
    · intro ab hab
      have h := (directed_total_iff_upper ab.1 ab.2).mp hab
      exact (closed_directed_total_iff_upper ab.1 ab.2).mpr ⟨h.1.le, h.2.le⟩
    · simp only [closed_directed_total_iff_upper, totalDirectedUpper]
      exact (isClosed_le continuous_lower continuous_snd).inter (isClosed_le continuous_snd
        ((continuous_old_upper.max continuous_new_upper).comp continuous_fst))
  · rintro ⟨a, b⟩ (h | h)
    · exact mem_closure_of_contraction fun t ht => Or.inl (old_interior_contraction h ht.1 ht.2.le)
    · exact mem_closure_of_contraction fun t ht => Or.inr (new_interior_contraction h ht.1 ht.2.le)

/-! ## Polygon boundaries -/

def newVertices : Fin 4 → ℝ × ℝ :=
  ![(5 / 11, 6 / 11), (51 / 88, 6 / 11), (7 / 12, 13 / 24), (2 / 3, 1 / 3)]

def totalDirectedVertices : Fin 6 → ℝ × ℝ :=
  ![(2 / 5, 3 / 5), (5 / 9, 5 / 9), (25 / 44, 6 / 11),
    (51 / 88, 6 / 11), (7 / 12, 13 / 24), (2 / 3, 1 / 3)]

private theorem strip_boundary {l y u : ℝ} :
    (l ≤ y ∧ y ≤ u) ∧ ¬(l < y ∧ y < u) ↔ l ≤ u ∧ (y = l ∨ y = u) := by
  constructor
  · rintro ⟨⟨hl, hu⟩, h⟩
    refine ⟨hl.trans hu, ?_⟩
    by_cases he : y = l
    · exact Or.inl he
    · exact Or.inr (hu.antisymm (le_of_not_gt fun hlt => h ⟨lt_of_le_of_ne hl (Ne.symm he), hlt⟩))
  · rintro ⟨h, rfl | rfl⟩
    · simp [h]
    · simp [h]

theorem new_frontier_iff (a b : ℝ) :
    (a, b) ∈ frontier {ab : ℝ × ℝ | directedNew ab.1 ab.2} ↔
      5 / 11 ≤ a ∧ a ≤ 2 / 3 ∧ (b = 1 - a ∨ b = newUpper a) := by
  rw [frontier, closure_directed_new, directed_new_isOpen.interior_eq]
  change (closedNew a b ∧ ¬ directedNew a b) ↔ _
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := closed_new_abscissa h.1
    rw [closed_new_iff_upper, directed_new_iff_upper, strip_boundary] at h
    exact ⟨ha, hb, h.2⟩
  · rintro ⟨ha, hb, he⟩
    rw [closed_new_iff_upper, directed_new_iff_upper, strip_boundary]
    exact ⟨new_lower_le_upper ha hb, he⟩

theorem total_directed_frontier_iff (a b : ℝ) :
    (a, b) ∈ frontier {ab : ℝ × ℝ | directedTotal ab.1 ab.2} ↔
      2 / 5 ≤ a ∧ a ≤ 2 / 3 ∧ (b = 1 - a ∨ b = totalDirectedUpper a) := by
  rw [frontier, closure_directed_total, directed_total_isOpen.interior_eq]
  change (closedDirectedTotal a b ∧ ¬ directedTotal a b) ↔ _
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := closed_directed_total_abscissa h.1
    rw [closed_directed_total_iff_upper, directed_total_iff_upper, strip_boundary] at h
    exact ⟨ha, hb, h.2⟩
  · rintro ⟨ha, hb, he⟩
    rw [closed_directed_total_iff_upper, directed_total_iff_upper, strip_boundary]
    exact ⟨total_lower_le_upper ha hb, he⟩

private theorem affine_segment_iff {l r u v m c a b : ℝ} (hlr : l < r)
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

private theorem new_upper_graph_iff (a b : ℝ) :
    (5 / 11 ≤ a ∧ a ≤ 2 / 3 ∧ b = newUpper a) ↔
      (5 / 11 ≤ a ∧ a ≤ 51 / 88 ∧ b = 6 / 11) ∨
      (51 / 88 ≤ a ∧ a ≤ 7 / 12 ∧ b = -a + 9 / 8) ∨
      (7 / 12 ≤ a ∧ a ≤ 2 / 3 ∧ b = -(5 / 2) * a + 2) := by
  rw [new_upper_eq_pieces]
  unfold newUpperPieces
  split_ifs with h₁ h₂
  · constructor
    · rintro ⟨hl, _, hb⟩
      exact Or.inl ⟨hl, h₁, hb⟩
    · rintro (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;>
        exact ⟨by linarith, by linarith, by linarith⟩
  · constructor
    · rintro ⟨_, _, hb⟩
      exact Or.inr (Or.inl ⟨by linarith, h₂, by linarith⟩)
    · rintro (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;>
        exact ⟨by linarith, by linarith, by linarith⟩
  · constructor
    · rintro ⟨_, hr, hb⟩
      exact Or.inr (Or.inr ⟨by linarith, hr, by linarith⟩)
    · rintro (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;>
        exact ⟨by linarith, by linarith, by linarith⟩

private theorem total_upper_graph_iff (a b : ℝ) :
    (2 / 5 ≤ a ∧ a ≤ 2 / 3 ∧ b = totalDirectedUpper a) ↔
      (2 / 5 ≤ a ∧ a ≤ 5 / 9 ∧ b = -(2 / 7) * a + 5 / 7) ∨
      (5 / 9 ≤ a ∧ a ≤ 25 / 44 ∧ b = -(4 / 5) * a + 1) ∨
      (5 / 11 ≤ a ∧ a ≤ 2 / 3 ∧ 25 / 44 ≤ a ∧ b = newUpper a) := by
  rw [total_directed_upper_eq_pieces]
  unfold totalDirectedUpperPieces
  split_ifs with h₁ h₂
  · constructor
    · rintro ⟨hl, _, hb⟩
      exact Or.inl ⟨hl, h₁, by linarith⟩
    · rintro (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩) <;>
        exact ⟨by linarith, by linarith, by linarith⟩
  · constructor
    · rintro ⟨_, _, hb⟩
      exact Or.inr (Or.inl ⟨by linarith, h₂, by linarith⟩)
    · rintro (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨hl, _, ha, hb⟩)
      · exact ⟨by linarith, by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith, by linarith⟩
      · have hn : newUpper a = 6 / 11 := by
          rw [new_upper_eq_pieces, newUpperPieces, ite_eq_left (by linarith)]
        exact ⟨by linarith, by linarith, by linarith⟩
  · rw [← new_upper_eq_pieces]
    constructor
    · rintro ⟨_, hr, hb⟩
      exact Or.inr (Or.inr ⟨by linarith, hr, by linarith, hb⟩)
    · rintro (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, hr, _, hb⟩)
      · exact False.elim (by linarith)
      · exact False.elim (by linarith)
      · exact ⟨by linarith, hr, hb⟩

private theorem total_right_upper_graph_iff (a b : ℝ) :
    (5 / 11 ≤ a ∧ a ≤ 2 / 3 ∧ 25 / 44 ≤ a ∧ b = newUpper a) ↔
      (25 / 44 ≤ a ∧ a ≤ 51 / 88 ∧ b = 6 / 11) ∨
      (51 / 88 ≤ a ∧ a ≤ 7 / 12 ∧ b = -a + 9 / 8) ∨
      (7 / 12 ≤ a ∧ a ≤ 2 / 3 ∧ b = -(5 / 2) * a + 2) := by
  have hh := new_upper_graph_iff a b
  constructor
  · rintro ⟨hl, hr, ha, hb⟩
    obtain h | h | h := hh.mp ⟨hl, hr, hb⟩
    · exact Or.inl ⟨ha, h.2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · have ⟨hl, hr, hb⟩ := hh.mpr (Or.inl ⟨by linarith [h.1], h.2⟩)
      exact ⟨hl, hr, h.1, hb⟩
    · have ⟨hl, hr, hb⟩ := hh.mpr (Or.inr (Or.inl h))
      exact ⟨hl, hr, by linarith [h.1], hb⟩
    · have ⟨hl, hr, hb⟩ := hh.mpr (Or.inr (Or.inr h))
      exact ⟨hl, hr, by linarith [h.1], hb⟩

theorem new_frontier_segments :
    frontier {ab : ℝ × ℝ | directedNew ab.1 ab.2} =
      segment ℝ (newVertices 0) (newVertices 1) ∪
      segment ℝ (newVertices 1) (newVertices 2) ∪
      segment ℝ (newVertices 2) (newVertices 3) ∪
      segment ℝ (newVertices 3) (newVertices 0) := by
  ext ⟨a, b⟩
  rw [new_frontier_iff, segment_symm ℝ (newVertices 3) (newVertices 0)]
  simp only [Set.union_assoc, Set.mem_union]
  change _ ↔ (a, b) ∈ segment ℝ (5 / 11, 6 / 11) (51 / 88, 6 / 11) ∨
    (a, b) ∈ segment ℝ (51 / 88, 6 / 11) (7 / 12, 13 / 24) ∨
    (a, b) ∈ segment ℝ (7 / 12, 13 / 24) (2 / 3, 1 / 3) ∨
    (a, b) ∈ segment ℝ (5 / 11, 6 / 11) (2 / 3, 1 / 3)
  rw [affine_segment_iff (m := 0) (c := 6 / 11) (by norm_num) (by norm_num) (by norm_num),
    affine_segment_iff (m := -1) (c := 9 / 8) (by norm_num) (by norm_num) (by norm_num),
    affine_segment_iff (m := -(5 / 2)) (c := 2) (by norm_num) (by norm_num) (by norm_num),
    affine_segment_iff (m := -1) (c := 1) (by norm_num) (by norm_num) (by norm_num)]
  simp only [and_or_left, new_upper_graph_iff, zero_mul, zero_add, neg_one_mul,
    show -a + 1 = 1 - a by ring]
  rw [or_comm (a := 5 / 11 ≤ a ∧ a ≤ 2 / 3 ∧ b = 1 - a)]
  simp only [or_assoc]

theorem total_directed_frontier_segments :
    frontier {ab : ℝ × ℝ | directedTotal ab.1 ab.2} =
      segment ℝ (totalDirectedVertices 0) (totalDirectedVertices 1) ∪
      segment ℝ (totalDirectedVertices 1) (totalDirectedVertices 2) ∪
      segment ℝ (totalDirectedVertices 2) (totalDirectedVertices 3) ∪
      segment ℝ (totalDirectedVertices 3) (totalDirectedVertices 4) ∪
      segment ℝ (totalDirectedVertices 4) (totalDirectedVertices 5) ∪
      segment ℝ (totalDirectedVertices 5) (totalDirectedVertices 0) := by
  ext ⟨a, b⟩
  rw [total_directed_frontier_iff, segment_symm ℝ (totalDirectedVertices 5) (totalDirectedVertices 0)]
  simp only [Set.union_assoc, Set.mem_union]
  change _ ↔ (a, b) ∈ segment ℝ (2 / 5, 3 / 5) (5 / 9, 5 / 9) ∨
    (a, b) ∈ segment ℝ (5 / 9, 5 / 9) (25 / 44, 6 / 11) ∨
    (a, b) ∈ segment ℝ (25 / 44, 6 / 11) (51 / 88, 6 / 11) ∨
    (a, b) ∈ segment ℝ (51 / 88, 6 / 11) (7 / 12, 13 / 24) ∨
    (a, b) ∈ segment ℝ (7 / 12, 13 / 24) (2 / 3, 1 / 3) ∨
    (a, b) ∈ segment ℝ (2 / 5, 3 / 5) (2 / 3, 1 / 3)
  rw [affine_segment_iff (l := 2 / 5) (r := 5 / 9) (u := 3 / 5) (v := 5 / 9)
        (m := -(2 / 7)) (c := 5 / 7) (by norm_num) (by norm_num) (by norm_num),
    affine_segment_iff (l := 5 / 9) (r := 25 / 44) (u := 5 / 9) (v := 6 / 11)
      (m := -(4 / 5)) (c := 1) (by norm_num) (by norm_num) (by norm_num),
    affine_segment_iff (l := 25 / 44) (r := 51 / 88) (u := 6 / 11) (v := 6 / 11)
      (m := 0) (c := 6 / 11) (by norm_num) (by norm_num) (by norm_num),
    affine_segment_iff (l := 51 / 88) (r := 7 / 12) (u := 6 / 11) (v := 13 / 24)
      (m := -1) (c := 9 / 8) (by norm_num) (by norm_num) (by norm_num),
    affine_segment_iff (l := 7 / 12) (r := 2 / 3) (u := 13 / 24) (v := 1 / 3)
      (m := -(5 / 2)) (c := 2) (by norm_num) (by norm_num) (by norm_num),
    affine_segment_iff (l := 2 / 5) (r := 2 / 3) (u := 3 / 5) (v := 1 / 3)
      (m := -1) (c := 1) (by norm_num) (by norm_num) (by norm_num)]
  simp only [and_or_left, total_upper_graph_iff, total_right_upper_graph_iff, zero_mul,
    zero_add, neg_one_mul, show -a + 1 = 1 - a by ring]
  rw [or_comm (a := 2 / 5 ≤ a ∧ a ≤ 2 / 3 ∧ b = 1 - a)]
  simp only [or_assoc]

theorem new_sum_edge_in_closure {θ : ℝ} (hl : 13 / 24 ≤ θ) (hr : θ ≤ 6 / 11) :
    ((9 / 8 - θ), θ) ∈ closure {ab : ℝ × ℝ | directedNew ab.1 ab.2} := by
  rw [closure_directed_new]
  exact ⟨by linarith, by linarith, hr, by linarith⟩

/-! ## Reflection and region gains -/

theorem old_swap_of_ordered {a b : ℝ} (hab : b ≤ a) (h : directedOld b a) : directedOld a b := by
  rcases h with ⟨hl, _, hs⟩ | ⟨hl, _, hi, hj⟩
  · exact Or.inl ⟨by linarith, by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem new_swap_of_ordered {a b : ℝ} (hab : b ≤ a) (h : directedNew b a) : directedNew a b := by
  rcases h with ⟨hl, hs, ha, _⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem total_swap_of_ordered {a b : ℝ} (hab : b ≤ a) (h : directedTotal b a) : directedTotal a b :=
  h.elim (fun h => Or.inl (old_swap_of_ordered hab h)) (fun h => Or.inr (new_swap_of_ordered hab h))

theorem symmetric_total_ordered_iff {a b : ℝ} (hab : b ≤ a) :
    symmetricTotal a b ↔ directedTotal a b :=
  ⟨fun h => h.elim id (total_swap_of_ordered hab), Or.inl⟩

theorem symmetric_total_swap (a b : ℝ) : symmetricTotal a b ↔ symmetricTotal b a := or_comm

private theorem closed_total_swap_of_ordered {a b : ℝ} (hab : b ≤ a)
    (h : closedDirectedTotal b a) : closedDirectedTotal a b := by
  rcases h with (⟨hl, _, hs⟩ | ⟨hl, _, hi, hj⟩) | ⟨hl, hs, ha, _⟩
  · exact Or.inl (Or.inl ⟨by linarith, by linarith, by linarith⟩)
  · exact Or.inl (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩)
  · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem closure_symmetric_total :
    closure {ab : ℝ × ℝ | symmetricTotal ab.1 ab.2} =
      {ab | closedDirectedTotal ab.1 ab.2 ∨ closedDirectedTotal ab.2 ab.1} := by
  change closure ({ab : ℝ × ℝ | directedTotal ab.1 ab.2} ∪
    (Homeomorph.prodComm ℝ ℝ) ⁻¹' {ab : ℝ × ℝ | directedTotal ab.1 ab.2}) = _
  rw [closure_union, ← Homeomorph.preimage_closure, closure_directed_total]
  rfl

theorem symmetric_total_frontier_ordered_iff {a b : ℝ} (hab : b ≤ a) :
    (a, b) ∈ frontier {ab : ℝ × ℝ | symmetricTotal ab.1 ab.2} ↔
      (a, b) ∈ frontier {ab : ℝ × ℝ | directedTotal ab.1 ab.2} := by
  have ho : IsOpen {ab : ℝ × ℝ | symmetricTotal ab.1 ab.2} :=
    directed_total_isOpen.union (directed_total_isOpen.preimage continuous_swap)
  simp only [frontier, closure_symmetric_total, ho.interior_eq, closure_directed_total,
    directed_total_isOpen.interior_eq]
  change ((closedDirectedTotal a b ∨ closedDirectedTotal b a) ∧ ¬symmetricTotal a b) ↔
    closedDirectedTotal a b ∧ ¬directedTotal a b
  rw [symmetric_total_ordered_iff hab]
  exact and_congr_left' ⟨fun h => h.elim id (closed_total_swap_of_ordered hab), Or.inl⟩

theorem symmetric_total_frontier_swap (a b : ℝ) :
    (a, b) ∈ frontier {ab : ℝ × ℝ | symmetricTotal ab.1 ab.2} ↔
      (b, a) ∈ frontier {ab : ℝ × ℝ | symmetricTotal ab.1 ab.2} := by
  have ho : IsOpen {ab : ℝ × ℝ | symmetricTotal ab.1 ab.2} :=
    directed_total_isOpen.union (directed_total_isOpen.preimage continuous_swap)
  simp only [frontier, closure_symmetric_total, ho.interior_eq]
  change ((closedDirectedTotal a b ∨ closedDirectedTotal b a) ∧ ¬symmetricTotal a b) ↔
    ((closedDirectedTotal b a ∨ closedDirectedTotal a b) ∧ ¬symmetricTotal b a)
  exact and_congr or_comm (not_congr (symmetric_total_swap a b))

def directedGain (a b : ℝ) : Prop :=
  25 / 44 < a ∧ a < 24 / 41 ∧ oldUpper a ≤ b ∧ b < newUpper a

theorem directed_difference_iff (a b : ℝ) : directedTotal a b ∧ ¬directedOld a b ↔ directedGain a b := by
  constructor
  · rintro ⟨h, ho⟩
    have hn := (directed_new_iff_upper a b).mp (h.elim (fun h => (ho h).elim) id)
    have hb : oldUpper a ≤ b := le_of_not_gt fun h => ho ((directed_old_iff_upper a b).mpr ⟨hn.1, h⟩)
    obtain ⟨hl, hr⟩ := (new_upper_exceeds_old_iff a).mp (hb.trans_lt hn.2)
    exact ⟨hl, hr, hb, hn.2⟩
  · rintro ⟨hl, hr, hb, ht⟩
    have hLower : 1 - a < oldUpper a := by
      rw [old_upper_eq_pieces]
      unfold oldUpperPieces
      split_ifs <;> linarith
    have hn := (directed_new_iff_upper a b).mpr ⟨hLower.trans_le hb, ht⟩
    exact ⟨Or.inr hn, fun h => (not_lt.mpr hb) ((directed_old_iff_upper a b).mp h).2⟩

theorem directed_gain_ordered {a b : ℝ} (h : directedGain a b) : b < a := by
  have hb : b < 6 / 11 := h.2.2.2.trans_le (min_le_left _ _)
  linarith [h.1]

private theorem symmetric_difference_of_ordered {a b : ℝ} (hab : b ≤ a) :
    symmetricTotal a b ∧ ¬symmetricOld a b ↔ directedGain a b := by
  rw [symmetric_total_ordered_iff hab, ← directed_difference_iff]
  exact and_congr_right' (not_congr ⟨fun h => h.elim id (old_swap_of_ordered hab), Or.inl⟩)

theorem symmetric_difference_iff (a b : ℝ) :
    symmetricTotal a b ∧ ¬symmetricOld a b ↔ directedGain a b ∨ directedGain b a := by
  constructor
  · intro h
    rcases le_total b a with hab | hba
    · exact Or.inl ((symmetric_difference_of_ordered hab).mp h)
    · exact Or.inr ((symmetric_difference_of_ordered hba).mp ⟨h.1.symm, fun h' => h.2 h'.symm⟩)
  · rintro (h | h)
    · exact (symmetric_difference_of_ordered (directed_gain_ordered h).le).mpr h
    · obtain ⟨ht, ho⟩ := (symmetric_difference_of_ordered (directed_gain_ordered h).le).mpr h
      exact ⟨ht.symm, fun h' => ho h'.symm⟩

/-! ## The sum supremum and the balanced cutoffs -/

theorem equal_inward_strip_mem (θ η : ℝ) (hθl : 13 / 24 ≤ θ) (hθu : θ ≤ 6 / 11)
    (hη : 0 < η) (hηu : η ≤ 1 / 10^5) : directedNew (9 / 8 - θ - η) (θ - η) := by
  norm_num at hηu
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem strict_improvement : (46 / 41 : ℝ) < 9 / 8 := by norm_num

theorem exact_improvement : (9 / 8 : ℝ) - 46 / 41 = 1 / 328 := by norm_num

theorem old_sum_lt {a b : ℝ} (h : directedOld a b) : a + b < 46 / 41 := by
  have hUpper := ((directed_old_iff_upper a b).mp h).2
  rw [old_upper_eq_pieces] at hUpper
  unfold oldUpperPieces at hUpper
  split_ifs at hUpper <;> linarith

theorem sum_sup_old : IsLUB {r : ℝ | ∃ a b : ℝ, directedOld a b ∧ r = a + b} (46 / 41) := by
  refine ⟨?_, ?_⟩
  · rintro r ⟨a, b, h, rfl⟩
    exact (old_sum_lt h).le
  · intro r hr
    by_contra hc
    have hlt : r < 46 / 41 := lt_of_not_ge hc
    let η : ℝ := min (1 / 100) ((46 / 41 - r) / 4)
    have hp : 0 < η := lt_min (by norm_num) (by linarith)
    have hs : η ≤ 1 / 100 := min_le_left _ _
    have hg : η ≤ (46 / 41 - r) / 4 := min_le_right _ _
    have hm : directedOld (24 / 41 - η) (22 / 41 - η) :=
      Or.inl ⟨by linarith, by linarith, by linarith⟩
    have hbound := hr ⟨_, _, hm, rfl⟩
    linarith

theorem sum_sup_new : IsLUB {r : ℝ | ∃ a b : ℝ, directedNew a b ∧ r = a + b} (9 / 8) := by
  refine ⟨?_, ?_⟩
  · rintro r ⟨a, b, h, rfl⟩
    exact h.2.1.le
  · intro r hr
    by_contra hc
    have hlt : r < 9 / 8 := lt_of_not_ge hc
    let η : ℝ := min (1 / 10^5) ((9 / 8 - r) / 4)
    have hp : 0 < η := lt_min (by norm_num) (by linarith)
    have hs : η ≤ 1 / 10^5 := min_le_left _ _
    have hg : η ≤ (9 / 8 - r) / 4 := min_le_right _ _
    have hm := equal_inward_strip_mem (13 / 24) η le_rfl (by norm_num) hp hs
    have hbound := hr ⟨_, _, hm, rfl⟩
    linarith

theorem sum_image_swap (region : ℝ → ℝ → Prop) :
    {r : ℝ | ∃ a b : ℝ, region b a ∧ r = a + b} =
      {r : ℝ | ∃ a b : ℝ, region a b ∧ r = a + b} := by
  ext r
  constructor <;> rintro ⟨a, b, h, rfl⟩ <;> exact ⟨b, a, h, add_comm _ _⟩

theorem sum_image_total (r : ℝ) :
    (∃ a b : ℝ, symmetricTotal a b ∧ r = a + b) ↔
      ∃ a b : ℝ, directedTotal a b ∧ r = a + b := by
  constructor
  · rintro ⟨a, b, h | h, rfl⟩
    · exact ⟨a, b, h, rfl⟩
    · exact ⟨b, a, h, add_comm _ _⟩
  · rintro ⟨a, b, h, rfl⟩
    exact ⟨a, b, Or.inl h, rfl⟩

theorem sum_sup_total : IsLUB {r : ℝ | ∃ a b : ℝ, symmetricTotal a b ∧ r = a + b} (9 / 8) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    obtain ⟨a, b, h | h, rfl⟩ := (sum_image_total r).mp hr
    · exact (old_sum_lt h).le.trans strict_improvement.le
    · exact h.2.1.le
  · intro r hr
    apply sum_sup_new.2
    rintro t ⟨a, b, h, ht⟩
    exact hr ⟨a, b, Or.inl (Or.inr h), ht⟩

theorem symmetric_balanced_iff (a : ℝ) : symmetricTotal a a ↔ 1 / 2 < a ∧ a < 5 / 9 := by
  simp only [symmetricTotal, or_self, directedTotal, directedOld]
  constructor
  · rintro ((⟨hl, _, hs⟩ | ⟨hl, _, _, hi⟩) | ⟨hl, _, hn, _⟩)
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hh⟩
    exact Or.inl (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩)

theorem balanced_supremum : IsLUB {a : ℝ | symmetricTotal a a} (5 / 9) := by
  have hSet : {a : ℝ | symmetricTotal a a} = Set.Ioo (1 / 2) (5 / 9) :=
    Set.ext symmetric_balanced_iff
  rw [hSet]
  exact isLUB_Ioo (by norm_num)

/-! ## Contraction and uniform parent margins -/

/-- Reduced scales in (2.2), with the last entry recording the reduced ambient scale. -/
def shrink (a₀ b₀ lam mu d₀ : ℝ) : ℝ × ℝ × ℝ :=
  (a₀ - lam - d₀, b₀ - mu - d₀, 1 - d₀)

def typeIClearanceB (a b p : ℝ) : ℝ := p - a - 2 * b / 3
def typeIClearanceA (a b p : ℝ) : ℝ := (4 * p - 5 * a - 2 * b) / 3

theorem typeI_clearance_B_increment (a₀ b₀ lam mu d₀ : ℝ) :
    let (a, b, p) := shrink a₀ b₀ lam mu d₀
    typeIClearanceB a b p =
      typeIClearanceB a₀ b₀ 1 + lam + 2 * mu / 3 + 2 * d₀ / 3 := by
  dsimp [shrink, typeIClearanceB]
  ring

theorem typeI_clearance_A_increment (a₀ b₀ lam mu d₀ : ℝ) :
    let (a, b, p) := shrink a₀ b₀ lam mu d₀
    typeIClearanceA a b p =
      typeIClearanceA a₀ b₀ 1 + 5 * lam / 3 + 2 * mu / 3 + d₀ := by
  dsimp [shrink, typeIClearanceA]
  ring

theorem affine_row_contracts (a₀ b₀ lam mu d₀ A B C : ℝ)
    (hl : 0 ≤ lam) (hm : 0 ≤ mu) (hd : 0 ≤ d₀)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : C ≤ A + B) :
    let (a, b, p) := shrink a₀ b₀ lam mu d₀
    A * a + B * b - C * p =
      A * a₀ + B * b₀ - C - (A * lam + B * mu + (A + B - C) * d₀) ∧
    A * a + B * b - C * p ≤ A * a₀ + B * b₀ - C := by
  have h : 0 ≤ A * lam + B * mu + (A + B - C) * d₀ :=
    add_nonneg (add_nonneg (mul_nonneg hA hl) (mul_nonneg hB hm))
      (mul_nonneg (sub_nonneg.mpr hC) hd)
  dsimp [shrink]
  constructor
  · ring
  · nlinarith

private theorem pp_add_of_nonneg (x u : ℝ) (hu : 0 ≤ u) : pp (x + u) ≤ pp x + u := by
  unfold pp
  exact max_le (add_le_add_left (le_max_left x 0) u)
    (add_nonneg (le_max_right x 0) hu)

theorem common_diagonal_contracts (a₀ b₀ lam mu d₀ : ℝ)
    (hm : 0 ≤ mu) (hd : 0 ≤ d₀) :
    let (a, b, p) := shrink a₀ b₀ lam mu d₀
    diagonalCorner a b p ≤
      diagonalCorner a₀ b₀ 1 - 25 * lam / 32 - 89 * mu / 64 - 57 * d₀ / 64 := by
  have h := pp_add_of_nonneg (1 / 2 - b₀) (mu + d₀ / 2) (by linarith)
  dsimp [shrink, diagonalCorner, nu]
  have heq : (1 - d₀) / 2 - (b₀ - mu - d₀) = (1 / 2 - b₀) + (mu + d₀ / 2) := by ring
  rw [heq]
  linarith

/-- The Type I and outer Type II rows in units of E. -/
def elementaryRows (a b j t ropt : ℝ) : ℝ :=
  max (max (j - a) (j + ropt + a / 2 - b))
    (max ((j - t) / 2) (j - t / 2 - b / 2))

theorem elementary_row_bounds (a b p j t : ℝ)
    (hj : j ≤ a + b - p) (ht : min (b / 3) ((p - 2 * a + b) / 3) ≤ t) :
    let ropt := min (b / 3) ((p - 2 * a + b) / 3)
    let diag := (a + b - p - ropt) / 2
    j - a ≤ b - p ∧
    j + ropt + a / 2 - b ≤ diag ∧
    (j - t) / 2 ≤ diag ∧
    j - t / 2 - b / 2 ≤ diag + (a - p) / 2 := by
  dsimp
  have hr := min_le_right (b / 3) ((p - 2 * a + b) / 3)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem nonzero_frequency_guard (j ropt clearance pad : ℝ)
    (hj : 0 ≤ j) (hjt : j ≤ ropt - clearance + pad) (hpad : pad < clearance) :
    j < ropt ∧ 0 < ropt := by
  exact ⟨by linarith, by linarith⟩

/-- The lower bound for the logarithmic ratio of the original nonzero indices. -/
theorem index_ratio_guard (a₀ b₀ lam mu d₀ t S G chi outerPad logΔ logK : ℝ)
    (hshift : lam + mu + d₀ ≤ a₀ + b₀ - 1 + outerPad)
    (ht : t ≤ (b₀ - mu - d₀) / 2)
    (hΔ : 0 ≤ logΔ) (hS : 0 ≤ S) (hG : 0 ≤ G)
    (hk : logK ≤ (b₀ - mu - d₀) + t - (a₀ - lam - d₀) - 2 * S - G + chi)
    (hm : 0 ≤ mu) (hd : 0 ≤ d₀) (hb₀ : 0 ≤ b₀) :
    2 - 3 * b₀ - outerPad - chi ≤ 1 - d₀ - S + logΔ - logK := by
  linarith

theorem nonzero_index_separation (a₀ b₀ lam mu d₀ t S G chi outerPad logΔ logK : ℝ)
    (hshift : lam + mu + d₀ ≤ a₀ + b₀ - 1 + outerPad)
    (ht : t ≤ (b₀ - mu - d₀) / 2) (hΔ : 0 ≤ logΔ) (hS : 0 ≤ S) (hG : 0 ≤ G)
    (hk : logK ≤ (b₀ - mu - d₀) + t - (a₀ - lam - d₀) - 2 * S - G + chi)
    (hm : 0 ≤ mu) (hd : 0 ≤ d₀) (hb₀ : 0 ≤ b₀) (hb : b₀ ≤ 6 / 11)
    (hpad : outerPad + chi < 4 / 11) :
    1 - d₀ - S + logΔ ≠ logK := by
  have h := index_ratio_guard a₀ b₀ lam mu d₀ t S G chi outerPad logΔ logK
    hshift ht hΔ hS hG hk hm hd hb₀
  intro heq
  linarith

theorem edge_glue_interval (theta : ℝ) (_hl : 13 / 24 ≤ theta) (hu : theta ≤ 6 / 11) :
    (32 / 25) * (7 * theta / 2 - 15 / 8) < hStar ∧
      hStar < 5 / 2 - 9 * theta / 2 := by
  unfold hStar
  constructor <;> linarith

theorem edge_glue_endpoints :
    (32 / 25 : ℝ) * (7 * (13 / 24) / 2 - 15 / 8) = 2 / 75 ∧
    (5 / 2 : ℝ) - 9 * (13 / 24) / 2 = 3 / 48 ∧
    (32 / 25 : ℝ) * (7 * (6 / 11) / 2 - 15 / 8) = 24 / 550 ∧
    (5 / 2 : ℝ) - 9 * (6 / 11) / 2 = 4 / 88 := by
  norm_num

theorem polygon_glue_margins (a b : ℝ) (h : closedNew a b) :
    a + 9 * b / 2 - 3 - (25 / 32) * hStar ≤ -3 / 5632 ∧
    4 * a + 17 * b / 2 - 7 + hStar ≤ -1 / 880 := by
  rcases h with ⟨_, hsum, hb, _⟩
  unfold hStar
  exact ⟨by linarith, by linarith⟩

theorem parent_guard_margins (a b : ℝ) (h : closedNew a b) :
    4 * a + 5 * b - 5 ≤ 4 / 88 ∧
    10 / 88 ≤ 4 - 2 * a - 5 * b ∧
    a + 9 * b / 2 - 3 ≤ 3 / 88 ∧
    4 * a + 17 * b / 2 - 7 ≤ -4 / 88 ∧
    5 / 11 ≤ 1 - b ∧ 9 / 88 ≤ 3 / 2 - a - 3 * b / 2 ∧
    a ≤ 2 / 3 ∧ 3 * a + 2 * b < 3 := by
  rcases h with ⟨hlow, hsum, hb, hr⟩
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩

theorem subblock_guard_margins (a₀ b₀ lam mu d₀ : ℝ)
    (h : closedNew a₀ b₀) (hl : 0 ≤ lam) (hm : 0 ≤ mu) (hd : 0 ≤ d₀) :
    let (a, b, p) := shrink a₀ b₀ lam mu d₀
    4 * a + 5 * b - 5 * p ≤ 4 / 88 ∧ 10 / 88 ≤ 4 * p - 2 * a - 5 * b ∧
    a + 9 * b / 2 - 3 * p ≤ 3 / 88 ∧
    4 * a + 17 * b / 2 - 7 * p ≤ -4 / 88 ∧
    5 / 11 ≤ p - b ∧ 9 / 88 ≤ 3 * p / 2 - a - 3 * b / 2 := by
  rcases parent_guard_margins a₀ b₀ h with ⟨h1, h2, h3, h4, h5, h6, _⟩
  dsimp [shrink]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Clearance budget from (7.1). -/
def lowClearance (a b : ℝ) : ℝ := 9 / 2 - 4 * (a + b)
def highClearance (b : ℝ) : ℝ := 3 - 11 * b / 2
def outerClearance (a b : ℝ) : ℝ := min (typeIClearanceB a b 1) (typeIClearanceA a b 1)
def savingBudget (a b : ℝ) : ℝ :=
  min (lowClearance a b) (min (highClearance b) (min (2 * outerClearance a b) (1 / 1760)))

theorem saving_budget_pos (a b : ℝ) (h : directedNew a b) : 0 < savingBudget a b := by
  rcases h with ⟨_, hsum, hb, hr⟩
  unfold savingBudget lowClearance highClearance outerClearance typeIClearanceB typeIClearanceA
  have houter : 0 < min (1 - a - 2 * b / 3) ((4 * 1 - 5 * a - 2 * b) / 3) :=
    lt_min (by linarith) (by linarith)
  exact lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by norm_num)))

theorem saving_budget_clearances (a b : ℝ) :
    savingBudget a b ≤ lowClearance a b ∧ savingBudget a b ≤ highClearance b ∧
    savingBudget a b ≤ 2 * outerClearance a b ∧ savingBudget a b ≤ 1 / 1760 := by
  unfold savingBudget
  exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩

theorem inward_strip_clearances (theta eta : ℝ)
    (hl : 13 / 24 ≤ theta) (hu : theta ≤ 6 / 11) (heta : eta ≤ 1 / 10 ^ 5) :
    let a := 9 / 8 - theta - eta
    let b := theta - eta
    lowClearance a b = 8 * eta ∧ 11 * eta / 2 ≤ highClearance b ∧
    7 * eta / 3 ≤ outerClearance a b := by
  dsimp [lowClearance, highClearance, outerClearance, typeIClearanceA, typeIClearanceB]
  exact ⟨by ring, by linarith, le_min (by linarith) (by linarith)⟩

theorem fixed_parent_row_margins (a b : ℝ) (h : closedNew a b) :
    lowGcdCorner a b 1 ≤ -203 / 2816 ∧
    highGcdCorner a b 1 ≤ -75 / 2816 ∧
    diagonalCorner a b 1 ≤ -69 / 2816 ∧
    continuousCorner a b 1 ≤ -5 / 88 ∧
    a + 7 * b / 2 - 5 / 2 ≤ -1 / 88 ∧
    a + 5 * b / 2 - 2 ≤ -5 / 88 := by
  rcases h with ⟨_, hsum, hb, _⟩
  have hdiag : diagonalCorner a b 1 ≤ -69 / 2816 := by
    unfold diagonalCorner pp nu
    rcases le_total (1 / 2 - b) 0 with hsign | hsign
    · rw [max_eq_right hsign]
      linarith
    · rw [max_eq_left hsign]
      linarith
  exact ⟨by unfold lowGcdCorner nu; linarith, by unfold highGcdCorner nu; linarith,
    hdiag, by unfold continuousCorner; linarith, by linarith, by linarith⟩

theorem fixed_subblock_row_margins (a₀ b₀ lam mu d₀ : ℝ)
    (h : closedNew a₀ b₀) (hl : 0 ≤ lam) (hm : 0 ≤ mu) (hd : 0 ≤ d₀) :
    let (a, b, p) := shrink a₀ b₀ lam mu d₀
    lowGcdCorner a b p ≤ -203 / 2816 ∧
    highGcdCorner a b p ≤ -75 / 2816 ∧
    diagonalCorner a b p ≤ -69 / 2816 ∧
    continuousCorner a b p ≤ -5 / 88 ∧
    a + 7 * b / 2 - 5 * p / 2 ≤ -1 / 88 ∧
    a + 5 * b / 2 - 2 * p ≤ -5 / 88 := by
  rcases fixed_parent_row_margins a₀ b₀ h with ⟨hlow, hhigh, hdiag, hcont, heta, hetb⟩
  have hD := common_diagonal_contracts a₀ b₀ lam mu d₀ hm hd
  dsimp [shrink] at hD ⊢
  unfold lowGcdCorner at hlow ⊢
  unfold highGcdCorner at hhigh ⊢
  unfold continuousCorner at hcont ⊢
  dsimp [nu] at hlow hhigh ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem subblock_main_clearances (a₀ b₀ lam mu d₀ : ℝ)
    (hl : 0 ≤ lam) (hm : 0 ≤ mu) (hd : 0 ≤ d₀) :
    let (a, b, p) := shrink a₀ b₀ lam mu d₀
    lowClearance a₀ b₀ ≤ 9 * p / 2 - 4 * (a + b) ∧
    highClearance b₀ ≤ 3 * p - 11 * b / 2 ∧
    outerClearance a₀ b₀ ≤ min (typeIClearanceB a b p) (typeIClearanceA a b p) := by
  have hB := min_le_left (typeIClearanceB a₀ b₀ 1) (typeIClearanceA a₀ b₀ 1)
  have hA := min_le_right (typeIClearanceB a₀ b₀ 1) (typeIClearanceA a₀ b₀ 1)
  dsimp [shrink, lowClearance, highClearance, outerClearance]
  refine ⟨by linarith, by linarith, le_min ?_ ?_⟩
  · unfold typeIClearanceB at hB ⊢
    linarith
  · unfold typeIClearanceA at hA ⊢
    linarith

theorem subblock_glue_margins (a₀ b₀ lam mu d₀ : ℝ)
    (h : closedNew a₀ b₀) (hl : 0 ≤ lam) (hm : 0 ≤ mu) (hd : 0 ≤ d₀) :
    let (a, b, p) := shrink a₀ b₀ lam mu d₀
    a + 9 * b / 2 - 3 * p - (25 / 32) * hStar ≤ -3 / 5632 ∧
    4 * a + 17 * b / 2 - 7 * p + hStar ≤ -1 / 880 := by
  obtain ⟨hI, hP⟩ := polygon_glue_margins a₀ b₀ h
  dsimp [shrink]
  exact ⟨by linarith, by linarith⟩

/-- The two parent clearances for the negative elementary rows in §7. -/
theorem elementary_parent_margins (a b : ℝ) (h : closedNew a b) :
    1 - b ≥ 5 / 11 ∧ 1 - a ≥ 1 / 3 := by
  rcases parent_guard_margins a b h with ⟨_, _, _, _, hb, _, ha, _⟩
  exact ⟨hb, by linarith⟩

/-! ## Exact parent corner values from §7 -/

/-- The columns use the cyclic order of `newVertices`. The entries are in
units of `4E` except for the final outer diagonal, which is in units of `E`. -/
theorem parent_corner_table :
    let a (i : Fin 4) := (newVertices i).1
    let b (i : Fin 4) := (newVertices i).2
    (fun i => -lowClearance (a i) (b i)) = ![-1 / 2, 0, 0, -1 / 2] ∧
    (fun i => -highClearance (b i)) = ![0, 0, -1 / 48, -7 / 6] ∧
    (fun i => lowGcdCorner (a i) (b i) 1) = ![-123 / 352, -203 / 2816, -41 / 512, -51 / 64] ∧
    (fun i => highGcdCorner (a i) (b i) 1) = ![-107 / 352, -75 / 2816, -59 / 1536, -185 / 192] ∧
    (fun i => diagonalCorner (a i) (b i) 1) = ![-43 / 352, -69 / 2816, -47 / 1536, -19 / 64] ∧
    (fun i => continuousCorner (a i) (b i) 1) = ![-2 / 11, -5 / 88, -1 / 16, -1 / 2] ∧
    (fun i => a i + 7 * b i / 2 - 5 / 2) = ![-3 / 22, -1 / 88, -1 / 48, -2 / 3] ∧
    (fun i => a i + 5 * b i / 2 - 2) = ![-2 / 11, -5 / 88, -1 / 16, -1 / 2] ∧
    (fun i => 4 * a i + 17 * b i / 2 - 7) = ![-6 / 11, -4 / 88, -1 / 16, -3 / 2] ∧
    (fun i => a i + 9 * b i / 2 - 3) = ![-1 / 11, 3 / 88, 1 / 48, -5 / 6] ∧
    (fun i => -outerClearance (a i) (b i) / 2) = ![-1 / 11, -1 / 528, 0, 0] := by
  dsimp only
  repeat' apply And.intro
  all_goals
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl <;> norm_num [newVertices, lowClearance, highClearance, lowGcdCorner,
      highGcdCorner, diagonalCorner, continuousCorner, outerClearance, typeIClearanceA,
      typeIClearanceB, pp, nu, max_def, min_def]

/-! ## The retained-block saving -/

/-- The parent and the three nonnegative decreases that produce a subblock. -/
structure SubblockOf (B : Block) (a₀ b₀ : ℝ) : Prop where
  scales : ∃ lam mu d₀ : ℝ, 0 ≤ lam ∧ 0 ≤ mu ∧ 0 ≤ d₀ ∧
    (B.a, B.b, B.p) = shrink a₀ b₀ lam mu d₀

theorem diagonal_parent_corner (B : Block) (hb : ExactBlock B) (a₀ b₀ : ℝ)
    (hsub : SubblockOf B a₀ b₀) :
    diagonalRow B ≤ diagonalCorner a₀ b₀ 1 := by
  rcases hsub.scales with ⟨lam, mu, d₀, hl, hm, hd, heq⟩
  rcases Prod.mk.inj heq with ⟨ha, hp⟩
  rcases Prod.mk.inj hp with ⟨hb', hp'⟩
  have h := common_diagonal_contracts a₀ b₀ lam mu d₀ hm hd
  apply (diagonal_corner_bound B hb).trans
  rw [ha, hb', hp']
  linarith

theorem continuous_parent_corner (B : Block) (hb : ExactBlock B) (a₀ b₀ : ℝ)
    (hsub : SubblockOf B a₀ b₀) :
    continuousRow B ≤ continuousCorner a₀ b₀ 1 := by
  rcases hsub.scales with ⟨lam, mu, d₀, hl, hm, hd, heq⟩
  rcases Prod.mk.inj heq with ⟨ha, hp⟩
  rcases Prod.mk.inj hp with ⟨hb', hp'⟩
  have h := continuous_corner_bound B hb
  unfold continuousCorner at h ⊢
  linarith

theorem high_gcd_parent_corner (B : Block) (hb : ExactBlock B) (hi : High B) (a₀ b₀ : ℝ)
    (hsub : SubblockOf B a₀ b₀) :
    highGcd B ≤ highGcdCorner a₀ b₀ 1 := by
  rcases hsub.scales with ⟨lam, mu, d₀, hl, hm, hd, heq⟩
  rcases Prod.mk.inj heq with ⟨ha, hp⟩
  rcases Prod.mk.inj hp with ⟨hb', hp'⟩
  have h := high_gcd_corner_bound B hb hi
  unfold highGcdCorner nu at h ⊢
  linarith

theorem large_nonunit_parent_corner (B : Block) (hb : ExactBlock B) (hi : High B)
    (a₀ b₀ z ld tol : ℝ) (hparent : closedNew a₀ b₀) (hsub : SubblockOf B a₀ b₀)
    (hz : 0 ≤ z) (htol : tol ≤ 1 / 1760) (hactive : -tol ≤ highLength B)
    (hld : 5 / 88 ≤ ld) :
    highLength B - 2 * z - min ld B.j ≤ -1 / 88 - 2 * z := by
  rcases hsub.scales with ⟨lam, mu, d₀, hl, hm, hd, heq⟩
  rcases Prod.mk.inj heq with ⟨ha, hp⟩
  rcases Prod.mk.inj hp with ⟨hb', hp'⟩
  have ⟨hcorner, _, _, _, hpb, _⟩ := subblock_guard_margins a₀ b₀ lam mu d₀ hparent hl hm hd
  apply large_nonunit_bound B hb hi z ld tol hz htol hactive _ _ hld
  · simpa only [highCorner, ha, hb', hp'] using hcorner
  · simpa only [hb', hp'] using hpb

/-- The retained branches which bound a contribution to the normalized sum. -/
def RetainedRow (row : RowGenerator) (B : Block) (z h lf tol ld : ℝ) : Prop :=
  match row with
  | .typeIZero | .typeIWeil | .outerDiagonal | .outerZero | .diagonal | .continuous => True
  | .oldDensity => logU1 B ≤ 0
  | .oldTail => True
  | .lowLength | .lowGcd => Low B
  | .highGcd => High B
  | .highLength => High B ∧ highLength B < -tol
  | .discardedOmega => High B ∧ -h > highLength B + tol
  | .largeNonunit => High B ∧ -tol ≤ highLength B ∧ 5 / 88 ≤ ld
  | .signedPrimary => High B
  | .signedWithProgression =>
    High B ∧ h ≤ hStar ∧ lf ≤ conductorCut B z tol
  | .inverseTail =>
    High B ∧ hStar ≤ h
  | .conductorFallback =>
    High B ∧ conductorCut B z tol < lf
  | .progressionRatio | .conductorCut | .highDensityGuard | .liftGuard
  | .depthGuard | .omegaGuard | .smallHeckeGuard => False

/-- The budget and the independent tolerance in the layer size. -/
structure SavingTolerance (a b tol padOmega : ℝ) : Prop where
  tol_pos : 0 < tol
  tol_cap : tol ≤ 1 / 2640
  low : tol ≤ lowClearance a b
  high : tol ≤ highClearance b
  outer : tol ≤ 2 * outerClearance a b
  omega_nonneg : 0 ≤ padOmega
  omega_le : padOmega ≤ 1 / 88

theorem saving_tolerance_from_parent (a b padOmega : ℝ) (h : directedNew a b)
    (hpad : 0 ≤ padOmega) (homega : padOmega ≤ 1 / 88) :
    SavingTolerance a b (savingBudget a b / 2) padOmega := by
  have hp := saving_budget_pos a b h
  rcases saving_budget_clearances a b with ⟨hlow, hhigh, houter, hcap⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, hpad, homega⟩

theorem active_parent_lift (B : Block) (hb : ExactBlock B) (hi : High B)
    (a₀ b₀ tol : ℝ) (hsub : SubblockOf B a₀ b₀)
    (hactive : -tol ≤ highLength B) :
    lowClearance a₀ b₀ - tol / 2 ≤ B.t - B.S - B.G - 2 * B.j := by
  rcases hsub.scales with ⟨lam, mu, d₀, hl, hm, hd, heq⟩
  rcases Prod.mk.inj heq with ⟨ha, hp⟩
  rcases Prod.mk.inj hp with ⟨hb', hp'⟩
  have h := (subblock_main_clearances a₀ b₀ lam mu d₀ hl hm hd).1
  rw [← ha, ← hb', ← hp'] at h
  linarith [active_integer_lift B hb hi]

theorem cutoff_clearance_identity (B : Block) :
    min (typeIClearanceB B.a B.b B.p) (typeIClearanceA B.a B.b B.p) =
      rOpt B - cStar B := by
  unfold typeIClearanceB typeIClearanceA rOpt cStar
  rcases le_total (B.b / 3) ((B.p - 2 * B.a + B.b) / 3) with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]
    ring
  · rw [min_eq_right h, min_eq_right (by linarith)]
    ring

theorem subblock_nonzero_frequency_guard (B : Block) (a₀ b₀ pad : ℝ)
    (hsub : SubblockOf B a₀ b₀) (hj : 0 ≤ B.j) (hfreq : B.j ≤ cStar B + pad)
    (hpad : pad < outerClearance a₀ b₀) :
    B.j < rOpt B ∧ 0 < rOpt B := by
  rcases hsub.scales with ⟨lam, mu, d₀, hl, hm, hd, heq⟩
  rcases Prod.mk.inj heq with ⟨ha, hp⟩
  rcases Prod.mk.inj hp with ⟨hb', hp'⟩
  have h := (subblock_main_clearances a₀ b₀ lam mu d₀ hl hm hd).2.2
  rw [← ha, ← hb', ← hp', cutoff_clearance_identity] at h
  exact nonzero_frequency_guard B.j (rOpt B) (outerClearance a₀ b₀) pad hj
    (by linarith) hpad

private theorem diagonal_near_scale (a b p a' b' p' delta : ℝ)
    (ha : |a - a'| ≤ delta) (hb : |b - b'| ≤ delta) (hp : |p - p'| ≤ delta) :
    diagonalCorner a b p ≤ diagonalCorner a' b' p' + 8 * delta := by
  rcases abs_le.mp ha with ⟨hal, hau⟩
  rcases abs_le.mp hb with ⟨hbl, hbu⟩
  rcases abs_le.mp hp with ⟨hpl, hpu⟩
  have hδ : 0 ≤ delta := (abs_nonneg _).trans ha
  have hpp := pp_add_of_nonneg (p' / 2 - b') (3 * delta / 2) (by linarith)
  have hpp' : pp (p / 2 - b) ≤ pp ((p' / 2 - b') + 3 * delta / 2) :=
    max_le_max (by linarith) le_rfl
  unfold diagonalCorner nu
  linarith

/-- The common corner estimate, also for a ledger whose three scales have
moved a little during endpoint repair. -/
theorem retained_row_bound_near_subblock (row : RowGenerator) (B A : Block)
    (a₀ b₀ z h lf tol padOmega ld delta : ℝ)
    (hparent : closedNew a₀ b₀) (hsub : SubblockOf A a₀ b₀) (hb : ExactBlock B)
    (haδ : |B.a - A.a| ≤ delta) (hbδ : |B.b - A.b| ≤ delta) (hpδ : |B.p - A.p| ≤ delta)
    (hδ : 0 ≤ delta) (hsmallδ : delta ≤ 1 / 1000000)
    (hz : 0 ≤ z) (htol : SavingTolerance a₀ b₀ (tol + 16 * delta) padOmega)
    (hrow : RetainedRow row B z h lf tol ld) :
    rowGeneratorValue row B z h lf tol ld ≤ -tol := by
  rcases hsub.scales with ⟨lam, mu, d₀, hlam, hmu, hd, heq⟩
  rcases Prod.mk.inj heq with ⟨ha, hp⟩
  rcases Prod.mk.inj hp with ⟨hb', hp'⟩
  have ⟨hlow, hhigh, houter⟩ := subblock_main_clearances a₀ b₀ lam mu d₀ hlam hmu hd
  have ⟨hcorner, hdepth, _, _, hpb, _⟩ :=
    subblock_guard_margins a₀ b₀ lam mu d₀ hparent hlam hmu hd
  have ⟨hgcl, hgch, hdg, hcont, heh, hel⟩ :=
    fixed_subblock_row_margins a₀ b₀ lam mu d₀ hparent hlam hmu hd
  have ⟨hinv, hprog⟩ := subblock_glue_margins a₀ b₀ lam mu d₀ hparent hlam hmu hd
  simp only [← ha, ← hb', ← hp'] at hlow hhigh houter hcorner hdepth hpb hgcl hgch hdg hcont hel heh hinv hprog
  rcases abs_le.mp haδ with ⟨hal, hau⟩
  rcases abs_le.mp hbδ with ⟨hbl, hbu⟩
  rcases abs_le.mp hpδ with ⟨hpl, hpu⟩
  have hpa : B.a - B.p ≤ -1 / 3 + 2 * delta := by
    have hh := (elementary_parent_margins a₀ b₀ hparent).2
    linarith
  have hcap : tol ≤ 1 / 2640 := by linarith [htol.tol_cap]
  have hR : tol ≤ 2 * (rOpt B - cStar B) := by
    rw [← cutoff_clearance_identity]
    have hB := (le_min_iff.mp houter).1
    have hA := (le_min_iff.mp houter).2
    have hb' : tol ≤ 2 * typeIClearanceB B.a B.b B.p := by
      unfold typeIClearanceB at hB ⊢
      linarith [htol.outer]
    have ha' : tol ≤ 2 * typeIClearanceA B.a B.b B.p := by
      unfold typeIClearanceA at hA ⊢
      linarith [htol.outer]
    rcases le_total (typeIClearanceB B.a B.b B.p) (typeIClearanceA B.a B.b B.p) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have ⟨e₀, e₁, ed, ez⟩ := elementary_row_bounds B.a B.b B.p B.j B.t hb.j_le hb.ropt_le_t
  change B.j + rOpt B + B.a / 2 - B.b ≤ (cStar B - rOpt B) / 2 at e₁
  change _ ≤ (cStar B - rOpt B) / 2 at ed
  change _ ≤ (cStar B - rOpt B) / 2 + (B.a - B.p) / 2 at ez
  have hD := (diagonal_corner_bound B hb).trans (diagonal_near_scale
    B.a B.b B.p A.a A.b A.p delta haδ hbδ hpδ)
  have hcB : highCorner B ≤ 4 / 88 + 14 * delta := by unfold highCorner; linarith
  cases row <;> dsimp [rowGeneratorValue, RetainedRow] at hrow ⊢
  case typeIZero => linarith
  case typeIWeil => linarith
  case outerDiagonal => linarith
  case outerZero => linarith
  case diagonal => linarith
  case continuous =>
    have hh := continuous_corner_bound B hb
    unfold continuousCorner at hh hcont
    linarith
  case oldDensity =>
    have id : oldDensity B = diagonalRow B + logU1 B := by
      unfold oldDensity diagonalRow logU1
      ring
    linarith
  case oldTail =>
    rcases le_total 0 (logU1 B) with hu | hu
    · rcases high_or_low B with hi | lo
      · linarith [large_e_high B hb hi hu]
      · linarith [large_e_low B hb lo hu]
    · unfold oldTail
      linarith
  case lowLength => linarith [low_length B hb hrow, htol.low]
  case highLength => exact hrow.2.le
  case lowGcd =>
    have hh := low_gcd_corner_bound B hb hrow
    unfold lowGcdCorner nu at hh hgcl
    linarith
  case highGcd =>
    have hh := high_gcd_corner_bound B hb hrow
    unfold highGcdCorner nu at hh hgch
    linarith
  case largeNonunit =>
    obtain ⟨hi, ha', hld⟩ := hrow
    have hbudget := active_deficit_budget B hb hi
    have htn := (block_losses_nonnegative B hb).2.1
    have hj := (active_endpoint_losses_with_corner_pad B hb hi tol (14 * delta) ha' hcB).1
    have hj' := (le_div_iff₀ (by norm_num [nu] : 0 < 5 - 2 * nu)).1 hj
    unfold nu lossJ cStar at hj'
    unfold highCorner at hbudget
    unfold highCorner at hcB
    have hm : 5 / 88 ≤ min ld B.j := le_min hld (by linarith [hb.S_nonneg, hb.G_nonneg])
    linarith [hb.S_nonneg, hb.G_nonneg]
  case discardedOmega => linarith [hrow.2]
  case signedPrimary => linarith [signed_primary B hb hrow z hz, htol.high]
  case signedWithProgression =>
    obtain ⟨hi, hh, hc⟩ := hrow
    have H := signed_progression_algebra B hb hi z h lf tol hc
    have hratio : logProgressionRatio B z h lf ≤ 0 := by
      linarith [hb.S_nonneg, hb.G_nonneg, hb.U_nonneg, hb.Vd_nonneg, hb.RM_nonneg]
    linarith [signed_primary B hb hi z hz, htol.high]
  case inverseTail =>
    exact (inverse_tail_algebra B hb hrow.1 z h hz).trans (by linarith [hrow.2])
  case conductorFallback =>
    have hc := hrow.2
    unfold conductorCut at hc
    unfold conductorFallbackRow
    linarith

theorem retained_exact_row_bound (row : RowGenerator) (B : Block)
    (a₀ b₀ z h lf tol padOmega ld : ℝ)
    (hparent : closedNew a₀ b₀) (hsub : SubblockOf B a₀ b₀) (hb : ExactBlock B)
    (hz : 0 ≤ z) (htol : SavingTolerance a₀ b₀ tol padOmega)
    (hrow : RetainedRow row B z h lf tol ld) :
    rowGeneratorValue row B z h lf tol ld ≤ -tol := by
  have ht : SavingTolerance a₀ b₀ (tol + 16 * 0) padOmega := by simpa using htol
  exact retained_row_bound_near_subblock row B B a₀ b₀ z h lf tol padOmega ld 0
    hparent hsub hb (by simp) (by simp) (by simp) le_rfl (by norm_num) hz ht hrow

theorem retained_ideal_saving (row : RowGenerator) (B : Block)
    (a₀ b₀ z h lf padOmega ld E : ℝ) (hparent : directedNew a₀ b₀)
    (hsub : SubblockOf B a₀ b₀) (hb : ExactBlock B) (hz : 0 ≤ z)
    (hpad : 0 ≤ padOmega) (homega : padOmega ≤ 1 / 88)
    (hrow : RetainedRow row B z h lf (savingBudget a₀ b₀ / 2) ld)
    (hE : 4 * E ≤ rowGeneratorValue row B z h lf (savingBudget a₀ b₀ / 2) ld) :
    E ≤ -savingBudget a₀ b₀ / 8 := by
  have hr := retained_exact_row_bound row B a₀ b₀ z h lf (savingBudget a₀ b₀ / 2) padOmega ld
    (directedNew_closed hparent) hsub hb hz
    (saving_tolerance_from_parent a₀ b₀ padOmega hparent hpad homega) hrow
  linarith

theorem equal_inward_strip_saving (row : RowGenerator) (B : Block)
    (theta eta z h lf padOmega ld E : ℝ)
    (htl : 13 / 24 ≤ theta) (htu : theta ≤ 6 / 11)
    (he : 0 < eta) (heu : eta ≤ 1 / 10 ^ 5)
    (hsub : SubblockOf B (9 / 8 - theta - eta) (theta - eta))
    (hb : ExactBlock B) (hz : 0 ≤ z) (hpad : 0 ≤ padOmega) (homega : padOmega ≤ 1 / 88)
    (hrow : RetainedRow row B z h lf (4 * eta) ld)
    (hE : 4 * E ≤ rowGeneratorValue row B z h lf (4 * eta) ld) :
    E ≤ -eta := by
  have hd := equal_inward_strip_mem theta eta htl htu he heu
  have ⟨hl, hh, ho⟩ := inward_strip_clearances theta eta htl htu heu
  have ht : SavingTolerance (9 / 8 - theta - eta) (theta - eta) (4 * eta) padOmega :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, hpad, homega⟩
  have hr := retained_exact_row_bound row B _ _ z h lf (4 * eta) padOmega ld
    (directedNew_closed hd) hsub hb hz ht hrow
  linarith

private theorem row_slope_add {ι : Type} (x y : RowExpr ι) :
    (x + y).slope = x.slope + y.slope := rfl

private theorem row_slope_sub {ι : Type} (x y : RowExpr ι) :
    (x - y).slope = x.slope + y.slope := by
  change x.slope + |(-1 : ℝ)| * y.slope = _
  simp

private theorem row_slope_scale {ι : Type} (c : ℝ) (x : RowExpr ι) :
    (c * x).slope = |c| * x.slope := rfl
theorem row_generator_slope_bound (r : RowGenerator) : (rowGeneratorExpr r).slope ≤ 128 := by
  cases r <;> norm_num [rowGeneratorExpr, RowExpr.slope, row_slope_add, row_slope_sub,
    row_slope_scale, nu, s0, max_def]

private theorem padded_row_saving (row : RowGenerator) (B : Block)
    (a₀ b₀ z h lf padOmega ld E pad tol : ℝ) (hparent : closedNew a₀ b₀)
    (hsub : SubblockOf B a₀ b₀) (hb : PaddedBlock B pad) (hz : 0 ≤ z)
    (hsmall : 12 * pad ≤ 1 / 1000000)
    (ht : SavingTolerance a₀ b₀ (tol + 30 * pad + 16 * (12 * pad)) padOmega)
    (hrow : RetainedRow row B z h lf tol ld)
    (hE : 4 * E ≤ rowGeneratorValue row B z h lf tol ld) :
    E ≤ -(tol - 128 * (12 * pad)) / 4 := by
  let C := exactRepresentative B pad
  let delta := 12 * pad
  let tol' := tol + 30 * pad
  have hp := hb.pad_nonneg
  have hδ : 0 ≤ delta := by dsimp [delta]; linarith
  have hh := exact_representative_distance B z h lf tol' ld pad hp
  have ha : |C.a - B.a| ≤ delta := by
    simpa only [C, delta, blockRowValues, abs_sub_comm] using hh .a
  have hb' : |C.b - B.b| ≤ delta := by
    simpa only [C, delta, blockRowValues, abs_sub_comm] using hh .b
  have hc : |C.p - B.p| ≤ delta := by
    simpa only [C, delta, blockRowValues, abs_sub_comm] using hh .p
  have ⟨hhi, hlo⟩ := exact_representative_density B pad hp
  have hcert (r : RowGenerator) (hR : RetainedRow r C z h lf tol' ld)
      (hEB : 4 * E ≤ rowGeneratorValue r B z h lf tol' ld) :
      E ≤ -(tol - 128 * (12 * pad)) / 4 := by
    have hC := retained_row_bound_near_subblock r C B a₀ b₀ z h lf tol' padOmega ld delta
      hparent hsub (exact_representative_block B pad hb)
      ha hb' hc hδ hsmall hz ht hR
    have hclose := (abs_le.mp (exact_representative_row_padding r B z h lf tol' ld pad hp)).2
    have hcost := mul_le_mul_of_nonneg_right (row_generator_slope_bound r) hδ
    change rowGeneratorValue r B z h lf tol' ld - rowGeneratorValue r C z h lf tol' ld ≤
      (rowGeneratorExpr r).slope * delta at hclose
    dsimp [tol', delta] at hC hclose hcost hEB
    linarith
  cases row <;> dsimp only [RetainedRow, rowGeneratorValue] at hrow hE
  case typeIZero => exact hcert .typeIZero trivial hE
  case typeIWeil => exact hcert .typeIWeil trivial hE
  case outerDiagonal => exact hcert .outerDiagonal trivial hE
  case outerZero => exact hcert .outerZero trivial hE
  case diagonal => exact hcert .diagonal trivial hE
  case continuous => exact hcert .continuous trivial hE
  case oldTail => exact hcert .oldTail trivial hE
  case oldDensity =>
    have id : oldDensity B = diagonalRow B + logU1 B := by
      unfold oldDensity diagonalRow logU1
      ring
    exact hcert .diagonal trivial (by dsimp [rowGeneratorValue]; linarith)
  case lowLength => exact hcert .lowLength (hlo.mpr hrow) hE
  case lowGcd => exact hcert .lowGcd (hlo.mpr hrow) hE
  case highGcd => exact hcert .highGcd (hhi.mpr hrow) hE
  case highLength =>
    have hh := hrow.2
    linarith
  case discardedOmega =>
    have hh := hrow.2
    linarith
  case largeNonunit =>
    have ⟨hi, ha', hld⟩ := hrow
    have hact := (exact_representative_high_length B pad hp hi).1
    exact hcert .largeNonunit ⟨hhi.mpr hi, by dsimp [C, tol']; linarith, hld⟩ hE
  case signedPrimary => exact hcert .signedPrimary (hhi.mpr hrow) hE
  case signedWithProgression =>
    have ⟨hi, hh', hcut⟩ := hrow
    exact hcert .signedWithProgression
      ⟨hhi.mpr hi, hh', exact_representative_conductor_near B z lf tol pad hp hi hcut⟩ hE
  case inverseTail => exact hcert .inverseTail ⟨hhi.mpr hrow.1, hrow.2⟩ hE
  case conductorFallback =>
    have hcut := hrow.2
    unfold conductorCut at hcut
    unfold conductorFallbackRow at hE
    linarith

/-- Allow enough room for the exact representative and its row error.
The tolerance is measured in the fourfold row. -/
def paddedTolerance (a b pad : ℝ) : ℝ := savingBudget a b / 2 + 128 * (12 * pad)

theorem retained_block_saving (row : RowGenerator) (B : Block)
    (a₀ b₀ z h lf padOmega ld E pad : ℝ) (hparent : directedNew a₀ b₀)
    (hsub : SubblockOf B a₀ b₀) (hb : PaddedBlock B pad)
    (hz : 0 ≤ z) (hpad : 0 ≤ padOmega) (homega : padOmega ≤ 1 / 88)
    (hbudget : 228 * (12 * pad) ≤ savingBudget a₀ b₀ / 6)
    (hrow : RetainedRow row B z h lf (paddedTolerance a₀ b₀ pad) ld)
    (hE : 4 * E ≤ rowGeneratorValue row B z h lf (paddedTolerance a₀ b₀ pad) ld) :
    E ≤ -savingBudget a₀ b₀ / 8 := by
  have hp := hb.pad_nonneg
  have hm := saving_budget_pos a₀ b₀ hparent
  rcases saving_budget_clearances a₀ b₀ with ⟨hlow, hhigh, houter, hcap⟩
  have hsmall : 12 * pad ≤ 1 / 1000000 := by linarith
  have ht : SavingTolerance a₀ b₀ (paddedTolerance a₀ b₀ pad + 30 * pad + 16 * (12 * pad)) padOmega := by
    unfold paddedTolerance
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, hpad, homega⟩
  have hh := padded_row_saving row B a₀ b₀ z h lf padOmega ld E pad
    (paddedTolerance a₀ b₀ pad) (directedNew_closed hparent) hsub hb hz hsmall ht hrow hE
  unfold paddedTolerance at hh
  linarith

theorem equal_inward_strip_padded_saving (row : RowGenerator) (B : Block)
    (theta eta z h lf padOmega ld E pad : ℝ)
    (htl : 13 / 24 ≤ theta) (htu : theta ≤ 6 / 11)
    (he : 0 < eta) (heu : eta ≤ 1 / 10 ^ 5)
    (hsub : SubblockOf B (9 / 8 - theta - eta) (theta - eta))
    (hb : PaddedBlock B pad) (hz : 0 ≤ z) (hpad : 0 ≤ padOmega) (homega : padOmega ≤ 1 / 88)
    (hbudget : 228 * (12 * pad) ≤ eta / 2)
    (hrow : RetainedRow row B z h lf (4 * eta + 128 * (12 * pad)) ld)
    (hE : 4 * E ≤ rowGeneratorValue row B z h lf (4 * eta + 128 * (12 * pad)) ld) :
    E ≤ -eta := by
  have hparent := directedNew_closed (equal_inward_strip_mem theta eta htl htu he heu)
  have ⟨hl, hh, ho⟩ := inward_strip_clearances theta eta htl htu heu
  have hp := hb.pad_nonneg
  have hsmall : 12 * pad ≤ 1 / 1000000 := by linarith
  have ht : SavingTolerance (9 / 8 - theta - eta) (theta - eta)
      ((4 * eta + 128 * (12 * pad)) + 30 * pad + 16 * (12 * pad)) padOmega :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, hpad, homega⟩
  have hsave := padded_row_saving row B _ _ z h lf padOmega ld E pad
    (4 * eta + 128 * (12 * pad)) hparent hsub hb hz hsmall ht hrow hE
  linarith

/-! ## Retained-layer guards -/

/-- The same parent budget supplies lift, Hecke and physical length clearances
for a retained packet. -/
theorem retained_packet_clearances (B : Block) (hb : ExactBlock B) (hi : High B)
    (a₀ b₀ z h tol padOmega ld1 ld2 : ℝ)
    (hparent : closedNew a₀ b₀) (hsub : SubblockOf B a₀ b₀)
    (htol : SavingTolerance a₀ b₀ tol padOmega)
    (hz : 0 ≤ z) (he : 4 * z ≤ logU1 B) (ha' : -tol ≤ highLength B)
    (homega : RetainedOmega B h padOmega) (hs : SmallNonunits ld1 ld2) :
    0 < B.t - B.S - B.G - 2 * B.j ∧ 0 ≤ logU1 B - 2 * z ∧
      PhysicalLength B h ld1 ld2 := by
  have hlift := active_parent_lift B hb hi a₀ b₀ tol hsub ha'
  rcases hsub.scales with ⟨lam, mu, d₀, hl, hm, hd, heq⟩
  rcases Prod.mk.inj heq with ⟨ha, hp⟩
  rcases Prod.mk.inj hp with ⟨hb', hp'⟩
  have ⟨hcorner, hdepth, _, _, _, _⟩ := subblock_guard_margins a₀ b₀ lam mu d₀ hparent hl hm hd
  simp only [← ha, ← hb', ← hp'] at hcorner hdepth
  have hphys := small_nonunits_physical_length B hb hi h tol padOmega ld1 ld2
    htol.tol_pos.le htol.omega_nonneg ha' hcorner hdepth homega hs
    (by linarith [htol.tol_cap, htol.omega_le])
  exact ⟨by linarith [htol.tol_pos, htol.low], hecke_small_log_nonnegative B z hz he, hphys⟩

theorem progression_switch_clearance (B : Block) (hb : ExactBlock B) (hi : High B)
    (a₀ b₀ z h lf tol : ℝ) (hparent : closedNew a₀ b₀) (hsub : SubblockOf B a₀ b₀)
    (htol : tol ≤ 1 / 3520) (hz : 0 ≤ z) (hh : h ≤ hStar)
    (hcut : lf ≤ conductorCut B z tol) :
    logProgressionRatio B z h lf ≤ -1 / 1760 := by
  rcases hsub.scales with ⟨lam, mu, d₀, hl, hm, hd, heq⟩
  rcases Prod.mk.inj heq with ⟨ha, hp⟩
  rcases Prod.mk.inj hp with ⟨hb', hp'⟩
  have hmarg := (subblock_glue_margins a₀ b₀ lam mu d₀ hparent hl hm hd).2
  simp only [← ha, ← hb', ← hp'] at hmarg
  linarith [signed_progression_algebra B hb hi z h lf tol hcut,
    hb.S_nonneg, hb.G_nonneg, hb.U_nonneg, hb.Vd_nonneg, hb.RM_nonneg]

theorem padded_packet_clearances (B : Block) (pad : ℝ) (hb : PaddedBlock B pad) (hi : High B)
    (a₀ b₀ z h tol padOmega ld1 ld2 : ℝ)
    (hparent : closedNew a₀ b₀) (hsub : SubblockOf B a₀ b₀)
    (htol : SavingTolerance a₀ b₀ tol padOmega) (hp : pad ≤ 1 / 1000000)
    (hlowpad : tol / 2 + 69 * pad < lowClearance a₀ b₀)
    (hz : 0 ≤ z) (he : 4 * z ≤ logU1 B) (ha' : -tol ≤ highLength B)
    (homega : RetainedOmega B h padOmega) (hs : SmallNonunits ld1 ld2) :
    0 < B.t - B.S - B.G - 2 * B.j ∧ 0 ≤ logU1 B - 2 * z ∧
      PhysicalLength B h ld1 ld2 := by
  let C := exactRepresentative B pad
  have hpad := hb.pad_nonneg
  have hc := exact_representative_block B pad hb
  have hhi := (exact_representative_density B pad hpad).1.mpr hi
  have hlen := (exact_representative_high_length B pad hpad hi).1
  change highLength B - 30 * pad ≤ highLength C at hlen
  rcases hsub.scales with ⟨lam, mu, d₀, hl, hm, hd, heq⟩
  rcases Prod.mk.inj heq with ⟨ha, hpb⟩
  rcases Prod.mk.inj hpb with ⟨hb', hp'⟩
  have hL := (subblock_main_clearances a₀ b₀ lam mu d₀ hl hm hd).1
  have ⟨hcorner, hdepth, _, _, _, _⟩ := subblock_guard_margins a₀ b₀ lam mu d₀ hparent hl hm hd
  simp only [← ha, ← hb', ← hp'] at hL hcorner hdepth
  have hlift := active_integer_lift C hc hhi
  have hcornerC : highCorner C ≤ 4 / 88 + 58 * pad := by
    dsimp [highCorner, C, exactRepresentative]
    linarith
  have haC : -(tol + 30 * pad) ≤ highLength C := by linarith
  have hx := (active_endpoint_losses_with_corner_pad C hc hhi (tol + 30 * pad)
    (58 * pad) haC hcornerC).2
  unfold nu at hx
  have hx' := (le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 2 * (7 / 64))).1 hx
  have hf := active_fibre_length C hc hhi
  change 4 * (B.p + 6 * pad) - 2 * (B.a + 7 * pad) - 5 * (B.b + 12 * pad) -
    2 * nu * lossX C ≤ depthRatio B - highLength C at hf
  unfold nu at hf
  have hphys : 5 / 88 < depthRatio B + h := by
    unfold RetainedOmega at homega
    rcases le_total 0 (highLength B) with hr | hr
    · rw [pp, max_eq_left hr] at homega
      linarith [htol.tol_cap, htol.omega_le]
    · rw [pp, max_eq_right hr] at homega
      linarith [htol.tol_cap, htol.omega_le]
  change 9 * (B.p + 6 * pad) / 2 - 4 * (B.a + 7 * pad + (B.b + 12 * pad)) +
    highLength C / 2 ≤ B.t + 5 * pad - B.S - B.G - 2 * B.j at hlift
  exact ⟨by linarith, hecke_small_log_nonnegative B z hz he,
    ⟨hs.2.1.trans hphys, hs.2.2.2.trans hphys⟩⟩

/-! ## Shifted phases and inverse indices -/

-- These identities use the same normalization as the four-ninths certificate.
theorem poisson_frequency_relabel (m m' c d₀ j₁ j₂ d₀inv : ℤ)
    (hinv : d₀inv * d₀ ≡ 1 [ZMOD c]) :
    (c * j₁ - m * d₀inv) * (-d₀) ≡ m [ZMOD c] ∧
      m' * d₀ - c * j₂ ≡ -(m' * (-d₀)) [ZMOD c] := by
  have hmul : m * (d₀inv * d₀) ≡ m * 1 [ZMOD c] := hinv.mul_left m
  constructor
  · apply Int.ModEq.trans _ (by simpa using hmul : m * (d₀inv * d₀) ≡ m [ZMOD c])
    exact Int.modEq_iff_dvd.mpr ⟨j₁ * d₀, by ring⟩
  · exact Int.modEq_iff_dvd.mpr ⟨j₂, by ring⟩

/-- Product restriction (10) for the inverse-free Poisson congruences,
including at non-unit values of the two input indices. -/
theorem poisson_product_dvd (m m' c d r s : ℤ)
    (hunit : d.gcd c = 1)
    (hr : r * d ≡ m [ZMOD c]) (hs : s ≡ -(m' * d) [ZMOD c]) :
    c * (Int.gcd (Int.gcd m m' : ℤ) c : ℤ) ∣ r * s + m * m' := by
  let g : ℤ := Int.gcd (Int.gcd m m' : ℤ) c
  change c * g ∣ r * s + m * m'
  have hgPair : g ∣ (Int.gcd m m' : ℤ) := Int.gcd_dvd_left _ _
  have hgC : g ∣ c := Int.gcd_dvd_right _ _
  have hgM : g ∣ m := hgPair.trans (Int.gcd_dvd_left _ _)
  have hgM' : g ∣ m' := hgPair.trans (Int.gcd_dvd_right _ _)
  have hgD : g.gcd d = 1 := by
    apply Nat.dvd_one.mp
    simpa [Int.gcd_comm c d, hunit] using (Int.gcd_dvd_gcd_of_dvd_left d hgC)
  have hgR : g ∣ r := by
    apply Int.dvd_of_dvd_mul_left_of_gcd_one _ hgD
    simpa using Int.dvd_sub hgM (hgC.trans hr.dvd)
  have hs' : c ∣ s + m' * d := by
    convert hs.symm.dvd using 1
    ring
  have h₁ : c * g ∣ r * (s + m' * d) := by
    rw [mul_comm r]
    exact mul_dvd_mul hs' hgR
  have h₂ : c * g ∣ m' * (m - r * d) := by
    rw [mul_comm m']
    exact mul_dvd_mul hr.dvd hgM'
  convert Int.dvd_add h₁ h₂ using 1
  ring

/-- The Poisson product in (10) is nonzero in case B. -/
theorem poisson_frequencies_ne_zero (m m' c d r s : ℤ)
    (hm : 0 < m) (hmc : m < c) (hm' : 0 < m') (hm'c : m' < c)
    (hunit : d.gcd c = 1)
    (hr : r * d ≡ m [ZMOD c]) (hs : s ≡ -(m' * d) [ZMOD c]) :
    r ≠ 0 ∧ s ≠ 0 ∧ r * s ≠ 0 := by
  have hr₀ : r ≠ 0 := by
    intro h
    have hc : c ∣ m := by simpa [h] using hr.dvd
    exact (not_le_of_gt hmc) (Int.le_of_dvd hm hc)
  have hs₀ : s ≠ 0 := by
    intro h
    have hc : c ∣ m' * d := by simpa [h] using hs.dvd
    have hc' : c ∣ m' := Int.dvd_of_dvd_mul_left_of_gcd_one hc (by simpa [Int.gcd_comm] using hunit)
    exact (not_le_of_gt hm'c) (Int.le_of_dvd hm' hc')
  exact ⟨hr₀, hs₀, mul_ne_zero hr₀ hs₀⟩

/-- Completing the square at the translated stationary point in (12). -/
theorem stationary_complete_square (σ w M₁ rShift sShift : ℝ) (hs : sShift ≠ 0)
    (hσ : σ ^ 2 = 1) :
    let w₀ := -σ * M₁ / sShift
    2 * σ * M₁ * w - rShift + sShift * w ^ 2 =
      sShift * (w - w₀) ^ 2 - (rShift * sShift + M₁ ^ 2) / sShift := by
  dsimp only
  field_simp [hs]
  linear_combination -M₁ ^ 2 * hσ

/-- The shifted loss of stationarity expressed through the product frequency. -/
theorem translated_frequency_identity (r s shift c z M₁ : ℝ) (hs : s ≠ 0)
    (hshift : s ≠ shift) (hc : c ≠ 0) (hr : r = (c * z - M₁ ^ 2) / s) :
    (r - shift) * (s - shift) + M₁ ^ 2 =
      c * (s - shift) / s * (z - shift / c * (s - M₁ ^ 2 / (s - shift))) := by
  rw [hr]
  field_simp [hs, sub_ne_zero.mpr hshift, hc]
  ring

/-! ## Finite Möbius and zero-frequency normalizations (§§2, 8) -/

/-- The short Möbius factor in the Type I/II split, with its sharp cutoff. -/
def shortMoebius (R : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≤ R then ArithmeticFunction.moebius n else 0, by simp⟩

/-- Multiplication of arithmetic functions is Dirichlet convolution, so the
factor `ArithmeticFunction.zeta` is the divisor-sum kernel. -/
theorem moebius_type_split (R : ℕ) :
    let μ : ArithmeticFunction ℤ := ArithmeticFunction.moebius
    let ζ : ArithmeticFunction ℤ := ArithmeticFunction.zeta
    let μs := shortMoebius R
    let μl := μ - μs
    μl * μl * ζ = μ - 2 * μs + μs * μs * ζ := by
  dsimp only
  let μ : ArithmeticFunction ℤ := ArithmeticFunction.moebius
  let ζ : ArithmeticFunction ℤ := ArithmeticFunction.zeta
  let μs := shortMoebius R
  change (μ - μs) * (μ - μs) * ζ = μ - 2 * μs + μs * μs * ζ
  have hμζ : μ * ζ = 1 := ArithmeticFunction.moebius_mul_coe_zeta
  calc
    _ = μ * (μ * ζ) - 2 * μs * (μ * ζ) + μs * μs * ζ := by ring
    _ = _ := by rw [hμζ, mul_one, mul_one]

/-- After extracting the common factor of the two original divisor variables,
only its squarefree part and the two independent coprimality masks are needed. -/
theorem moebius_common_factor (d v w : ℕ) :
    ArithmeticFunction.moebius (d * v) * ArithmeticFunction.moebius (d * w) =
      if Squarefree d ∧ d.Coprime v ∧ d.Coprime w
      then ArithmeticFunction.moebius v * ArithmeticFunction.moebius w else 0 := by
  classical
  by_cases hd : Squarefree d
  · by_cases hv : d.Coprime v
    · by_cases hw : d.Coprime w
      · have hmask : Squarefree d ∧ d.Coprime v ∧ d.Coprime w := ⟨hd, hv, hw⟩
        rw [ite_eq_left hmask, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hv,
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hw]
        have hsq : ArithmeticFunction.moebius d ^ 2 = 1 := by
          rw [← sq_abs, ArithmeticFunction.abs_moebius_eq_one_of_squarefree hd]
          norm_num
        calc
          _ = ArithmeticFunction.moebius d ^ 2 *
            (ArithmeticFunction.moebius v * ArithmeticFunction.moebius w) := by ring
          _ = _ := by rw [hsq, one_mul]
      · have hzero : ArithmeticFunction.moebius (d * w) = 0 :=
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree
            (fun hs => hw (Nat.coprime_of_squarefree_mul hs))
        simp [hw, hzero]
    · have hzero : ArithmeticFunction.moebius (d * v) = 0 :=
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree
          (fun hs => hv (Nat.coprime_of_squarefree_mul hs))
      simp [hv, hzero]
  · have hzero : ArithmeticFunction.moebius (d * v) = 0 :=
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree (fun hs => hd hs.of_mul_left)
    simp [hd, hzero]

open scoped BigOperators

/-- The four local choices in the zero-frequency Dirichlet series. Powers
greater than one are excluded by the Möbius coefficients. -/
theorem zero_mode_prime_factor (p N : ℕ) (hp : p.Prime) (X Y : ℚ) :
    (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2,
      ((ArithmeticFunction.moebius (p ^ i) : ℤ) : ℚ) *
      ((ArithmeticFunction.moebius (p ^ j) : ℤ) : ℚ) *
      (if p ^ min i j ∣ N then ((p ^ min i j : ℕ) : ℚ) else 0) * X ^ i * Y ^ j) =
      1 - X - Y + (if p ∣ N then (p : ℚ) else 0) * X * Y := by
  simp [Finset.sum_range_succ, ArithmeticFunction.moebius_apply_prime hp]
  ring

/-- Algebraic extraction of the two reciprocal-zeta factors at one prime. -/
theorem zero_mode_euler_extraction (p N : ℕ) (X Y : ℚ) (hX : X ≠ 1) (hY : Y ≠ 1) :
    let m : ℚ := if p ∣ N then (p : ℚ) else 0
    (1 - X - Y + m * X * Y) / ((1 - X) * (1 - Y)) =
      1 + (m - 1) * X * Y / ((1 - X) * (1 - Y)) := by
  dsimp only
  have hx : 1 - X ≠ 0 := sub_ne_zero.mpr (Ne.symm hX)
  have hy : 1 - Y ≠ 0 := sub_ne_zero.mpr (Ne.symm hY)
  field_simp
  ring

/-- The normalized local factors at `s = t = 0) give the two rational factors
in the singular series. -/
theorem singular_series_prime_factor (p N : ℕ) (hp : p.Prime) :
    let X : ℚ := 1 / (p : ℚ)
    (1 - X - X + (if p ∣ N then (p : ℚ) else 0) * X * X) / ((1 - X) * (1 - X)) =
      if p ∣ N then (1 - X)⁻¹ else 1 - 1 / ((p : ℚ) - 1) ^ 2 := by
  dsimp only
  have hp' : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have h0 : (p : ℚ) ≠ 0 := by linarith
  have h1 : (p : ℚ) - 1 ≠ 0 := by linarith
  by_cases hdiv : p ∣ N <;> simp only [hdiv, ite_true, ite_false, zero_mul, add_zero]
  all_goals
    field_simp
    ring

/-- At the prime 2, the factor outside the support of an odd `N` vanishes. -/
theorem singular_series_odd_factor (N : ℕ) (hN : Odd N) :
    let X : ℚ := 1 / 2
    (1 - X - X + (if 2 ∣ N then (2 : ℚ) else 0) * X * X) / ((1 - X) * (1 - X)) = 0 := by
  have hnot : ¬ 2 ∣ N := by obtain ⟨k, hk⟩ := hN; omega
  dsimp only
  norm_num [hnot]

theorem zero_mode_product_error {R : Type*} [CommRing R] (L₁ L₂ : R) :
    L₁ * L₂ - 1 = (L₁ + 1) * L₂ - (L₂ + 1) := by
  ring

/-! ## Conductor divisibilities (§§4, 5) -/

/-- The primitive conductor divides either physical frequency modulus, and each
nonunit divisor divides the complementary conductor `F = c/f`. -/
theorem packet_conductor_divisibilities (c f d₁ d₂ : ℕ) (hc : 0 < c)
    (h₁ : d₁ ∣ c) (h₂ : d₂ ∣ c) (hf : f ∣ c / d₁.lcm d₂) :
    f ∣ c / d₁ ∧ f ∣ c / d₂ ∧ d₁ ∣ c / f ∧ d₂ ∣ c / f ∧
      f ≤ c / d₁ ∧ f ≤ c / d₂ := by
  let d := d₁.lcm d₂
  have hd : d ∣ c := Nat.lcm_dvd h₁ h₂
  have hd₁ : d₁ ∣ d := Nat.dvd_lcm_left d₁ d₂
  have hd₂ : d₂ ∣ d := Nat.dvd_lcm_right d₁ d₂
  have hf₁ := hf.trans (Nat.div_dvd_div_left hd hd₁)
  have hf₂ := hf.trans (Nat.div_dvd_div_left hd hd₂)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hc
  have hcf : 0 < c / d := Nat.div_pos (Nat.le_of_dvd hc hd) hd_pos
  have hf_pos : 0 < f := Nat.pos_of_dvd_of_pos hf hcf
  have hc₁ : 0 < c / d₁ :=
    Nat.div_pos (Nat.le_of_dvd hc h₁) (Nat.pos_of_dvd_of_pos h₁ hc)
  have hc₂ : 0 < c / d₂ :=
    Nat.div_pos (Nat.le_of_dvd hc h₂) (Nat.pos_of_dvd_of_pos h₂ hc)
  have hdF : d ∣ c / f := by
    obtain ⟨e, he⟩ := hf
    have he' : c / d = f * e := he
    have hEq : c = f * (d * e) := by
      calc
        c = d * (c / d) := (Nat.mul_div_cancel' hd).symm
        _ = f * (d * e) := by rw [he']; ring
    exact ⟨e, by rw [hEq, Nat.mul_div_cancel_left _ hf_pos]⟩
  exact ⟨hf₁, hf₂, hd₁.trans hdF, hd₂.trans hdF,
    Nat.le_of_dvd hc₁ hf₁, Nat.le_of_dvd hc₂ hf₂⟩

/-- The index left after removing the collision conductor divides the product
of the remaining modulus index with `F`. Here `A = αβ` and `c = fF`. -/
theorem collision_index_dvd (A q q₀ f F : ℕ)
    (hA : A ∣ q) (hq₀ : q₀ ∣ q) (hc : q₀ ∣ f * F) (hf : 0 < f) :
    A / A.gcd f ∣ (q / q₀) * F := by
  have hq : q ∣ f * ((q / q₀) * F) := by
    obtain ⟨u, hu⟩ := hc
    refine ⟨u, ?_⟩
    calc
      f * ((q / q₀) * F) = (f * F) * (q / q₀) := by ring
      _ = (q₀ * (q / q₀)) * u := by rw [hu]; ring
      _ = q * u := by rw [Nat.mul_div_cancel' hq₀]
  have hLCM : A.lcm f = f * (A / A.gcd f) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right A hf)
    rw [Nat.gcd_mul_lcm]
    calc
      A * f = (A.gcd f * (A / A.gcd f)) * f := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left A f)]
      _ = A.gcd f * (f * (A / A.gcd f)) := by ring
  have hdiv := Nat.lcm_dvd (hA.trans hq) (dvd_mul_right f ((q / q₀) * F))
  rw [hLCM] at hdiv
  exact Nat.dvd_of_mul_dvd_mul_left hf hdiv

theorem collision_index_bound (A q q₀ f F : ℕ)
    (hA : A ∣ q) (hq₀ : q₀ ∣ q) (hc : q₀ ∣ f * F) (hf : 0 < f)
    (hIndex : 0 < (q / q₀) * F) :
    A / A.gcd f ≤ (q / q₀) * F :=
  Nat.le_of_dvd hIndex (collision_index_dvd A q q₀ f F hA hq₀ hc hf)

end
end SpectralNineEighths
end
