import Init

namespace FareyGoldbach.OddChowlaSinglePrimePhaseTransition

def triple (a b c : Bool) : Bool :=
  Bool.xor (Bool.xor a b) c

theorem adjacentEnds (a b c d : Bool) :
    Bool.xor (triple a b c) (triple b c d) = Bool.xor a d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem evenCalibration (a b : Bool) :
    triple a (Bool.xor a b) b = false := by
  cases a <;> cases b <;> decide

theorem consecutivePairs (a b c : Bool) :
    Bool.xor a (Bool.xor a (triple b a c)) = triple b a c := by
  cases a <;> cases b <;> cases c <;> decide

theorem dyadicCoarse (a b c d e : Bool) :
    triple a c e = triple (triple a b c) (triple b c d) (triple c d e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem dyadicOddEnds (a b c d e f g : Bool) :
    triple b d f =
      triple (Bool.xor a g) (triple a b c) (Bool.xor (triple c d e) (triple e f g)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

theorem modelFiveGain : 21 * 30 < 13 * (50 : Nat) := by decide

theorem trueFiveCutoff :
    475302259354547 * 1000 < 499 * (952560000000000 : Nat) := by decide

theorem varianceExponent : 4 ^ 10 < 5 ^ (9 : Nat) := by decide

theorem driftLayerBudget : 19 * 3667470 < 16 * 1378 * (3163 : Nat) := by decide

theorem driftGapReduction :
    (16 * 1378 * 3163 - 19 * 3667470) * 11221119573450 =
      27947 * (2 * 3667470 * (4 * 555 * 1378 + 475) : Nat) := by decide

-- Arithmetic with Lean's built-in, normalized rational numbers.

theorem driftWeighted (a b epsilon : Rat)
    (near : a - 12 * epsilon ≤ b) (far : 1 - 3 * a - 40 * epsilon ≤ b) :
    1 / 4 - 19 * epsilon ≤ b := by
  grind

theorem driftUpper (a b epsilon : Rat)
    (sumBound : a + b ≤ 1) (near : a - 12 * epsilon ≤ b) :
    a ≤ 1 / 2 + 6 * epsilon := by
  grind

def ratSum (a : Nat → Rat) : Nat → Rat
  | 0 => 0
  | t + 1 => ratSum a t + a t

theorem driftTelescope (a : Nat → Rat) (s T : Nat) :
    ratSum (fun t => a (s + t + 1) - a (s + t)) T = a (s + T) - a s := by
  induction T with
  | zero =>
    change 0 = a s - a s
    exact Rat.sub_self.symm
  | succ T ih =>
    rw [ratSum, ih]
    change (a (s + T) - a s) + (a (s + T + 1) - a (s + T)) =
      a (s + T + 1) - a s
    grind

theorem driftTelescopeBound (a : Nat → Rat) (s T : Nat) (epsilon : Rat)
    (lo : 1 / 4 - 19 * epsilon ≤ a s) (hi : a (s + T) ≤ 1 / 2 + 6 * epsilon) :
    ratSum (fun t => a (s + t + 1) - a (s + t)) T ≤ 1 / 4 + 25 * epsilon := by
  rw [driftTelescope]
  grind

def separationDensity : Rat := 18978 / (21985842 + 18978)
def driftBudgetCoefficient : Rat := 555 * 1378 + 475 / 4
def dyadicScale : Rat := (2 : Rat) ^ (1383 : Nat)
def dyadicGap : Rat := 27947 / (11221119573450 * dyadicScale)

theorem separationDensityReduction : separationDensity = 3163 / 3667470 := by
  decide +kernel

theorem driftBudgetPositive : 19 / 16 < 1378 * separationDensity := by
  decide +kernel

theorem driftBudgetImplication (epsilon : Rat)
    (h : 1378 * separationDensity ≤ driftBudgetCoefficient * epsilon + 19 / 16) :
    27947 / 11221119573450 ≤ 2 * epsilon := by
  have hp : 0 < driftBudgetCoefficient := by decide +kernel
  have hsub : 1378 * separationDensity - 19 / 16 ≤ driftBudgetCoefficient * epsilon :=
    Rat.sub_right_le_iff_le_add.mpr h
  apply Rat.le_of_mul_le_mul_left (c := driftBudgetCoefficient) _ hp
  calc
    driftBudgetCoefficient * (27947 / 11221119573450) =
        2 * (1378 * separationDensity - 19 / 16) := by decide +kernel
    _ ≤ 2 * (driftBudgetCoefficient * epsilon) :=
      Rat.mul_le_mul_of_nonneg_left hsub (by decide)
    _ = driftBudgetCoefficient * (2 * epsilon) := by
      rw [← Rat.mul_assoc, Rat.mul_comm 2 driftBudgetCoefficient, Rat.mul_assoc]

theorem dyadicGapPositive : 0 < dyadicGap := by
  have hs : 0 < dyadicScale := Rat.pow_pos (by decide : (0 : Rat) < 2)
  have hden : 0 < (11221119573450 : Rat) * dyadicScale := Rat.mul_pos (by decide) hs
  change 0 < (27947 : Rat) / ((11221119573450 : Rat) * dyadicScale)
  apply (Rat.lt_div_iff hden).mpr
  rw [Rat.zero_mul]
  decide

theorem dyadicGapFromBudget (beta : Rat)
    (h : 1378 * separationDensity ≤ driftBudgetCoefficient * (dyadicScale * beta) + 19 / 16) :
    dyadicGap ≤ 2 * beta := by
  let D : Rat := 11221119573450
  have hs : 0 < dyadicScale := Rat.pow_pos (by decide : (0 : Rat) < 2)
  have hd : 0 < D := by decide
  have hden : D * dyadicScale ≠ 0 := Rat.ne_of_gt (Rat.mul_pos hd hs)
  have hproduct : dyadicScale * dyadicGap * D =
      (27947 / D) * D := by
    change dyadicScale * (27947 / (D * dyadicScale)) * D = (27947 / D) * D
    rw [Rat.mul_comm dyadicScale (27947 / (D * dyadicScale)),
      Rat.mul_assoc, Rat.mul_comm dyadicScale D,
      Rat.div_mul_cancel hden, Rat.div_mul_cancel (Rat.ne_of_gt hd)]
  have hforward : dyadicScale * dyadicGap * D ≤ (27947 / D) * D := by
    rw [hproduct]
    exact Rat.le_refl
  have hreverse : (27947 / D) * D ≤ dyadicScale * dyadicGap * D := by
    rw [hproduct]
    exact Rat.le_refl
  have hcancel : dyadicScale * dyadicGap = 27947 / D :=
    Rat.le_antisymm (Rat.le_of_mul_le_mul_right hforward hd) (Rat.le_of_mul_le_mul_right hreverse hd)
  apply Rat.le_of_mul_le_mul_left (c := dyadicScale) _ hs
  calc
    dyadicScale * dyadicGap = 27947 / D := hcancel
    _ ≤ 2 * (dyadicScale * beta) := driftBudgetImplication (dyadicScale * beta) h
    _ = dyadicScale * (2 * beta) := by
      rw [← Rat.mul_assoc, Rat.mul_comm 2 dyadicScale, Rat.mul_assoc]

theorem dyadicUpperFromBudget (beta M : Rat)
    (h : 1378 * separationDensity ≤ driftBudgetCoefficient * (dyadicScale * beta) + 19 / 16)
    (countIdentity : 4 * beta = 1 - 2 * M) :
    M ≤ 1 / 2 - dyadicGap := by
  have hgap := dyadicGapFromBudget beta h
  grind

-- Common-denominator arithmetic for signed numerators.
-- The two Nat components of each numerator represent their difference.

theorem cancelNatAddRight {x y : Nat} (z : Nat) (h : x + z ≤ y + z) : x ≤ y := by
  induction z with
  | zero => exact h
  | succ z ih => exact ih (Nat.le_of_succ_le_succ h)

theorem natAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_mul, Nat.zero_add]
  | succ a ih =>
    rw [Nat.succ_add, Nat.succ_mul, ih, Nat.succ_mul]
    exact Nat.add_right_comm _ _ _

theorem natMulAssoc (a b c : Nat) : a * (b * c) = (a * b) * c := by
  induction a with
  | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ a ih =>
    rw [Nat.succ_mul, ih, Nat.succ_mul, natAddMul]

theorem natAddFour (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) :=
  (Nat.add_assoc a b (c + d)).trans
    ((congrArg (a + ·) (Nat.add_left_comm b c d)).trans (Nat.add_assoc a c (b + d)).symm)

theorem driftGather (b epsilon d : Nat) :
    (3 * b + 36 * epsilon) + (b + (40 * epsilon + d)) =
      4 * b + (76 * epsilon + d) := by
  rw [natAddFour, ← Nat.add_assoc (36 * epsilon), ← natAddMul 36 40 epsilon]
  exact congrArg (· + (76 * epsilon + d)) (Nat.succ_mul 3 b).symm

theorem driftWeightedNumerators (aPlus aMinus bPlus bMinus ePlus eMinus D : Nat)
    (near : aPlus + (bMinus + 12 * eMinus) ≤ aMinus + (bPlus + 12 * ePlus))
    (far : 3 * aMinus + (bMinus + (40 * eMinus + D)) ≤ 3 * aPlus + (bPlus + 40 * ePlus)) :
    4 * bMinus + (76 * eMinus + D) ≤ 4 * bPlus + 76 * ePlus := by
  have combined := Nat.add_le_add (Nat.mul_le_mul_left 3 near) far
  rw [Nat.mul_add 3 aPlus, Nat.mul_add 3 aMinus, Nat.mul_add 3 bMinus,
    Nat.mul_add 3 bPlus, natMulAssoc 3 12 eMinus, natMulAssoc 3 12 ePlus] at combined
  change
    (3 * aPlus + (3 * bMinus + 36 * eMinus)) + (3 * aMinus + (bMinus + (40 * eMinus + D))) ≤
      (3 * aMinus + (3 * bPlus + 36 * ePlus)) + (3 * aPlus + (bPlus + (40 * ePlus + 0))) at combined
  rw [natAddFour, natAddFour (3 * aMinus), driftGather, driftGather,
    Nat.add_comm (3 * aMinus) (3 * aPlus)] at combined
  apply cancelNatAddRight (3 * aPlus + 3 * aMinus)
  rw [Nat.add_comm (4 * bMinus + (76 * eMinus + D)),
    Nat.add_comm (4 * bPlus + 76 * ePlus)]
  exact combined

def natSum (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => natSum a t + a t

theorem telescopeWithoutSubtraction (a : Nat → Nat) (s T : Nat) :
    natSum (fun t => a (s + t + 1)) T + a s =
      natSum (fun t => a (s + t)) T + a (s + T) := by
  induction T with
  | zero => rfl
  | succ T ih =>
    change (natSum (fun t => a (s + t + 1)) T + a (s + T + 1)) + a s =
      (natSum (fun t => a (s + t)) T + a (s + T)) + a (s + T + 1)
    rw [Nat.add_right_comm _ (a (s + T + 1)) (a s), ih]

-- Monomial exponents are listed with multiplicity and coefficients are reduced modulo two.

def coefficient (exponents : List Nat) (degree : Nat) : Bool :=
  exponents.foldl (fun parity exponent => Bool.xor parity (exponent == degree)) false

def polynomialProduct (left right : List Nat) : List Nat :=
  left.flatMap (fun i => right.map (fun j => i + j))

def coefficients (exponents : List Nat) (length : Nat) : List Bool :=
  (List.range length).map (coefficient exponents)

theorem endpoint013 :
    coefficients (polynomialProduct [0, 1, 3] [0, 1, 2, 4]) 8 = coefficients [0, 7] 8 ∧
    ([0, 1, 2, 4] : List Nat).length = 4 := by decide

theorem endpoint023 :
    coefficients (polynomialProduct [0, 2, 3] [0, 2, 3, 4]) 8 = coefficients [0, 7] 8 ∧
    ([0, 2, 3, 4] : List Nat).length = 4 := by decide

theorem endpoint014 :
    coefficients (polynomialProduct [0, 1, 4] [0, 1, 2, 3, 5, 7, 8, 11]) 16 =
      coefficients [0, 15] 16 ∧
    ([0, 1, 2, 3, 5, 7, 8, 11] : List Nat).length = 8 := by decide

theorem endpoint01248 :
    coefficients (polynomialProduct [0, 1, 2, 4, 8] [0, 1, 3, 7]) 16 =
      coefficients [0, 15] 16 ∧
    ([0, 1, 3, 7] : List Nat).length = 4 := by decide

-- Each comparison is stated after positive-denominator cross multiplication.

theorem threePointCutoff :
    64355458109477 * 1000 < 473 * (136080000000000 : Nat) := by decide

theorem fivePointCutoff :
    1188188556555947 * 1000 < 499 * (2381265810000000 : Nat) := by decide

theorem sevenPointCutoff :
    23918715411137303 * 2 < (47878689501315000 : Nat) := by decide

theorem threeBelowDyadicModel :
    64355458109477 * 12600000000 < 5975844683 * (136080000000000 : Nat) := by decide

theorem primeSevenAblation :
    195621855491 * 1323000000000 < 625991406701 * (413437500000 : Nat) := by decide

theorem sharedEndpointAblation :
    50054249082367 * 31752000000000 < 15016282533941 * (105840000000000 : Nat) := by decide

theorem twoPrimeCutoff :
    32473 * 209952 < 68179 * (100000 : Nat) := by decide

theorem strideFiveGainExact :
    13 * 50 * 75 = 21 * 30 * 75 + 30 * (50 : Nat) := by decide

-- The path theorem applies to an arbitrary edge relation, in particular a finite graph.

inductive Walk {V : Type u} (edge : V → V → Prop) : V → V → Type u where
  | stop (v : V) : Walk edge v v
  | step {v w z : V} : edge v w → Walk edge w z → Walk edge v z

def Walk.length {V : Type u} {edge : V → V → Prop} :
    {v w : V} → Walk edge v w → Nat
  | _, _, .stop _ => 0
  | _, _, .step _ rest => rest.length + 1

def Walk.cost {V : Type u} {edge : V → V → Prop} (weight : V → V → Rat) :
    {v w : V} → Walk edge v w → Rat
  | _, _, .stop _ => 0
  | v, _, .step (w := w) _ rest => weight v w + rest.cost weight

theorem bellmanPathSound {V : Type u} {edge : V → V → Prop}
    (weight : V → V → Rat) (potential : V → Rat) (price : Rat)
    (localBound : ∀ v w, edge v w → price + potential v ≤ weight v w + potential w)
    {v w : V} (path : Walk edge v w) :
    (path.length : Rat) * price + potential v ≤ path.cost weight + potential w := by
  induction path with
  | stop v =>
    change (0 : Rat) * price + potential v ≤ 0 + potential v
    rw [Rat.zero_mul]
    exact Rat.le_refl
  | @step v w z h rest ih =>
    have stepBound := localBound v w h
    rw [Walk.length, Walk.cost, Rat.natCast_add]
    grind

theorem bellmanCycleSound {V : Type u} {edge : V → V → Prop}
    (weight : V → V → Rat) (potential : V → Rat) (price : Rat)
    (localBound : ∀ v w, edge v w → price + potential v ≤ weight v w + potential w)
    {v : V} (path : Walk edge v v) :
    (path.length : Rat) * price ≤ path.cost weight :=
  Rat.add_le_add_right.mp (bellmanPathSound weight potential price localBound path)

def Walk.natCost {V : Type u} {edge : V → V → Prop} (weight : V → V → Nat) :
    {v w : V} → Walk edge v w → Nat
  | _, _, .stop _ => 0
  | v, _, .step (w := w) _ rest => weight v w + rest.natCost weight

theorem bellmanNatPathSound {V : Type u} {edge : V → V → Prop}
    (weight : V → V → Nat) (potential : V → Nat) (price : Nat)
    (localBound : ∀ v w, edge v w → price + potential v ≤ weight v w + potential w)
    {v w : V} (path : Walk edge v w) :
    path.length * price + potential v ≤ path.natCost weight + potential w := by
  induction path with
  | stop v =>
    change 0 * price + potential v ≤ 0 + potential v
    rw [Nat.zero_mul]
    exact Nat.le_refl _
  | @step v w z h rest ih =>
    change (rest.length + 1) * price + potential v ≤ (weight v w + rest.natCost weight) + potential z
    rw [Nat.succ_mul, Nat.add_assoc]
    calc
      rest.length * price + (price + potential v) ≤
          rest.length * price + (weight v w + potential w) :=
        Nat.add_le_add_left (localBound v w h) _
      _ = weight v w + (rest.length * price + potential w) := Nat.add_left_comm _ _ _
      _ ≤ weight v w + (rest.natCost weight + potential z) := Nat.add_le_add_left ih _
      _ = (weight v w + rest.natCost weight) + potential z := (Nat.add_assoc _ _ _).symm

theorem bellmanNatCycleSound {V : Type u} {edge : V → V → Prop}
    (weight : V → V → Nat) (potential : V → Nat) (price : Nat)
    (localBound : ∀ v w, edge v w → price + potential v ≤ weight v w + potential w)
    {v : V} (path : Walk edge v v) :
    path.length * price ≤ path.natCost weight :=
  cancelNatAddRight (potential v) (bellmanNatPathSound weight potential price localBound path)


end FareyGoldbach.OddChowlaSinglePrimePhaseTransition
