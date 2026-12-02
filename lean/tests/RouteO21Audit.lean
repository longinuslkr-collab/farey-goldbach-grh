module

import all FareyGoldbach.TwistedMomentSixElevenths
meta import Lean

/-! # Paper 21 declaration and transitive axiom audit -/

open Lean Elab Command Filter
open scoped BigOperators ContDiff Topology
open FareyGoldbach.TwistedMomentSixElevenths.Analysis

/-- Check the public types as well as finding the names in the environment. -/
example {k : ℝ} (hk : 0 < k) (hk' : k < 6/11) {p : Fin 2}
    {M₁ M₂ : Mollifier} (hAFE : ProductAFESpec) (h : HeightInputSpec k p M₁ M₂) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧
      ∀ (W : ℕ → ℂ → ℂ) (τ Bwin : ℕ → ℝ) (D : ℕ),
        D₀ ≤ D → EntireWindowFamily W τ Bwin D →
        PowerSaving (heightError p M₁ M₂ (fun q u => W q u) τ) :=
  entireHeightMoment hk hk' hAFE h

example {k b : ℝ} (hk : 0 < k) (hk' : k < 6/11)
    (hb : b = 0 ∨ (1/2 < b ∧ b < 1)) {p : Fin 2} {M₁ M₂ : Mollifier}
    {ϑ w : ℝ → ℝ} (hw : CompactWindow w) (hAFE : ProductAFESpec)
    (hW : ∀ D : ℕ, WindowTransferSpec ϑ D) (hInt : CompactTransferAnalyticSpec p M₁ M₂)
    (h₁ : HeightInputSpec k p M₁ M₁) (h₂ : HeightInputSpec k p M₂ M₂)
    (h₁₂ : HeightInputSpec k p M₁ M₂) :
    LogSaving (heightError p M₁ M₂ (fun _ u => (w u : ℂ)) (compactWidth b)) :=
  compactHeightMoment hk hk' hb hw hAFE hW hInt h₁ h₂ h₁₂

example (m : ℤ) :
    Real.sqrt (∑ n ∈ ({m} : Finset ℤ), ‖(if n = m then (1 : ℂ) else 0)‖ ^ 2) = 1 := by
  simp

example {regular : ℕ → ℝ → ℝ → ℂ} {exceptional : ℝ → ℂ}
    {s₁ s₂ c₁ c₂ : ℝ → ℝ → ℝ} {spectral : SpectralComponentsValue} {data : SpectralComponentsData}
    (H : FullSpectrumSpec regular exceptional s₁ s₂ c₁ c₂ spectral data)
    (he : ∀ Y, exceptional Y = 1) (h₁ : ∀ D, s₁ 1 D = 1) (h₂ : ∀ D, s₂ 1 D = 1)
    {Q P : ℕ} {m n : ℤ} {φ : ℝ → ℂ} {c : Option SpectralArithmeticComponent}
    (h : SpectralComponentInput Q P m n φ c)
    (hAbsorb : spectral Q P m n φ c 1 = kuzGeometric Q m n φ)
    (hOver : spectralTestNorm φ < ‖kuzGeometric Q m n φ‖) : False := by
  have hBound := exceptionalBranchAbsorbsNoGeometric H he h₁ h₂ h
  rw [hAbsorb] at hBound
  exact (not_lt_of_ge hBound) hOver

/-- The Hecke divisor is a candidate at level 17, but it cannot divide the
completed first slot after removing the separated numerator. -/
example {regular : ℕ → ℝ → ℝ → ℂ} {exceptional : ℝ → ℂ}
    {s₁ s₂ c₁ c₂ : ℝ → ℝ → ℝ} {spectral : SpectralComponentsValue} {data : SpectralComponentsData}
    (H : FullSpectrumSpec regular exceptional s₁ s₂ c₁ c₂ spectral data)
    (φ : ℝ → ℂ) (hφ : SpectralInput 17 5 1 φ) :
    let c : SpectralArithmeticComponent := ⟨1, 1, 1, 5⟩
    c ∈ spectralArithmeticComponents 17 5 ∧ Nat.Coprime 5 17 ∧
      ¬ c.supportedAt 5 5 1 ∧ (∀ i : Fin 3, spectral 17 5 5 1 φ (some c) i = 0) ∧
      some c ∉ spectralSupportedComponents 17 5 5 1 := by
  intro c
  have hc : c ∈ spectralArithmeticComponents 17 5 := by decide
  have hcop : Nat.Coprime 5 17 := by decide
  have hzero : ¬ c.supportedAt 5 5 1 := by decide
  have hin : SpectralComponentInput 17 5 5 1 φ (some c) :=
    ⟨hφ, by decide, hcop, by decide, mem_spectralAllComponents_some.mpr hc⟩
  refine ⟨hc, hcop, hzero, fun i => H.discreteSupportVanishing 17 5 5 1 φ c i hin hzero, ?_⟩
  exact fun h => hzero (mem_spectralSupportedComponents_some.mp h).2

example : ∀ m n φ c, ¬ SpectralComponentInput 2 2 m n φ c := by
  intro m n φ c h
  exact (by decide : ¬ Nat.Coprime 2 2) h.2.2.1

/-- The grouped spectral reduction retains the context of its second completion. -/
example (_A : HeightAnalyticProviders) (_G : HardBlockGeometry)
    (_c₁ _c₂ : HardReductionContext) (_q : ℕ) (_i : ℂ × ℕ)
    (_k _ρ _χ _ε _η : ℝ) (_v : ℂ) (_R : FareyGoldbach.TwistedMomentSixElevenths.RawSpectralBox) :
    True := by
  fail_if_success
    have : HardBlockReduction _A _G _c₁ _q _i _k _ρ _χ _ε _η _v (.spectrum _R) ↔
        HardBlockReduction _A _G _c₂ _q _i _k _ρ _χ _ε _η _v (.spectrum _R) := Iff.rfl
  trivial

example {w : ℝ → ℝ} (h : CompactWindow w) : ContDiff ℝ ∞ w := h.1

example {D : EasyBlockData} {S : DyadicScales} {M₁ M₂ : Mollifier} {q : ℕ} {R : ℝ}
    (h : D.Localized S M₁ M₂ q R) :
    D.aSupport = supportAt M₁ q ∧ D.bSupport = supportAt M₂ q :=
  ⟨h.leftSupport, h.rightSupport⟩

example {D : EasyBlockData} {S : DyadicScales} {M₁ M₂ : Mollifier} {q b : ℕ} {R : ℝ}
    (h : D.Localized S M₁ M₂ q R) :
    D.bCoeff b = star (coefficient M₂ q b) * D.bWindow ((b : ℝ) / S.B) *
      ((Real.sqrt S.B : ℂ) / Real.sqrt b) :=
  h.rightCoefficient b

/-- Keep the second completion fixed and change just the first-Poisson
profiles. The three reductions must still depend on their origins. -/
example (_A : HeightAnalyticProviders) (_G : HardBlockGeometry)
    (_c : HardReductionContext) (_other : ℕ → ℂ → ℝ → ℂ) (_q : ℕ) (_i : ℂ × ℕ)
    (_k _ρ _χ _ε _η : ℝ) (_v : ℂ) (_R : FareyGoldbach.TwistedMomentSixElevenths.RawSpectralBox) :
    True := by
  let _changed := { _c with profile := _other }
  fail_if_success
    have : HardBlockReduction _A _G _c _q _i _k _ρ _χ _ε _η _v (.spectrum _R) ↔
        HardBlockReduction _A _G _changed _q _i _k _ρ _χ _ε _η _v (.spectrum _R) := Iff.rfl
  trivial

example (φ : ℝ → ℂ) :
    ∃ d : SpectralLocalData, d.Valid 1 15 7 φ ∧
      d.P = 5 ∧ d.u₀ = 1 ∧ d.v₀ = 1 ∧ d.heckeDivisor = 1 ∧ d.Q₀ = 1 ∧
      d.continuousLength₁ = 3 ∧ d.D₂ = 21 :=
  spectralUnramifiedLengthsWitness φ

example {D : SecondPoissonSpectralTerm} {G : HardBlockGeometry} {q : ℕ}
    {R : FareyGoldbach.TwistedMomentSixElevenths.RawSpectralBox}
    (hempty : D.pair.longSupport = ∅) (h : D.inBlock G q R) : False := by
  obtain ⟨m₀, hm₀⟩ := secondPoissonLongSupport_nonempty h
  simp [hempty] at hm₀

example {D : SecondPoissonSpectralTerm} {S : HardReductionContext} {G : HardBlockGeometry}
    {η : ℝ} {q : ℕ} {R : FareyGoldbach.TwistedMomentSixElevenths.RawSpectralBox}
    (h : D.fromFirstPoisson S G η) (hBlock : D.inBlock G q R)
    (hz : ∀ j, S.profile j = 0) :
    D.pair.deltaWeight D.difference = 0 := by
  have hm := hBlock.longRetained
  obtain ⟨hpos, _, hweight⟩ := hBlock.longModuli D.longIndex hm
  have hne : D.pair.longWeight D.longIndex ≠ 0 := by
    rw [hweight]
    exact (hBlock.longSupportExact D.longIndex hpos).mp hm
  have hzero : D.firstPairWeightAt S D.longIndex = 0 := by
    simp [SecondPoissonSpectralTerm.firstPairWeightAt, HardReductionContext.typeIIFirstMode,
      HardReductionContext.firstMode,
      poissonCoefficient, hz]
  have hprod := h.differenceWeight D.longIndex hm
  rw [hzero] at hprod
  exact (mul_eq_zero.mp hprod.symm).resolve_left hne

/-- An inserted long index is rejected when its own pair list is empty. -/
example (D : SecondPoissonSpectralTerm) (S : HardReductionContext) (G : HardBlockGeometry)
    (η : ℝ) (m₀ : ℕ) (hMissing : D.firstPairsAt m₀ = ∅) :
    let added := { D with pair := { D.pair with longSupport := insert m₀ D.pair.longSupport } }
    ¬ added.fromFirstPoisson S G η := by
  intro added h
  obtain ⟨a, ha⟩ := h.hasOrigins m₀ (Finset.mem_insert_self m₀ D.pair.longSupport)
  change a ∈ D.firstPairsAt m₀ at ha
  simp [hMissing] at ha

/-- The same block's normalized majorant fixes the short profile's scalar. -/
example (D : SecondPoissonSpectralTerm) (S : HardReductionContext) (G : HardBlockGeometry)
    (η : ℝ) (h : D.fromFirstPoisson S G η) (c : ℂ) (hc : c ≠ 1) :
    ¬ ({ D with shortProfile := fun u => c * D.shortProfile u } :
      SecondPoissonSpectralTerm).fromFirstPoisson S G η := by
  intro hScaled
  have hAtOne := h.shortMajorantWindow.2.2.2
  have hUnit : D.shortProfile 1 = 1 := by
    simpa only [hAtOne, Complex.ofReal_one] using h.shortProfileEq 1
  have he := hScaled.shortProfileEq 1
  change c * D.shortProfile 1 = (S.shortMajorant 1 : ℂ) at he
  exact hc (by simpa only [hUnit, hAtOne, Complex.ofReal_one, mul_one] using he)

example {D : TypeILine} {S : HardReductionContext} {G : HardBlockGeometry} {η : ℝ}
    (h : D.fromBlock S G η)
    (hz : ∀ j ∈ Finset.range S.lines.count, S.profile j D.height = 0) :
    D.smooth G = 0 ∧ D.sharp G = 0 ∧ D.zero G 5 = 0 := by
  obtain ⟨hs, hh, hzero⟩ := typeIActualAFEZero h hz
  exact ⟨hs, hh, (hzero 5).2.1⟩

example {N : ℕ → ℕ} {d : ℕ → ℕ → ℕ} {F : ℕ → ℂ → ℕ → ℂ} {e ε : ℝ}
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop,
      (∑ b ∈ Finset.range (N q), (d q b : ℝ)⁻¹) ≤ C * (q : ℝ)^ε)
    (hF : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ = 1/ell q →
      ∀ b ∈ Finset.range (N q), ‖F q z b‖ ≤ C * (d q b : ℝ)⁻¹ * (q : ℝ)^e) :
    CircleBound (fun q z => ∑ b ∈ Finset.range (N q), F q z b) (e+ε) :=
  circleBlockWeightedSum hg hF

/-- This term survives before recombination despite the zero physical coefficient. -/
example (A : ℂ) : (typeIDivisorWeight 1 1 1 1 : ℂ) * A = -A ∧
    (ArithmeticFunction.moebius 4 : ℂ) * A = 0 := typeIUnitLongFactorFour A

example : denominatorDecomposedCoefficient 1 1 4 = 0 := by
  rw [denominatorDecomposedCoefficient_eq (by decide), ite_eq_left (by decide : Nat.Coprime 1 4)]
  exact FareyGoldbach.TwistedMomentSixElevenths.denominatorTypeIAtFour.1

open FareyGoldbach.TwistedMomentSixElevenths in
example {R d f m₁ m₂ : ℕ} {i : Fin 4}
    (h₁ : denominatorTypeIIChannelActive i f m₁) (h₂ : denominatorTypeIIChannelActive i f m₂) :
    typeIIShortWeight R d i f m₁ = typeIIShortWeight R d i f m₂ := by
  rw [typeIIShortWeight_of_active h₁, typeIIShortWeight_of_active h₂]

example :
    let A := typeIGridProfile 1 {1} (fun _ => 1)
    A 1 = 1 ∧ A (1/8) = 0 ∧ ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
      Function.support A ⊆ Set.Icc (1/4 : ℝ) 4 := typeIShortIntervalSingleton

example (D : SecondPoissonSpectralTerm) (A : HeightAnalyticProviders) (G : HardBlockGeometry)
    (tag : Option SpectralArithmeticDyad) (i : Fin 3) (freqPair : ℝ × ℝ) :
    let K := D.traceAt G freqPair
    D.integrand A G tag i freqPair = D.fourierCoefficient G freqPair *
      ∑ c ∈ spectralComponentIndices K.level D.pair.P tag,
        A.spectral K.level D.pair.P K.left K.right K.test c i := rfl

/-- The original level 17 contains both primitive levels. Their arithmetic
labels are distinct and they cannot share a raw level scale. -/
example {S : SecondPoissonSpectralBlock} {j : ℕ} (hj : j ∈ Finset.range S.count)
    (hQ : (S.term j).pair.Q = 17) (hP : (S.term j).pair.P = 1) :
    let a : Option SpectralArithmeticComponent := some ⟨1,1,1,1⟩
    let b : Option SpectralArithmeticComponent := some ⟨17,1,1,1⟩
    spectralComponentDyad a ∈ S.arithmeticDyads ∧
    spectralComponentDyad b ∈ S.arithmeticDyads ∧
    spectralComponentDyad a ≠ spectralComponentDyad b ∧
    ∀ (q : ℕ) (R : FareyGoldbach.TwistedMomentSixElevenths.RawSpectralBox),
      ¬ (inSpectralDyad 1 q R.q0 ∧ inSpectralDyad 17 q R.q0) :=
  spectralPrimitiveSeventeenSeparateArithmeticDyads hj hQ hP

example : (1 : ℂ) + (-1) = 0 ∧ ‖(1 : ℂ) * 1 + 0 * (-1)‖ = 1 :=
  spectralVariableWeightsCanDestroyCancellation

open FareyGoldbach.TwistedMomentSixElevenths in
example : denominatorSingleShortCoeff 1 1 6 = 0 ∧
    denominatorTypeICoeff 1 1 6 = -1 ∧ denominatorTypeIICoeff 1 1 6 = 2 ∧
    denominatorTypeICoeff 1 1 6 + denominatorTypeIICoeff 1 1 6 = 1 ∧
    ArithmeticFunction.moebius 6 = 1 ∧ denominatorSingleShortCoeff 6 1 6 ≠ 0 := by
  have hμ : ArithmeticFunction.moebius 6 = 1 := by
    change ArithmeticFunction.moebius (2 * 3) = 1
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (by decide : Nat.Coprime 2 3), ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      ArithmeticFunction.moebius_apply_prime Nat.prime_three]
    norm_num
  have hs : denominatorSingleShortCoeff 1 1 6 = 0 :=
    denominatorSingleShortCoeff_vanishes 1 (by decide)
  have hdiv : (6 : ℕ).divisorsAntidiagonal = {(1, 6), (2, 3), (3, 2), (6, 1)} := by
    decide
  have h₁ : denominatorTypeICoeff 1 1 6 = -1 := by
    rw [denominatorTypeICoeff, hdiv, Nat.divisors_one]
    norm_num [typeIDivisorWeight, denominatorTypeIAtFour.2,
      show denominatorTypeIShort 1 2 = 0 by norm_num [denominatorTypeIShort],
      show denominatorTypeIShort 1 3 = 0 by norm_num [denominatorTypeIShort],
      show denominatorTypeIShort 1 6 = 0 by norm_num [denominatorTypeIShort]]
  have htotal : denominatorSingleShortCoeff 1 1 6 + denominatorTypeICoeff 1 1 6 +
      denominatorTypeIICoeff 1 1 6 = 1 := by
    change denominatorDecomposedCoefficient 1 1 6 = 1
    rw [denominatorDecomposedCoefficient_eq (by decide), ite_eq_left (by decide : Nat.Coprime 1 6), hμ]
  have h₂ : denominatorTypeIICoeff 1 1 6 = 2 := by
    rw [hs, h₁] at htotal
    omega
  have hshort : denominatorShort 6 6 = 1 := by
    simpa [denominatorShort, FareyGoldbach.N2QCoverageResidual.Exponents.moebiusBelow] using hμ
  refine ⟨hs, h₁, h₂, by rw [h₁, h₂]; norm_num, hμ, ?_⟩
  rw [denominatorSingleShortCoeff, ite_eq_left (by decide : Nat.Coprime 1 6), hshort]
  norm_num

example {D : TypeILine} {S : HardReductionContext} {G : HardBlockGeometry} {η : ℝ}
    (hOne : (1 : ℤ) ∈ D.sampleSupport)
    (hc : ({D with lower := 2, upper := 2} : TypeILine).fromBlock S G η) : False :=
  typeICroppedSingletonImpossible hOne hc

example (A : HeightAnalyticProviders) (G : HardBlockGeometry) (context : HardReductionContext)
    (q : ℕ) (i : ℂ × ℕ) (k ρ χ ε η : ℝ) (v : ℂ) :
    ¬ HardBlockReduction A G context q i k ρ χ ε η v .denominator := by
  intro h
  exact h

open FareyGoldbach.TwistedMomentSixElevenths in
example : 2 < (4 : ℕ) ∧ ¬ ((2 : ℕ)^3 < 4) ∧ denominatorTypeIIWeight 2 1 4 = -1 ∧
      typeIILongWeight 2 1 3 4 * typeIIShortWeight 2 1 3 1 4 = -1 ∧
      ¬ ∃ f m : ℕ, 2 < f ∧ f ≤ m ∧ f*m = 4 := denominatorTypeIIBelowCubeAtFour

example : ((2,15),(0 : Fin 4)) ∈ denominatorTypeIIActiveFactors 1 1 30 ∧
    ((5,6),(0 : Fin 4)) ∈ denominatorTypeIIActiveFactors 1 1 30 ∧
    typeIIDyadKey 2 15 0 ≠ typeIIDyadKey 5 6 0 := typeIITwoDyadsAtThirty

/-- Either completed Type II branch depends on the factor group even with
the other context, including the selected second-Poisson data, held fixed. -/
example (_A : HeightAnalyticProviders) (_G : HardBlockGeometry) (_c : HardReductionContext)
    (_other : Option TypeIIDyad) (_q : ℕ) (_i : ℂ × ℕ) (_k _ρ _χ _ε _η : ℝ) (_v : ℂ)
    (_R : FareyGoldbach.TwistedMomentSixElevenths.RawSpectralBox) : True := by
  let _changed := { _c with typeIIDyad := _other }
  fail_if_success
    have : HardBlockReduction _A _G _c _q _i _k _ρ _χ _ε _η _v .typeIIElementary ↔
        HardBlockReduction _A _G _changed _q _i _k _ρ _χ _ε _η _v .typeIIElementary := Iff.rfl
  fail_if_success
    have : HardBlockReduction _A _G _c _q _i _k _ρ _χ _ε _η _v (.spectrum _R) ↔
        HardBlockReduction _A _G _changed _q _i _k _ρ _χ _ε _η _v (.spectrum _R) := Iff.rfl
  trivial

example : ((17,23),(0 : Fin 4)) ∈ denominatorTypeIIActiveFactors 1 1 (17*23) ∧
    ((19,23),(0 : Fin 4)) ∈ denominatorTypeIIActiveFactors 1 1 (19*23) ∧
    typeIIDyadKey 17 23 0 = typeIIDyadKey 19 23 0 :=
  typeIISameDyadAtSeventeenNineteen

example : (Nat.gcd 17 17).log2 = 4 ∧ (Nat.gcd 17 19).log2 = 0 := by decide

open FareyGoldbach.TwistedMomentSixElevenths in
example (D E : SecondPoissonSpectralTerm) (G : HardBlockGeometry) (q : ℕ) (R : RawSpectralBox) :
    let S : SecondPoissonSpectralBlock :=
      ⟨2, fun j => if j = 0 then { D with g := Nat.gcd 17 17 } else { E with g := Nat.gcd 17 19 }⟩
    (S.term 0).spectralSubdyad ∈ S.spectralSubdyads ∧
    (S.term 1).spectralSubdyad ∈ S.spectralSubdyads ∧
    (S.term 0).spectralSubdyad ≠ (S.term 1).spectralSubdyad ∧
    ¬ ((S.term 0).inBlock G q R ∧ (S.term 1).inBlock G q R) := by
  intro S
  have hj : 0 ∈ Finset.range S.count := by
    change 0 ∈ Finset.range 2
    decide
  have hk : 1 ∈ Finset.range S.count := by
    change 1 ∈ Finset.range 2
    decide
  have hD : (S.term 0).g = Nat.gcd 17 17 := by simp [S]
  have hE : (S.term 1).g = Nat.gcd 17 19 := by simp [S]
  obtain ⟨h₁,h₂,hNe⟩ := spectralSeventeenOneSeparateSubdyads hj hk hD hE
  exact ⟨h₁,h₂,hNe,spectralSeventeenOneNoSharedBox hD hE⟩

example (context : HardReductionContext) (sub : SpectralSubdyad) :
    (context.withSpectralSubdyad sub).secondPoisson = context.secondPoisson.restrictToSubdyad sub ∧
    (context.withSpectralSubdyad sub).typeIIDyad = context.typeIIDyad := ⟨rfl,rfl⟩

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let root := `FareyGoldbach.TwistedMomentSixElevenths
  let analysis := Name.str root "Analysis"
  let some owner := env.getModuleIdx? root
    | throwError "Paper 21 module is absent."
  let owned := env.constants.toList.filter fun (name, _) =>
    env.getModuleIdxFor? name == some owner
  let generated (name : Name) := (privateToUserName name).isInternal
  let visibility (items : List (Name × ConstantInfo)) :=
    (items.countP fun (n, _) => !generated n && !isPrivateName n,
     items.countP fun (n, _) => !generated n && isPrivateName n,
     items.countP fun (n, _) => generated n)
  let theorems := owned.filter fun (_, info) => info.isTheorem
  let (pubDecl, privDecl, genDecl) := visibility owned
  let (pubThm, privThm, genThm) := visibility theorems
  unless (owned.length, pubDecl, privDecl, genDecl) == (2335, 1964, 58, 313) do
    throwError m!"Paper 21 declaration census changed: {owned.length}, {pubDecl}, {privDecl}, {genDecl}."
  unless (theorems.length, pubThm, privThm, genThm) == (1104, 879, 49, 176) do
    throwError m!"Paper 21 theorem census changed: {theorems.length}, {pubThm}, {privThm}, {genThm}."

  let budgets := ["strictLengthChain", "bprzLengthDifference", "adaptiveThreshold",
    "balancedFiveNinthsObstruction", "balancedFiveNinthsActualDensity", "residualGeometry",
    "heightEndpoint", "densityCancellation", "strictHeightSlack", "spectralHeightSlack",
    "elementaryHeightSlack", "marginStability", "geometricPadding", "typeIPadded",
    "typeIIPadded", "typeIExact", "typeIIExact", "clipShortFactor"]
  let spectrum := ["constantOneSieveSplit", "dyadicLayerSummation", "dyadicLayerSummationInfinite",
    "dyadicLayerExponents", "rawLevelPerturbation",
    "rawFibre_le_j", "rawFibre_le", "rawX0_pos_le", "rawFibreCorner",
    "rawFibreCorner_mem", "rawSpectralRows", "rawSpectralPadded", "spectralRows_mono_t",
    "spectralRows_strictMono_j", "spectralEndpointReduction", "spectralRawEndpointReduction",
    "spectralRefinedDiagonalCancellation", "rawPaddingAllowsNegativeK0AndHighJ",
    "rawGeometricRecentering", "rawGeometricPadding", "rawRecenterAndControl",
    "residualRawSpectralBudget"]
  let arithmetic := ["finiteParityOrthogonality", "finiteParityFamilyCount",
    "numeratorMoebiusSplit", "denominatorMoebiusSplit", "denominatorCoefficientSplit",
    "denominatorTypeIISortedSum", "denominatorTypeIIWeight_range", "denominatorDivisorMask",
    "denominatorTypeIMask", "denominatorTypeIAtFour", "moebiusDenominatorFactor",
    "denominatorTypeIIWeight_eq_channels", "denominatorTypeIIWeight_masked_channels",
    "typeIIShortWeight_of_active", "denominatorTypeIIChannel_range",
    "denominatorShort_lt_of_cube_lt", "denominatorTypeIIBelowCubeAtFour", "coprimeAllocationLeft",
    "coprimeAllocationRight", "displacementDvd", "moebiusGcdMask", "sharpReducedEndpoint",
    "farAliasSum", "farAliasInfiniteSum", "signedAliasCard", "nearAliasMass",
    "oscillatoryCompletionMass"]
  let assembly := ["oddPrimeAtTop_neBot", "eventually_five_le", "eventually_inv_log_lt",
    "localHeightIdentity", "circleToZero", "entireHeightMoment", "envelopeMomentBound",
    "compactHeightMoment", "hardBlockThreshold", "hardBlockBudget", "exists_heightDecay",
    "heightHolomorphic", "regularSpectrumSplit", "zeroSpectrumKernelsForceGeometricZero",
    "oscillatoryCompletionMass47", "widenHeightKernelGrowth", "hardBlockPoissonNormalization",
    "poissonIntegerLineMeasure", "poissonMomentNormalization", "typeIIFirstPoissonInput",
    "typeIISplitCompletedPair", "puncturedHeightHolomorphic", "typeINonzeroSource", "typeIZeroSource",
    "typeIIElementarySource", "numeratorGroupingIdentity", "numeratorCollisionBound",
    "hardBlockProviderBound", "spectralHardSourceBound", "exceptionalBranchAbsorbsNoGeometric",
    "regularSpectrumParts", "spectralHardTermBound", "spectralAggregateBound",
    "exceptionalSpectrumParts", "spectralHardSource_empty", "easyTileMollifierBinding",
    "spectralUnramifiedLengthsWitness", "spectralUnramifiedLengthsExample", "spectralLengths_numeratorInvariant",
    "spectralHardSource_retained", "secondPoissonLongSupport_nonempty", "secondPoissonMode_empty",
    "secondPoissonIntegratedValue", "circleBlockWeightedSum", "normLocalErrorSourceBound",
    "hardLineProfile_denominatorFactor", "denominatorDecomposedCoefficient_eq",
    "hardBlockSplitProfile", "displacedIntegral_splitProfile", "typeIUnitLongFactorFour",
    "denominatorDecomposedCoefficient_eq_sum", "denominatorDecomposedCoefficient_eq_add",
    "denominatorSingleShortCoeff_vanishes",
    "displacedIntegral_typeSplit", "poissonRemainder_add", "denominatorGroupedBranchBound",
    "hardBranchProviderBound", "hardBranchSaving_of_bound", "hardDenominatorTypeIValid",
    "hardBlockDenominatorCube", "hardBlockDenominatorBeyondShort", "denominatorTypeIIActiveFactors_mem",
    "denominatorTypeIICoeff_eq_sum_dyads", "typeIITwoDyadsAtThirty",
    "typeIIDyad_card_le", "typeIIDyad_card_eventually_le", "typeIIGroupCoverage_of_lines",
    "typeIIGroupFactorBounds", "typeIIGroupGeometry_exponents", "hardTypeIIDyadBranchValid",
    "hardTypeIIDyadElementaryValid", "spectralSubdyadBranchBound", "rawSpectralSubdyad_exponents_le_one",
    "secondPoissonSpectralTerm_polynomial_bounds", "spectralSubdyads_card_le", "spectralSubdyads_card_eventually_le",
    "typeIISameDyadAtSeventeenNineteen", "spectralSeventeenOneIncompatible",
    "spectralSeventeenOneSeparateSubdyads", "spectralSeventeenOneNoSharedBox",
    "hardBlockTypeIIProfile_eq_sum_dyads", "hardBlockTypeIIWeight_eq_sum_dyads",
    "typeIIProfileIntegrable_of_dyads", "displacedIntegral_typeIIDyads",
    "typeISharpEqSmoothOfFromBlock", "typeISharpAtRetainedSample", "typeICroppedSingletonImpossible",
    "typeIIOriginalMode_eq_channels",
    "typeIGridSlope_bounds", "typeIGridProfile_support", "typeIShortIntervalSingleton",
    "groupedRegularLayersBound", "groupedExceptionalSieveBound",
    "spectralPrimitiveLevelsAtSeventeen", "spectralPrimitiveSeventeenSeparateArithmeticDyads",
    "mem_spectralSupportedComponents_some", "none_mem_spectralSupportedComponents",
    "spectralArithmeticComponents_sameDyad", "spectralComponentSum_byDyads",
    "spectralArithmeticDyads_card_le", "spectralArithmeticDyads_card_eventually_le",
    "spectralArithmeticTraceBound", "spectralArithmeticSumSaving", "spectralArithmeticSumSaving_sharp",
    "signedSpectralTrace_exact", "groupedSpectralBound_unsplit", "hardBranchBudget_le",
    "spectralVariableWeightsCanDestroyCancellation",
    "typeIActualAFEAmplitude", "typeIActualAFECoefficient", "typeIActualAFEZero", "typeIIElementarySourceComponents",
    "typeIIElementarySourceNoOffSampleBump",
    "spectralComponentProductBound", "spectralDyadEnvelope_pointwise",
    "signedSpectralTrace_singletonBound", "spectralScaleTarget_eq_hardSourceTarget",
    "localErrorSourceBound", "easyLocalErrorSourceBound", "easyRegionSourceBound",
    "differentiableOn_integral_of_pointwise_deriv_majorant", "hardLineEquation", "hardBlockProfileOnLine"]
  let aliasFromContract := Name.str (Name.str analysis "OscillatoryCompletionSpec") "nonzeroMass"
  let traceIdentity := Name.str (Name.str analysis "SpectralBlockTerm") "traceIdentity"
  let traceIdentitySupported := Name.str (Name.str analysis "SpectralBlockTerm") "traceIdentity_supported"
  let spectrumSpec := Name.str analysis "FullSpectrumSpec"
  let inverseSupported := Name.str spectrumSpec "inverseKuznetsov_supported"
  let sumSupported := Name.str spectrumSpec "spectralComponentSum_supported"
  let zeroOutsideSupport := Name.str spectrumSpec "spectralSummand_eq_zero_of_not_mem_supported"
  let supportVanishing := Name.str spectrumSpec "discreteSupportVanishing"
  let spectralTerm := Name.str analysis "SecondPoissonSpectralTerm"
  let traceAbs := Name.str spectralTerm "traceAt_natAbs"
  let traceSupport := Name.str spectralTerm "traceAt_supportedAt"
  let traceNumerator := Name.str spectralTerm "traceNumerator"
  let pairFactors := Name.str (Name.str spectralTerm "inBlock") "pairFactors"
  let integrandSupported := Name.str spectralTerm "integrand_supported"
  let lengthsInDyads := Name.str (Name.str analysis "SecondPoissonSpectralTerm") "lengthsInDyads"
  let completedLengths := Name.str (Name.str analysis "SpectralLocalData") "completedLengths"
  let typeISupport := Name.str (Name.str (Name.str analysis "TypeILine") "Valid") "support"
  let profileSplit := Name.str (Name.str analysis "HardLineSources") "aggregatedSplitProfile_eq_add"
  let intervalCovers := Name.str (Name.str (Name.str analysis "TypeILine") "fromBlock") "intervalCovers"
  let spectralBlock := Name.str analysis "SecondPoissonSpectralBlock"
  let subPartition := Name.str spectralBlock "spectralSubdyad_partition"
  let subSum := Name.str spectralBlock "sum_spectralSubdyads"
  let subOrigin := Name.str spectralBlock "restrictToSubdyad_origin"
  let subIntervals := Name.str (Name.str analysis "SecondPoissonSpectralTerm") "spectralSubdyad_intervals"
  let required := (budgets ++ spectrum ++ arithmetic).map (Name.str root) ++
    assembly.map (Name.str analysis) ++ [aliasFromContract, traceIdentity, lengthsInDyads, completedLengths, typeISupport, profileSplit,
      subPartition, subSum, subOrigin, subIntervals, traceIdentitySupported, inverseSupported,
      sumSupported, zeroOutsideSupport, traceAbs, traceSupport, traceNumerator, integrandSupported]
  for name in required do
    unless theorems.any (fun (n, _) => n == name && !isPrivateName n && !generated n) do
      throwError m!"Missing core public Paper 21 theorem {name}."

  for name in (["ResidualBox", "RawSpectralBox", "heightBudget"].map (Name.str root) ++
      [Name.str analysis "spectralSupportedComponents"]) do
    unless owned.any (fun (n, _) => n == name && !isPrivateName n) do
      throwError m!"Missing public Paper 21 declaration {name}."

  let contracts := ["ProductAFESpec", "PoissonRemainderSpec", "EasyBlocksSpec",
    "NumeratorCompletionSpec", "OscillatoryCompletionSpec", "TypeIICompletionSpec",
    "FullSpectrumSpec", "RecombinationSpec", "MainTermKernelSpec", "WindowTransferSpec"]
  let predicates := ["CompactWindow", "EntireWindow", "StripBound", "EntireWindowFamily",
    "HeightIntegrable", "HeightInputSpec", "LocalHeightSpec", "HeightDecay", "RealHeightGrowth",
    "SpectralComponentInput",
    "StripMellinGrowth"]
  let rec returnsProp : Expr → Bool
    | .forallE _ _ body _ => returnsProp body
    | .sort .zero => true
    | _ => false
  let provenance := ["fromFirstPoisson", "FourierReconstruction"].map
    (Name.str (Name.str analysis "SecondPoissonSpectralTerm"))
  let predicates := predicates.map (Name.str analysis) ++ provenance ++
    [Name.str (Name.str analysis "SpectralArithmeticComponent") "supportedAt"] ++
    (["SpectralHardSource", "SpectralComponentPowers", "GroupedSpectralComparison",
    "HardDisplacementReduction", "DenominatorDisplacementReduction", "DisplacedProfileIntegrable",
    "TypeIIDyadDisplacementReduction", "TypeIIDyadSourceCoverage"].map (Name.str analysis))
  for name in (contracts.map (Name.str analysis) ++ predicates) do
    let some (_, info) := owned.find? (fun (n, _) => n == name && !isPrivateName n)
      | throwError m!"Missing public Paper 21 analytic declaration {name}."
    unless returnsProp info.type do
      throwError m!"{name} does not return Prop."

  for (ownerName, member) in [("SpectralLocalData", "sequenceNorm"),
      ("LocalHeightSpec", "shiftedBound"), ("LocalHeightSpec", "localBound"),
      ("LocalHeightSpec", "puncturedHolomorphy"),
      ("SpectralBlockTerm", "regularDensity"), ("SpectralBlockTerm", "regularDiagonal"),
      ("SpectralBlockTerm", "exceptionalDensity"), ("SpectralBlockTerm", "exceptionalDiagonal")] do
    let removed := Name.str (Name.str analysis ownerName) member
    if env.contains removed then
      throwError m!"Deprecated free projection remains in the certificate: {removed}."

  let dependencies (start : Name) : NameSet := Id.run do
    let mut pending := [start]
    let mut seen : NameSet := {}
    while let name :: rest := pending do
      pending := rest
      if !seen.contains name then
        seen := seen.insert name
        if env.getModuleIdxFor? name == some owner then
          if let some value := (env.find? name).bind (fun info => info.value? (allowOpaque := true)) then
            pending := value.getUsedConstants.toList ++ pending
    return seen
  let asm := Name.str analysis
  let finite := Name.str root
  let height := asm "entireHeightMoment"
  let bridge := asm "hardBlockProviderBound"
  let leaf := asm "hardBranchProviderBound"
  let denominatorDyad := Name.str (asm "HardBlockProfileSpec") "denominatorDyad"
  let cube := Name.str (asm "HardBlockGeometry") "denominatorCube_lt"
  let dyadProfileSplit := Name.str (asm "HardLineSources") "aggregatedTypeIIProfile_eq_sum_dyads"
  let groupSplit := asm "displacedIntegral_typeIIDyads"
  let groupCover := asm "typeIIGroupCoverage_of_lines"
  let groupSum := asm "denominatorGroupedBranchBound"
  let subBound := asm "spectralSubdyadBranchBound"
  let subCard := asm "spectralSubdyads_card_le"
  let subCount := asm "spectralSubdyads_card_eventually_le"
  let subContext := Name.str (asm "HardReductionContext") "withSpectralSubdyad"
  let hardBridges := ["typeINonzeroSource", "typeIZeroSource", "typeIIElementarySource",
    "spectralHardSourceBound", "numeratorGroupingIdentity", "numeratorCollisionBound"].map asm
  let typeII := ["typeIIElementarySourceComponents", "typeIISplitCompletedPair"].map asm
  let finiteHeight := ["hardBlockBudget", "hardBlockThreshold", "hardBlockPoissonNormalization",
    "heightHolomorphic", "puncturedHeightHolomorphic", "exists_heightDecay"].map asm
  let sameGeometry := ["typeIPadded", "typeIIPadded", "residualRawSpectralBudget", "marginStability",
    "adaptiveThreshold", "strictHeightSlack", "constantOneSieveSplit",
    "dyadicLayerSummationInfinite"].map finite
  let linkList := [
    (height, finiteHeight ++ hardBridges ++ sameGeometry ++ typeII ++
      [bridge, asm "localErrorSourceBound", asm "groupedSpectralBound_unsplit",
        asm "groupedRegularLayersBound", asm "groupedExceptionalSieveBound", asm "hardBranchBudget_le",
        asm "hardBlockSplitProfile", asm "displacedIntegral_splitProfile", finite "denominatorCoefficientSplit",
        asm "denominatorSingleShortCoeff_vanishes", profileSplit, asm "displacedIntegral_typeSplit",
        groupSum, denominatorDyad, asm "hardBlockDenominatorCube", groupCover, groupSplit,
        asm "hardTypeIIDyadBranchValid", asm "typeIIDyad_card_eventually_le",
        subPartition, subBound, subCard, subCount, subContext,
        traceIdentitySupported, inverseSupported, integrandSupported, sumSupported, supportVanishing,
        traceNumerator, pairFactors,
        asm "spectralArithmeticDyads_card_le",
        asm "spectralArithmeticDyads_card_eventually_le", asm "spectralArithmeticTraceBound",
        asm "spectralArithmeticSumSaving", asm "signedSpectralTrace_exact",
        asm "oscillatoryCompletionMass47", asm "easyRegionSourceBound", asm "easyTileMollifierBinding",
        asm "circleBlockWeightedSum", asm "normLocalErrorSourceBound",
        Name.str (asm "HardBlockProfileSpec") "coordinateIdentity", aliasFromContract]),
    (bridge, [leaf, denominatorDyad, groupSum, groupCover, groupSplit, subBound, subCard, subCount, subContext,
      asm "hardTypeIIDyadBranchValid", asm "hardBranchSaving_of_bound", asm "typeIIDyad_card_eventually_le",
      asm "displacedIntegral_typeSplit", asm "displacedIntegral_splitProfile",
      asm "spectralHardSourceBound"]),
    (leaf, (hardBridges.filter (· != asm "spectralHardSourceBound"))),
    (asm "hardBlockDenominatorCube", [denominatorDyad, cube]),
    (groupCover, [finite "denominatorTypeIIChannel_range", asm "typeIIGroupFactorBounds",
      asm "denominatorTypeIIActiveFactors_mem"]),
    (asm "hardTypeIIDyadBranchValid", [asm "typeIIGroupGeometry_exponents"]),
    (subCard, [subPartition, asm "rawSpectralSubdyad_exponents_le_one",
      asm "secondPoissonSpectralTerm_polynomial_bounds"]),
    (subContext, [Name.str spectralBlock "restrictToSubdyad"]),
    (asm "typeIIDyad_card_eventually_le", [asm "typeIIDyad_card_le"]),
    (groupSplit, [asm "hardBlockTypeIIWeight_eq_sum_dyads", dyadProfileSplit,
      asm "denominatorTypeIICoeff_eq_sum_dyads", ``intervalIntegral.integral_finsetSum]),
    (asm "displacedIntegral_typeSplit", [profileSplit, asm "poissonRemainder_add", ``intervalIntegral.integral_add]),
    (profileSplit, [asm "denominatorSingleShortCoeff_vanishes"]),
    (asm "typeIActualAFECoefficient", [asm "typeISharpAtRetainedSample", asm "typeISharpEqSmoothOfFromBlock", intervalCovers]),
    (asm "typeICroppedSingletonImpossible", [intervalCovers]),
    (asm "typeINonzeroSource", [aliasFromContract, asm "oscillatoryCompletionMass47", typeISupport]),
    (typeISupport, [asm "typeIGridProfile_support"]),
    (asm "hardBlockSplitProfile", [asm "hardLineProfile_denominatorFactor",
      asm "denominatorDecomposedCoefficient_eq", finite "denominatorMoebiusSplit"]),
    (asm "denominatorDecomposedCoefficient_eq", [finite "denominatorCoefficientSplit",
      finite "denominatorTypeIMask", finite "denominatorDivisorMask",
      finite "denominatorTypeIIWeight_masked_channels"]),
    (asm "typeIIOriginalMode_eq_channels", [finite "denominatorTypeIIWeight_masked_channels"]),
    (asm "typeIActualAFEZero", [asm "typeIActualAFEAmplitude"]),
    (asm "typeIIElementarySource", typeII),
    (asm "typeIIElementarySourceComponents",
      ["weightEq", "equalDifferenceCoefficient", "secondZeroCoefficient"].map
        (Name.str (Name.str (asm "TypeIISource") "Valid"))),
    (asm "typeIIElementarySourceNoOffSampleBump",
      [Name.str (Name.str (asm "TypeIISource") "Valid") "weightEq"]),
    (asm "spectralHardSourceBound", [asm "spectralArithmeticTraceBound", asm "spectralArithmeticSumSaving",
      asm "spectralArithmeticDyads_card_le", asm "spectralArithmeticDyads_card_eventually_le",
      asm "signedSpectralTrace_exact", asm "spectralDyadEnvelope_pointwise", asm "hardBlockBudget",
      asm "spectralArithmeticRawBox", finite "residualRawSpectralBudget"]),
    (asm "spectralArithmeticTraceBound", [asm "groupedSpectralBound_unsplit", asm "spectralComponentProductBound"]),
    (asm "spectralArithmeticSumSaving", [asm "spectralArithmeticSumSaving_sharp"]),
    (asm "groupedSpectralBound_unsplit", [asm "groupedRegularLayersBound", asm "groupedExceptionalSieveBound",
      Name.str (asm "GroupedSpectralComparison") "groupedSieve"]),
    (asm "groupedRegularLayersBound", [finite "constantOneSieveSplit", finite "dyadicLayerSummationInfinite"]),
    (asm "signedSpectralTrace_exact", [asm "secondPoissonIntegratedValue", traceIdentitySupported]),
    (asm "signedSpectralTrace_singletonBound", [asm "spectralHardTermBound"]),
    (asm "spectralDyadEnvelope_pointwise", [lengthsInDyads]),
    (asm "secondPoissonIntegratedValue", [traceIdentitySupported, integrandSupported]),
    (traceIdentitySupported, [inverseSupported]),
    (inverseSupported, [Name.str spectrumSpec "inverseKuznetsov", zeroOutsideSupport]),
    (integrandSupported, [sumSupported, traceNumerator]),
    (sumSupported, [zeroOutsideSupport]),
    (zeroOutsideSupport, [supportVanishing]),
    (traceNumerator, [pairFactors]),
    (traceSupport, [traceAbs]),
    (asm "spectralArithmeticDyads_card_le", [asm "spectralArithmeticComponent_le",
      asm "secondPoissonSpectralTerm_polynomial_bounds"]),
    (asm "spectralPrimitiveSeventeenSeparateArithmeticDyads", [asm "spectralPrimitiveLevelsAtSeventeen"]),
    (asm "spectralHardSource_retained", [asm "secondPoissonLongSupport_nonempty",
      Name.str (Name.str (asm "SecondPoissonSpectralTerm") "fromFirstPoisson") "differenceWeight",
      Name.str (Name.str (asm "SecondPoissonSpectralTerm") "fromFirstPoisson") "hasOrigins",
      Name.str (Name.str (asm "SecondPoissonSpectralTerm") "fromFirstPoisson") "shortProfileEq"]),
    (lengthsInDyads, [completedLengths]),
    (asm "spectralHardTermBound", [asm "regularSpectrumParts", asm "exceptionalSpectrumParts"]),
    (asm "hardBlockBudget", [finite "residualRawSpectralBudget"]),
    (asm "regularSpectrumSplit", ["constantOneSieveSplit", "dyadicLayerSummationInfinite"].map finite),
    (asm "oscillatoryCompletionMass47", ["oscillatoryCompletionMass", "farAliasInfiniteSum"].map finite),
    (aliasFromContract, [asm "oscillatoryCompletionMass47"]),
    (asm "localErrorSourceBound", [asm "easyLocalErrorSourceBound", asm "easyRegionSourceBound",
      asm "easyTileMollifierBinding", asm "normLocalErrorSourceBound"]),
    (asm "localHeightIdentity", [Name.str (asm "HardBlockProfileSpec") "coordinateIdentity"]),
    (asm "heightHolomorphic", [asm "puncturedHeightHolomorphic"]),
    (asm "puncturedHeightHolomorphic",
      [asm "differentiableOn_integral_of_pointwise_deriv_majorant",
       ``hasDerivAt_integral_of_dominated_loc_of_deriv_le])]
  for (name, requiredLinks) in linkList do
    let seen := dependencies name
    for dep in requiredLinks do
      unless seen.contains dep do
        throwError m!"Proof of {name} lost its connection to {dep}."

  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut used : List Name := []
  for (name, info) in owned do
    if info.isAxiom then
      throwError m!"Custom axiom owned by Paper 21: {name}."
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError m!"Unexpected transitive axiom {ax} in {name}."
      unless used.contains ax do
        used := ax :: used
  let union := allowed.filter used.contains
  unless union == allowed do
    throwError m!"Transitive axiom union {union} differs from {allowed}."

  logInfo m!"Paper 21 axiom audit passed."
  logInfo m!"Owned declarations: {owned.length} total, {pubDecl} public, \
    {privDecl} private, {genDecl} generated."
  logInfo m!"Owned theorems: {theorems.length} total, {pubThm} public, \
    {privThm} private, {genThm} generated."
  logInfo m!"Transitive axioms: {union}"
  logInfo m!"Verified {required.length} core public theorems, {contracts.length} analytic \
    contracts returning Prop, and {predicates.length} analytic predicates returning Prop."
  let reached := (dependencies height).toList.countP fun n => env.getModuleIdxFor? n == some owner
  let checkedEdges := linkList.foldl (fun n entry => n + entry.2.length) 0
  logInfo m!"Verified {checkedEdges} proof dependency obligations across {linkList.length} proofs."
  logInfo m!"entireHeightMoment reaches {reached} declarations owned by Paper 21."
  logInfo "Verified height signatures, singleton, unramified lengths, per-long first-Poisson origins, short-profile normalization, signed denominator decomposition at v=4 and v=6, cube cutoff and source range, multiple active dyads at v=30, spectral separation of the 17 and 19 regression, exact index partition, four separately budgeted sums, primitive-level 17 coverage, unramified input at (5, 17) and rejection at (2, 2), exact discrete support vanishing, exact arithmetic trace recombination, Type I zero input and endpoint coverage, isolated Type II sources, unchanged signed traces before spectral grouping, gcd-weighted assembly, long-support regressions, frozen census, and absence of superseded projections and pointwise spectral splits."
  let group (name : Name) : String :=
    let n := privateToUserName name
    let last := n.toString.splitOn "." |>.getLast!
    if analysis.isPrefixOf n then "Analytic interfaces and assembly"
    else if arithmetic.contains last || last.startsWith "invSquare" || last.startsWith "denominator" ||
        last.startsWith "typeIIShortWeight" || last == "typeIILongWeight" then
      "Finite arithmetic and alias bounds"
    else if spectrum.contains last || last.startsWith "raw" || last.startsWith "layerRatio" ||
        (Name.str root "RawSpectralBox").isPrefixOf n ||
        (Name.str root "RawSpectralAdmissible").isPrefixOf n then "Spectrum and normalization"
    else "Residual geometry and budgets"
  for label in ["Residual geometry and budgets", "Spectrum and normalization",
      "Finite arithmetic and alias bounds", "Analytic interfaces and assembly"] do
    let ds := owned.filter fun (n, _) => group n == label
    let ts := theorems.filter fun (n, _) => group n == label
    let (dp, dv, dg) := visibility ds
    let (tp, tv, tg) := visibility ts
    logInfo m!"{label}: declarations {ds.length} ({dp} public, {dv} private, {dg} generated), \
      theorems {ts.length} ({tp} public, {tv} private, {tg} generated)."
