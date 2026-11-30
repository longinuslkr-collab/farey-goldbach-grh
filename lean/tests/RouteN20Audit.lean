module

import all FareyGoldbach.TwistedMoment1528
meta import Lean

/-! # Paper 20 whole-module transitive axiom audit -/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let root := `FareyGoldbach.TwistedMoment1528
  let some owner := env.getModuleIdx? root
    | throwError "Paper 20 module is missing from the environment."
  let owned := env.constants.toList.filter fun (name, _) =>
    env.getModuleIdxFor? name == some owner
  let theorems := owned.filter fun (_, info) => info.isTheorem
  let isGenerated (name : Name) := (privateToUserName name).isInternal
  let named := theorems.filter fun (name, _) => !isGenerated name
  let publicTheorems := named.filter fun (name, _) => !isPrivateName name
  let privateTheorems := named.filter fun (name, _) => isPrivateName name
  let generatedTheorems := theorems.filter fun (name, _) => isGenerated name
  let central := ["strictLengthChain", "nonvanishingComparisons", "centralEndpoint",
    "centralRowsNegative", "centralStrictSlack", "centralThreshold", "centralDyadicGeometry",
    "centralForwardPoissonGeometry", "centralBlockExponentBounds", "rationalCentralExponents_cast"]
  let arithmetic := ["centralVaughan", "centralLargestFactor", "centralGcdFactorLeft",
    "centralGcdFactorRight", "displacementDvd", "moebiusGcdMask", "sharpReducedEndpoint",
    "sharpLogSample", "finiteParityOrthogonality", "finiteParityFamilyCount", "parityResidueBalance",
    "finiteSupportCauchySchwarz", "nonvanishingCauchySchwarz", "normalizedNonvanishingBound",
    "nonvanishingBeatsFiveThirteenths", "finiteCompletionCoeffZero",
    "finiteCompletionCoeff_eq_dft", "finiteCompletionCoeff_inversion", "sharpFiniteCompletion",
    "cyclicSummationByParts", "cyclicSummationByPartsBound", "sharpLogWidth",
    "finitePhaseGap"]
  let height := ["localThreshold", "heightENegIff", "heightFourthMomentIdentity",
    "heightElementaryAux", "elementaryRange", "heightLossGeometry", "residualGeometry",
    "residualGapMargin", "spectralRowBounds", "marginStability", "heightEndpoint",
    "heightStrictSlack", "heightStableSlack", "criticalBlock", "criticalBlockNativeGap",
    "residualGeometryWithMargin", "spectralRowBoundsWithMargin", "localVaughanThresholdBounds",
    "residualClearance", "heightStableSlackWithFrequencyPadding", "rationalHeightAux_cast",
    "rationalHeightSpectral_cast"]
  let spectral := ["rawDensityPadded", "rawDiagonalPadded", "rawContinuousPadded",
    "rawSpectralExact", "rawSpectralPadded", "spectralExponentNormalization",
    "spectralMomentNormalization", "spectralMomentFactor", "spectralMomentPadding",
    "spectralScaleFactor", "spectralScaleMomentNormalization"]
  let analytic := ["orientedPhaseDecay", "gammaStripRe", "centralMoment",
    "entireHeightMoment", "envelopeMomentBound", "compactHeightMoment", "singlePieceNonvanishing",
    "singlePieceNonvanishingAtLength", "singlePieceNonvanishingAll", "singlePieceNonvanishingFromCenter", "poissonRemainder_displaced_norm",
    "orientationMeasure", "lowPassFamily", "positiveEnvelopeFamily", "fixedWidth"]
  let analysisNs := Name.str root "Analysis"
  let required := (central ++ arithmetic ++ height ++ spectral).map (Name.str root) ++
    analytic.map (Name.str analysisNs)
  for name in required do
    unless publicTheorems.any (fun (candidate, _) => candidate == name) do
      throwError m!"Missing public Paper 20 theorem {name}."
  let contracts := ["CompactWindow", "EntireWindow", "EntireWindowFamily", "ProductAFESpec",
    "PoissonRemainderSpec", "EasyBlocksSpec", "BalancedCompletionSpec", "RecombinationSpec",
    "FullSpectrumSpec", "WindowTransferSpec", "MainTermKernelSpec", "NonvanishingInputSpec",
    "CentralInputSpec", "HeightInputSpec", "CompactTransferAnalyticSpec", "RowLedger"]
  let rec returnsProp : Expr → Bool
    | .forallE _ _ body _ => returnsProp body
    | .sort .zero => true
    | _ => false
  for component in contracts do
    let name := Name.str analysisNs component
    let some (_, info) := owned.find? (fun (candidate, _) => candidate == name)
      | throwError m!"Missing public Paper 20 contract {name}."
    unless returnsProp info.type do
      throwError m!"Paper 20 contract {name} does not return Prop."
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut used : List Name := []
  for (name, info) in owned do
    if info.isAxiom then
      throwError m!"Paper 20 declares a custom axiom {name}."
    for premise in (← Lean.collectAxioms name) do
      unless allowed.contains premise do
        throwError m!"{name} depends on an unexpected axiom {premise}."
      unless used.contains premise do
        used := premise :: used
  let union := allowed.filter used.contains
  unless union == allowed do
    throwError m!"Paper 20 axiom union {union} does not match {allowed}."
  unless owned.length > 0 ∧ publicTheorems.length > 0 do
    throwError "The audit found no Paper 20 certificate."
  logInfo m!"Paper 20 axiom audit passed: {owned.length} declarations, \
    {publicTheorems.length} public, {privateTheorems.length} private, \
    {generatedTheorems.length} generated theorem constants."
  logInfo m!"Transitive axioms: {union}"
  logInfo m!"Verified {required.length} core public theorems and {contracts.length} analytic contracts."
  let group (name : Name) : String :=
    let n := privateToUserName name
    let last := n.toString.splitOn "." |>.getLast!
    if analysisNs.isPrefixOf n then "Analytic interfaces and assembly"
    else if arithmetic.contains last then "Finite arithmetic and other reductions"
    else if central.contains last || last.startsWith "central" then "Central budgets"
    else if spectral.contains last || last.startsWith "raw" ||
        (Name.str root "RawSpectralBox").isPrefixOf n then "Raw spectrum and normalization"
    else if height.contains last || last.startsWith "height" || last.startsWith "residual" ||
        last.startsWith "criticalBlock" || (Name.str root "ResidualBox").isPrefixOf n then
      "Height geometry and budgets"
    else "Finite arithmetic and other reductions"
  for label in ["Central budgets", "Height geometry and budgets", "Raw spectrum and normalization",
      "Finite arithmetic and other reductions", "Analytic interfaces and assembly"] do
    let count (items : List (Name × ConstantInfo)) :=
      (items.filter fun (name, _) => group name == label).length
    logInfo m!"{label}: {count owned} declarations, {count publicTheorems} public, \
      {count privateTheorems} private, {count generatedTheorems} generated."

