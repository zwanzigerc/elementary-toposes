import ElementaryToposes
import ToposPort
import Lean

set_option maxHeartbeats 0
set_option maxRecDepth 10000
open Lean in
run_cmd do
  let env ← getEnv
  let expected : List Name := [
    `ElementaryToposes,
    `ElementaryToposes.Basic,
    `ElementaryToposes.Closed.Boundary,
    `ElementaryToposes.Closed.Classifier,
    `ElementaryToposes.Closed.LeftExact,
    `ElementaryToposes.Closed.Objects,
    `ElementaryToposes.Closed.Products,
    `ElementaryToposes.Closed.ReflectedMono,
    `ElementaryToposes.Closed.Reflector,
    `ElementaryToposes.Closed.Topos,
    `ElementaryToposes.DependentProduct,
    `ElementaryToposes.EqualizerPullback,
    `ElementaryToposes.Extensive,
    `ElementaryToposes.Main,
    `ElementaryToposes.MonoPushout,
    `ElementaryToposes.Predicates,
    `ElementaryToposes.Regular,
    `ElementaryToposes.Tests,
    `ElementaryToposes.Unions,
    `ElementaryToposes.Universal,
    `ToposPort,
    `ToposPort.AbstractPower,
    `ToposPort.AbstractPowerColimits,
    `ToposPort.AbstractPowerImages,
    `ToposPort.Adhesive,
    `ToposPort.ClassifierLogic,
    `ToposPort.ClosedClassifier,
    `ToposPort.ClosedConservativity,
    `ToposPort.ClosedEqualizers,
    `ToposPort.ClosedKernelPair,
    `ToposPort.ClosedLimits,
    `ToposPort.ClosedLocalMaps,
    `ToposPort.ClosedSubtopos,
    `ToposPort.ClosedTopos,
    `ToposPort.ComplementDescent,
    `ToposPort.ComplementedInclusion,
    `ToposPort.CoreflexivePullback,
    `ToposPort.DoublePushout,
    `ToposPort.Elementary,
    `ToposPort.ElementaryResults,
    `ToposPort.Extensive,
    `ToposPort.FullSlicePower,
    `ToposPort.Heyting,
    `ToposPort.LibraryInputs,
    `ToposPort.PowerClosed,
    `ToposPort.PowerColimits,
    `ToposPort.PowerImages,
    `ToposPort.PowerObjects,
    `ToposPort.PowerStar,
    `ToposPort.PullbackAdjoints,
    `ToposPort.Regular,
    `ToposPort.SliceClassifier,
    `ToposPort.SliceClosed,
    `ToposPort.StarProducts,
    `ToposPort.SubobjectOver,
    `ToposPort.SubobjectQuantification,
    `ToposPort.SubterminalSlice,
    `ToposPort.UniversalCoproducts,
    `ToposPort.VanKampen,
    `ToposPort.VanKampenCube]
  for name in expected do
    unless env.header.moduleNames.contains name do
      throwError "Missing module {name}"
  let mut count : Nat := 0
  let mut modules : Nat := 0
  let mut used : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless [`ElementaryToposes, `ToposPort].any (fun k => k.isPrefixOf mod) do continue
    modules := modules + 1
    logInfo m!"{mod} has {data.constNames.size} declarations"
    for name in data.constNames do
      count := count + 1
      for axName in ← collectAxioms name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains axName do
          throwError "{name} depends on {axName}"
        used := used.insert axName
  unless modules == expected.length do throwError "Unexpected module coverage: {modules}"
  if count == 0 then throwError "No library declarations found"
  logInfo m!"Checked {count} declarations in {modules} modules using {used.toList}"

#print axioms ToposPort.elementaryTopos_adhesive
#print axioms ToposPort.elementaryTopos_finitaryExtensive
#print axioms ToposPort.elementaryTopos_regular
#print axioms ToposPort.elementaryTopos_pullback_isLeftAdjoint
