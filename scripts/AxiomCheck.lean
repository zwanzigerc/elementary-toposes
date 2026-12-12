/-
Axiom check: run with `lake env lean scripts/AxiomCheck.lean` after `lake build`.

1. An exhaustive scan: every constant declared in a module of the `ElementaryToposes` library is
   checked with `Lean.collectAxioms`; the scan checks the frozen coverage and fails on any axiom
   outside `propext`, `Classical.choice`, `Quot.sound` (the expected report is an empty list;
   in particular `sorryAx` must not occur).
2. For readability, `#print axioms` for the headline declarations of `ElementaryToposes.Main`.
-/
import ElementaryToposes

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (n, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      if (`ElementaryToposes).isPrefixOf env.header.moduleNames[idx.toNat]! then
        count := count + 1
        let axs ← liftCoreM <| Lean.collectAxioms n
        let extra := axs.filter fun a => !allowed.contains a
        unless extra.isEmpty do
          bad := bad.push (n, extra)
  logInfo m!"Scanned {count} constants from ElementaryToposes modules. \
    Constants using axioms other than propext, Classical.choice, Quot.sound: {bad.toList}"

  unless bad.isEmpty do
    throwError "Forbidden axiom dependencies in ElementaryToposes: {bad.toList}"
  unless count == 345 do
    throwError "Expected 345 constants in this release of ElementaryToposes, scanned {count}"

-- headline declarations (`ElementaryToposes/Main.lean`)
#print axioms ElementaryToposes.Main.equalizer_isPullback_of_retraction
#print axioms ElementaryToposes.Main.coequalizer_isPushout_of_section
#print axioms ElementaryToposes.Main.predicateEquiv
#print axioms ElementaryToposes.Main.predicate_substitution
#print axioms ElementaryToposes.Main.predicate_truth
#print axioms ElementaryToposes.Main.predicate_conj
#print axioms ElementaryToposes.Main.predicate_impl
#print axioms ElementaryToposes.Main.predicate_impl_substitution
#print axioms ElementaryToposes.Main.predicate_forall
#print axioms ElementaryToposes.Main.predicate_forall_substitution
#print axioms ElementaryToposes.Main.predicate_forall_factors
#print axioms ElementaryToposes.Main.predicate_forall_truth
#print axioms ElementaryToposes.Main.closed_truthValues_factorization
#print axioms ElementaryToposes.Main.closedClassifier_object_and_truth
#print axioms ElementaryToposes.Main.closedClassifier_characteristic
#print axioms ElementaryToposes.Main.closedClassifier_unique
#print axioms ElementaryToposes.Main.closedReflection
#print axioms ElementaryToposes.Main.closedReflection_unit
#print axioms ElementaryToposes.Main.closedReflection_preservesFiniteProducts
#print axioms ElementaryToposes.Main.closedComplement_isElementaryTopos
#print axioms ElementaryToposes.Main.closedReflection_initial
#print axioms ElementaryToposes.Main.closedReflection_terminal
#print axioms ElementaryToposes.Main.closed_truthValues_boundary
#print axioms ElementaryToposes.Main.dependentProductAdj
#print axioms ElementaryToposes.Main.pullback_isLeftAdjoint
#print axioms ElementaryToposes.Main.colimit_isUniversal
#print axioms ElementaryToposes.Main.isRegular
#print axioms ElementaryToposes.Main.epi_pullback_stable
#print axioms ElementaryToposes.Main.epi_isRegular_isEffective
#print axioms ElementaryToposes.Main.isFinitaryExtensive
#print axioms ElementaryToposes.Main.coproduct_disjoint
#print axioms ElementaryToposes.Main.mono_isPullback_of_isPushout_of_mono
#print axioms ElementaryToposes.Main.pushout_isUniversal
#print axioms ElementaryToposes.Main.sup_pullback_stable
#print axioms ElementaryToposes.Main.closedReflection_mono
#print axioms ElementaryToposes.Main.closedReflection_diagonal
#print axioms ElementaryToposes.Main.closedReflection_equalizer
#print axioms ElementaryToposes.Main.closedReflection_leftExact
