# Elementary toposes in Lean 4

An elementary topos has finite limits, is cartesian closed and has a subobject classifier. Starting from these hypotheses, this library proves that every slice is cartesian closed, every existing colimit is universal, and pushouts along monomorphisms are van Kampen squares. It also constructs the closed complement of the open subtopos determined by any subterminal object.

**Bhavik Mehta’s [Lean 3 formalization of elementary topos theory](https://github.com/b-mehta/topos/tree/c9032b11789e36038bc841a1e2b486972421b983)** was a major influence on this work. The power-object development includes adaptations of his Apache-licensed proofs. The Lean 4 code was generated with AI assistance.

We thank the **Lean and mathlib contributors** whose code the proofs and checks use. The [import credits](credits/README.md) name authors by module and link to each source. See also the [acknowledgments](ACKNOWLEDGMENTS.md) and [adaptations and license notices](THIRD_PARTY_NOTICES.md).

## Using the library

```lean
import ElementaryToposes

open CategoryTheory CategoryTheory.Limits

universe u v
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
  [CartesianMonoidalCategory C] [MonoidalClosed C] [HasSubobjectClassifier C]

example : Regular C := ToposPort.elementaryTopos_regular
example : FinitaryExtensive C := ToposPort.elementaryTopos_finitaryExtensive
example : Adhesive C := ToposPort.elementaryTopos_adhesive
```

The two universes are independent. Some results in [ElementaryToposes.Main](ElementaryToposes/Main.lean) take finite colimits or cartesian closure of slices as explicit hypotheses. [ToposPort.LibraryInputs](ToposPort/LibraryInputs.lean) proves both from the three elementary topos axioms. [This example](scripts/ElementaryAssumptions.lean) installs them locally and checks both constructions of the closed reflector.

## Results

| Topic | Where to start |
| --- | --- |
| Power objects, Paré’s theorem and finite colimits | [PowerObjects](ToposPort/PowerObjects.lean) and [PowerColimits](ToposPort/PowerColimits.lean) |
| Cartesian closure of slices and right adjoints to pullback | [PowerClosed](ToposPort/PowerClosed.lean) and [ElementaryResults](ToposPort/ElementaryResults.lean) |
| Regularity, pullback stability of epimorphisms, finite extensivity and universal colimits | [Elementary](ToposPort/Elementary.lean), [Extensive](ToposPort/Extensive.lean) and [Universal](ElementaryToposes/Universal.lean) |
| Effective unions and van Kampen pushouts along monomorphisms | [Unions](ElementaryToposes/Unions.lean) and [VanKampenCube](ToposPort/VanKampenCube.lean) |
| Predicates, substitution, conjunction, implication and universal quantification along projections | [Predicates](ElementaryToposes/Predicates.lean) |
| Descent of complements along epimorphisms and the coproduct decomposition of a complemented subobject | [ComplementedInclusion](ToposPort/ComplementedInclusion.lean) and [ComplementDescent](ToposPort/ComplementDescent.lean) |
| Closed subtoposes and left exactness of the reflector | [Classifier](ElementaryToposes/Closed/Classifier.lean), [LeftExact](ElementaryToposes/Closed/LeftExact.lean) and [ClosedTopos](ToposPort/ClosedTopos.lean) |

For a subterminal $P$, the closed objects are those $X$ for which $P × X → P$ is invertible. The reflector sends $X$ to the pushout of $X ← P × X → P$. The classifier consists of the truth values above the truth value of $P$. This works even when $P$ has no complement in the lattice of subterminals.

The [declaration guide](LIBRARY.md) lists hypotheses of individual results. [Cohesion](https://github.com/zwanzigerc/cohesion) uses this library in the study of locally connected geometric morphisms.

## Build and verify

Install [elan](https://github.com/leanprover/elan), then run the following from the repository root.

```sh
scripts/check.sh --cache
```

[Lean 4.34.1](lean-toolchain) and [mathlib](lake-manifest.json) are pinned. The script fetches the relevant mathlib cache, runs `lake build`, checks examples and axiom dependencies, and replays the library with `leanchecker`. For subsequent runs with dependencies built, use `scripts/check.sh`.

The [package audit](scripts/CheckPackage.lean) checks each declaration in every listed module, including private declarations. It fails on missing modules or axioms beyond `propext`, `Classical.choice` and `Quot.sound`. The [workflow](.github/workflows/lean.yml) runs the same checks on pushes to main and on pull requests.
