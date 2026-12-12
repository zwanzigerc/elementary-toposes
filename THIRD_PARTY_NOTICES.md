# Third-party sources and credits

## Bhavik Mehta’s Lean 3 work

We gratefully acknowledge **Bhavik Mehta**. His [elementary topos library](https://github.com/b-mehta/topos/tree/c9032b11789e36038bc841a1e2b486972421b983) made an important contribution to the project. The earlier version used adaptations of his proofs. See [Acknowledgments](ACKNOWLEDGMENTS.md) for how that work informed this version.

[Mehta’s power-object file](https://github.com/b-mehta/topos/blob/c9032b11789e36038bc841a1e2b486972421b983/src/power.lean#L1-L5), copyright © 2020 Bhavik Mehta, bears an express Apache License 2.0 notice. The [full license text](ToposPort/LICENSE) and file-specific credits accompany the retained adaptations. These are the Lean 4 modules for power objects, images, Paré's theorem and finite colimits, slice powers, the constant-object functor and cartesian closure of slices.

| Retained modules | Relation to the source |
| --- | --- |
| [`PowerObjects`](ToposPort/PowerObjects.lean), [`PowerImages`](ToposPort/PowerImages.lean), [`PowerColimits`](ToposPort/PowerColimits.lean) | The concrete power-object construction, its image calculation and Paré’s argument |
| [`AbstractPower`](ToposPort/AbstractPower.lean), [`AbstractPowerImages`](ToposPort/AbstractPowerImages.lean), [`AbstractPowerColimits`](ToposPort/AbstractPowerColimits.lean) | The corresponding proofs with given power objects |
| [`PowerStar`](ToposPort/PowerStar.lean), [`PowerClosed`](ToposPort/PowerClosed.lean), [`FullSlicePower`](ToposPort/FullSlicePower.lean) | Power preservation, adjoint lifting, cartesian closure and the slice-power equalizer construction |

These adaptations use Lean 4 and the current mathlib interfaces. Accompanying modules have their own source headers. The notice in the power-object source has not been applied to unrelated files in Mehta’s repository.

[ClosedLimits](ToposPort/ClosedLimits.lean) and [ClosedSubtopos](ToposPort/ClosedSubtopos.lean) acknowledge Mehta’s [sheaf development](https://github.com/b-mehta/topos/blob/c9032b11789e36038bc841a1e2b486972421b983/src/sheaf.lean). Here the proofs construct the particular closed reflection directly and apply the exponential-ideal theorem from mathlib. Mehta’s general sheafification implementation is absent.

[SliceClassifier](ToposPort/SliceClassifier.lean) credits Mehta’s topos library for the surrounding slice construction. Its proof uses mathlib’s classifier and pullback interfaces.

## Code from the cohesion project

This library grew out of Colin Zwanziger’s [cohesion project](https://github.com/zwanzigerc/cohesion/tree/11a4f489035cee8e37bba93c72139402bba4059e). Sixteen files in [the earlier public tree](https://github.com/zwanzigerc/cohesion/tree/11a4f489035cee8e37bba93c72139402bba4059e/lean/ToposPort) were transferred unchanged. These include five of the power-object adaptations credited above. A further eleven files came from the same project, including the other four adaptations. The coproduct-summand definition was extracted into its own module.

| Origin | Files in this repository |
| --- | --- |
| Earlier public cohesion code, apart from the power-object files | [ClosedConservativity](ToposPort/ClosedConservativity.lean), [ClosedKernelPair](ToposPort/ClosedKernelPair.lean), [ClosedLimits](ToposPort/ClosedLimits.lean), [ClosedLocalMaps](ToposPort/ClosedLocalMaps.lean), [ClosedSubtopos](ToposPort/ClosedSubtopos.lean), [DoublePushout](ToposPort/DoublePushout.lean), [SliceClassifier](ToposPort/SliceClassifier.lean), [SliceClosed](ToposPort/SliceClosed.lean), [StarProducts](ToposPort/StarProducts.lean), [SubobjectOver](ToposPort/SubobjectOver.lean), [SubterminalSlice](ToposPort/SubterminalSlice.lean) |
| Further cohesion code, apart from the power-object files | [ClosedTopos](ToposPort/ClosedTopos.lean), [ComplementDescent](ToposPort/ComplementDescent.lean), [Elementary](ToposPort/Elementary.lean), [Heyting](ToposPort/Heyting.lean), [SubobjectQuantification](ToposPort/SubobjectQuantification.lean), [VanKampen](ToposPort/VanKampen.lean), [VanKampenCube](ToposPort/VanKampenCube.lean) |
| [Coproduct-summand definition in Positive.BooleanBase](https://github.com/zwanzigerc/cohesion/blob/11a4f489035cee8e37bba93c72139402bba4059e/lean/Positive/BooleanBase.lean#L27-L29) | [ComplementedInclusion](ToposPort/ComplementedInclusion.lean) moves the definition to the `ToposPort` namespace. [ComplementDescent](ToposPort/ComplementDescent.lean) now uses it directly. |

[ClosedTopos](ToposPort/ClosedTopos.lean) retains Colin Zwanziger’s copyright notice. Files with Apache 2.0 notices retain their headers and the accompanying [license](ToposPort/LICENSE). The [acknowledgments](ACKNOWLEDGMENTS.md) explain how the new proofs in [ElementaryToposes](ElementaryToposes) were developed. Eleven further modules in `ToposPort` connect those proofs with the power-object results and the earlier application interfaces.

## Imported libraries and tools

The [import credits](credits/README.md) identify the authors named in the source headers, the importing files, and the pinned package revisions and licenses. The [module index](credits/modules.tsv) includes transitive imports. We thank the contributors to each project, including those whose names do not appear in the headers.

The [verification workflow](.github/workflows/lean.yml) uses the checkout and checksum pattern from [cohesion’s workflow](https://github.com/zwanzigerc/cohesion/blob/11a4f489035cee8e37bba93c72139402bba4059e/.github/workflows/check.yml), [actions/checkout by GitHub, Inc. and contributors](https://github.com/actions/checkout/blob/3d3c42e5aac5ba805825da76410c181273ba90b1/LICENSE) (MIT), and [elan](https://github.com/leanprover/elan/blob/v4.5.0/LICENSE) (Apache 2.0). The cache and build commands use Lean’s Lake and mathlib’s cache tool. The credits generator uses Python’s standard library.

* [Lean 4.34.1](https://github.com/leanprover/lean4/tree/v4.34.1) and [mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) supply the checker and library interfaces. Lake fetches the dependencies recorded in the [manifest](lake-manifest.json). See also [mathlib’s Apache 2.0 license](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/LICENSE).

## Mathematical references

* For the elementary topos results, see P. T. Johnstone, *Sketches of an Elephant*, A1.4, A1.6, A2.2–A2.4 and A4.4–A4.5, and S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, chapters IV–V.
* The van Kampen proof in [VanKampen](ToposPort/VanKampen.lean) and [VanKampenCube](ToposPort/VanKampenCube.lean) follows Richard Garner and Stephen Lack, [On the axioms for adhesive and quasiadhesive categories](https://arxiv.org/abs/1108.2934), Lemma 2.2 and Proposition 3.1.
* For related arguments see Stephen Lack, [An embedding theorem for adhesive categories](https://arxiv.org/abs/1103.0600), Theorem 3.1, and Peter F. Faul, Graham Manuell and José Siqueira, [Artin glueings of toposes as adjoint split extensions](https://arxiv.org/abs/2012.04963), §2.2.
