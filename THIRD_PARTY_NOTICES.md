# Third-party sources and credits

## Bhavik Mehta’s Lean 3 work

We gratefully acknowledge **Bhavik Mehta**. His [elementary topos library](https://github.com/b-mehta/topos/tree/c9032b11789e36038bc841a1e2b486972421b983) made an important contribution to the project. The earlier version used adaptations of his proofs. See [Acknowledgments](ACKNOWLEDGMENTS.md) for how that work informed this version.

[Mehta’s power-object file](https://github.com/b-mehta/topos/blob/c9032b11789e36038bc841a1e2b486972421b983/src/power.lean#L1-L5), copyright © 2020 Bhavik Mehta, bears an express Apache License 2.0 notice. The [full license text](ToposPort/LICENSE) and file-specific credits accompany the retained adaptations. These are the Lean 4 modules for power objects, images, Paré's theorem and finite colimits, slice powers, the constant-object functor and cartesian closure of slices.

| Retained modules | Relation to the source |
| --- | --- |
| `PowerObjects`, `PowerImages`, `PowerColimits` | The concrete power-object construction, its image calculation and Paré’s argument |
| `AbstractPower`, `AbstractPowerImages`, `AbstractPowerColimits` | The corresponding proofs with given power objects |
| `PowerStar`, `PowerClosed`, `FullSlicePower` | Power preservation, adjoint lifting, cartesian closure and the slice-power equalizer construction |

These adaptations use Lean 4 and the current mathlib interfaces. Accompanying modules have their own source headers. The notice in the power-object source has not been applied to unrelated files in Mehta’s repository.

[ClosedLimits](ToposPort/ClosedLimits.lean) and [ClosedSubtopos](ToposPort/ClosedSubtopos.lean) acknowledge Mehta’s [sheaf development](https://github.com/b-mehta/topos/blob/c9032b11789e36038bc841a1e2b486972421b983/src/sheaf.lean). Here the proofs construct the particular closed reflection directly and apply the exponential-ideal theorem from mathlib. Mehta’s general sheafification implementation is absent.

## Libraries and mathematical references

* [Lean 4.34.1](https://github.com/leanprover/lean4/tree/v4.34.1) and [mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) supply the checker and library interfaces. Lake fetches the dependencies recorded in the [manifest](lake-manifest.json). See also [mathlib’s Apache 2.0 license](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/LICENSE).
* For the elementary topos results, see P. T. Johnstone, *Sketches of an Elephant*, A1.4, A1.6, A2.2–A2.4 and A4.4–A4.5, and S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, chapters IV–V.
* The van Kampen proof in [VanKampen](ToposPort/VanKampen.lean) and [VanKampenCube](ToposPort/VanKampenCube.lean) follows Richard Garner and Stephen Lack, [On the axioms for adhesive and quasiadhesive categories](https://arxiv.org/abs/1108.2934), Lemma 2.2 and Proposition 3.1.
