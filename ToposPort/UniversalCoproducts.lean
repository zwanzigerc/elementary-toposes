import ToposPort.LibraryInputs
import ToposPort.Regular
import ElementaryToposes.Extensive

/-!
# Universal and disjoint coproducts in an elementary topos

An elementary topos is finitarily extensive: finite coproducts are disjoint and universal.  This
is `ElementaryToposes.finitaryExtensive` of the independent library, with both of its inputs
discharged by the retained power-object development (`elementaryTopos_hasFiniteColimits` and
`elementaryTopos_slicesCartesianClosed`).  The initial object is strict, by universality of the
empty colimit (`ElementaryToposes.hasStrictInitialObjects`).

Only finite limits, cartesian closure and a subobject classifier are assumed.

The import of `ToposPort.Regular` also puts mathlib's regular categories (`CategoryTheory.Regular`)
in scope for the clients of this module, which reason about images in regular categories.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace ToposPort

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  [HasSubobjectClassifier C] [HasFiniteLimits C]

/-- Every elementary topos is finitarily extensive. -/
theorem elementaryTopos_finitaryExtensive : FinitaryExtensive C :=
  letI := elementaryTopos_hasFiniteColimits (C := C)
  letI := elementaryTopos_slicesCartesianClosed (C := C)
  ElementaryToposes.finitaryExtensive

/-- The initial object of an elementary topos is strict. -/
theorem strictInitialObjects : HasStrictInitialObjects C :=
  letI := elementaryTopos_hasFiniteColimits (C := C)
  letI := elementaryTopos_slicesCartesianClosed (C := C)
  ElementaryToposes.hasStrictInitialObjects

end ToposPort
