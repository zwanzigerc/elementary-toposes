import ToposPort.UniversalCoproducts
import ToposPort.Adhesive

/-!
# Disjointness of coproducts in an elementary topos

The coproduct inclusions of an elementary topos are monomorphisms
(`ElementaryToposes.mono_inl_of_isColimit`, `ElementaryToposes.mono_inr_of_isColimit`), stated
here for the chosen binary coproducts; their intersection is the initial object
(`isPullback_coprod_initial`, `ToposPort/Adhesive.lean`).  Together with
`elementaryTopos_finitaryExtensive` and `strictInitialObjects`
(`ToposPort/UniversalCoproducts.lean`) this is the extensivity of an elementary topos.  Only finite limits, cartesian closure and a subobject classifier are assumed; the
library's inputs are discharged as in `ToposPort/UniversalCoproducts.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace ToposPort

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  [HasSubobjectClassifier C] [HasFiniteLimits C]

/-- The coproduct inclusions of an elementary topos are monomorphisms. -/
theorem mono_coprod_inl [HasBinaryCoproducts C] (X Y : C) : Mono (coprod.inl : X ⟶ X ⨿ Y) :=
  letI := elementaryTopos_hasFiniteColimits (C := C)
  letI := elementaryTopos_slicesCartesianClosed (C := C)
  ElementaryToposes.mono_inl_of_isColimit (colimit.isColimit (pair X Y))

/-- The coproduct inclusions of an elementary topos are monomorphisms. -/
theorem mono_coprod_inr [HasBinaryCoproducts C] (X Y : C) : Mono (coprod.inr : Y ⟶ X ⨿ Y) :=
  letI := elementaryTopos_hasFiniteColimits (C := C)
  letI := elementaryTopos_slicesCartesianClosed (C := C)
  ElementaryToposes.mono_inr_of_isColimit (colimit.isColimit (pair X Y))

end ToposPort
