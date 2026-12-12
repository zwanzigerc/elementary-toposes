/-
The closed complement is itself an elementary topos.

For subterminal `P`, the full subcategory `ClosedComplement P` of closed objects
* has finite limits (closed objects are closed under all limits, `IsClosedUnderLimitsOfShape`);
* is cartesian closed: for closed `K` the ambient exponential `Y ⟹ K` is closed (exponential
  ideal), so the stock construction `cartesianClosedOfReflective` applies.  The closed structure
  is stated for the cartesian monoidal structure that instance search finds on the full
  subcategory (the stock `CartesianMonoidalCategory.fullSubcategory`, given by ambient products);
* has the explicit subobject classifier `closedClassifier 𝒞 hP` with object `Ω_{≥p}`.

Hypotheses: pushouts (for the reflection), finite limits, cartesian closure, a classifier and
`IsSubterminal P`; neither the slice input nor finite colimits beyond pushouts are used.
-/
import ElementaryToposes.Closed.Products
import ElementaryToposes.Closed.Classifier
import Mathlib.CategoryTheory.Monoidal.Closed.Ideal

namespace ElementaryToposes

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  [HasPushouts C] {P : C} (hP : IsSubterminal P)

namespace ClosedSubtopos

-- Finite limits in the closed complement are created by the inclusion (stock instances).
example [HasFiniteLimits C] : HasFiniteLimits (ClosedComplement P) := inferInstance

/-- **The closed complement is cartesian closed**, for its default cartesian monoidal structure
(ambient products): closed objects form an exponential ideal, so the stock
`cartesianClosedOfReflective` applies. -/
@[instance_reducible]
noncomputable def monoidalClosed : MonoidalClosed (ClosedComplement P) :=
  letI := closedReflective hP
  haveI := exponentialIdeal (P := P)
  cartesianClosedOfReflective (closedObj P).ι

/-- **The closed complement is an elementary topos**: it has finite limits, a cartesian closed
structure, and the explicit subobject classifier with object `Ω_{≥p}`. -/
theorem isElementaryTopos [HasFiniteLimits C] (𝒞 : Subobject.Classifier C) :
    HasFiniteLimits (ClosedComplement P) ∧ Nonempty (MonoidalClosed (ClosedComplement P)) ∧
      HasSubobjectClassifier (ClosedComplement P) ∧
      (closedClassifier 𝒞 hP).Ω.obj = OmegaGe 𝒞 hP :=
  ⟨inferInstance, ⟨monoidalClosed hP⟩, ⟨⟨closedClassifier 𝒞 hP⟩⟩, rfl⟩

end ClosedSubtopos

end ElementaryToposes
