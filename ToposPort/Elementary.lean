import ToposPort.PowerClosed
import ToposPort.PowerColimits
import ToposPort.Regular

/-! # Consequences of the elementary-topos axioms

Finite limits, cartesian closure, and a subobject classifier suffice for all
results here. In particular, regularity and stability of epimorphisms under
pullback are derived conclusions, not additional assumptions.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ToposPort

universe v u
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [MonoidalClosed C] [HasFiniteLimits C] [HasSubobjectClassifier C]

attribute [local instance] Over.cartesianMonoidalCategory

/-- Every pullback functor of an elementary topos has a right adjoint. -/
theorem elementaryTopos_pullback_isLeftAdjoint {A B : C} (f : A ⟶ B) :
    (Over.pullback f).IsLeftAdjoint := by
  let := elementaryTopos_sliceClosed B
  exact pullback_isLeftAdjoint_of_slice_closed f

/-- Epimorphisms in an elementary topos are stable under pullback. -/
theorem elementaryTopos_epis_stable_under_base_change :
    (MorphismProperty.epimorphisms C).IsStableUnderBaseChange := by
  let : ∀ {A B : C} (f : A ⟶ B), (Over.pullback f).IsLeftAdjoint :=
    fun {_ _} f => elementaryTopos_pullback_isLeftAdjoint f
  exact epis_stable_under_base_change

/-- Every elementary topos is a regular category. -/
theorem elementaryTopos_regular : Regular C := by
  let := elementaryTopos_hasFiniteColimits (C := C)
  let : ∀ {A B : C} (f : A ⟶ B), (Over.pullback f).IsLeftAdjoint :=
    fun {_ _} f => elementaryTopos_pullback_isLeftAdjoint f
  exact regularOfClassifierAndPullbackAdjoints

end ToposPort
