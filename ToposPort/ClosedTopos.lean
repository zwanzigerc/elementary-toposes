/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ToposPort.ClosedLimits
import ToposPort.ClosedClassifier
import ToposPort.PowerColimits

/-!
# The closed complement is an elementary topos

Finite limits, cartesian closure and a subobject classifier for the closed
category are derived from the corresponding ambient elementary-topos axioms.
Pushouts used to construct the reflection follow from Paré's theorem.
No adhesivity or left-exactness assumption on the reflector is needed here.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u
namespace ToposPort.ClosedSubtopos

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
  [CartesianMonoidalCategory C] [MonoidalClosed C] [HasSubobjectClassifier C]
variable (P : C) (hP : IsSubterminal P)

include hP in
/-- The closed complement has finite limits, inherited from the ambient category. -/
theorem closed_hasFiniteLimits : HasFiniteLimits (ClosedObjects P) := by
  let := elementaryTopos_hasFiniteColimits (C := C)
  let := reflective P hP
  exact ⟨fun _ _ _ => hasLimitsOfShape_of_reflective (inclusion P)⟩

/-- Finite products for the closed elementary topos, with no extra colimit assumptions. -/
@[instance_reducible]
def elementaryClosedCartesianMonoidalCategory : CartesianMonoidalCategory (ClosedObjects P) := by
  let := elementaryTopos_hasFiniteColimits (C := C)
  exact closedCartesianMonoidalCategory P hP

/-- Cartesian closure for the closed elementary topos. -/
@[instance_reducible]
def elementaryClosedMonoidalClosed :
    letI := elementaryClosedCartesianMonoidalCategory P hP
    MonoidalClosed (ClosedObjects P) := by
  let := elementaryTopos_hasFiniteColimits (C := C)
  exact closedMonoidalClosed P hP

include hP in
/-- The closed complement has a classifier, with no extra colimit assumptions. -/
theorem elementaryClosedClassifier : HasSubobjectClassifier (ClosedObjects P) := by
  let := elementaryTopos_hasFiniteColimits (C := C)
  exact closed_hasSubobjectClassifier P hP

end ToposPort.ClosedSubtopos
