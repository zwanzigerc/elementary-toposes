/-
Copyright (c) 2020 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta

Lean 4 adaptation of the cartesian-closure and fundamental-theorem arguments
in b-mehta/topos/src/power.lean.
-/
import ToposPort.PowerStar
import ToposPort.FullSlicePower

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
universe v u
namespace ToposPort.AbstractPower
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [HasFiniteLimits C] [HasSubobjectClassifier C] [HasPowerObjects C]
attribute [local instance] Over.cartesianMonoidalCategory

/-- Constant slice objects have a right adjoint, by Paré and adjoint lifting. -/
theorem star_isLeftAdjoint (B : C) : (Over.star B).IsLeftAdjoint := by
  let := SlicePower.hasPowerObjects B
  let := hasSubobjectClassifier_over B
  have : (Over.star B).op.IsRightAdjoint :=
    isRightAdjoint_square_lift_monadic (Over.star B).op powerFunctor powerFunctor (Over.star B)
      (logicalStar B)
  exact ((Adjunction.ofIsRightAdjoint (Over.star B).op).unop.ofNatIsoLeft
    (Functor.opUnopIso (Over.star B))).isLeftAdjoint

/-- Cartesian closure follows from genuine power objects and finite limits. -/
@[instance_reducible]
def monoidalClosedOfPowerObjects : MonoidalClosed C where
  closed B := by
    letI := star_isLeftAdjoint B
    letI : (Over.forget B).IsLeftAdjoint := (Over.forgetAdjStar B).isLeftAdjoint
    let e : Over.star B ⋙ Over.forget B ≅ prod.functor.obj B :=
      NatIso.ofComponents (fun X => Iso.refl _) (by intros; simp)
    letI : (prod.functor.obj B).IsLeftAdjoint := Functor.isLeftAdjoint_of_iso e
    letI : (tensorLeft B).IsLeftAdjoint :=
      Functor.isLeftAdjoint_of_iso (tensorLeftIsoProd B).symm
    exact ⟨(tensorLeft B).rightAdjoint, Adjunction.ofIsLeftAdjoint _⟩

end ToposPort.AbstractPower

namespace ToposPort
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [MonoidalClosed C] [HasSubobjectClassifier C] [HasFiniteLimits C]
attribute [local instance] Over.cartesianMonoidalCategory

/-- The fundamental theorem of elementary toposes: every slice is cartesian closed.
All ingredients are derived from finite limits, cartesian closure and a classifier. -/
@[instance_reducible]
def elementaryTopos_sliceClosed (B : C) : MonoidalClosed (Over B) := by
  letI := AbstractPower.hasPowerObjects_of_cartesianClosed (C := C)
  letI := SlicePower.hasPowerObjects B
  letI := hasSubobjectClassifier_over B
  exact AbstractPower.monoidalClosedOfPowerObjects

end ToposPort
