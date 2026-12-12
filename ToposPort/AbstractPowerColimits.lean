/-
Copyright (c) 2020 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta

Lean 4 adaptation of Paré's theorem and its finite-colimit consequence from
b-mehta/topos/src/power.lean (c9032b11789e36038bc841a1e2b486972421b983).
-/
import ToposPort.AbstractPowerImages
import ToposPort.CoreflexivePullback
import Mathlib.CategoryTheory.Monad.Monadicity
import Mathlib.CategoryTheory.Limits.Opposites

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
universe v u w w'
namespace ToposPort.AbstractPower
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalClosed
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [HasFiniteLimits C] [HasPowerObjects C]

/-- Paré's splitting of the power image of a reflexive coequalizer. -/
def powerSplitCoequalizer {A B : Cᵒᵖ} (f g : A ⟶ B) [IsReflexivePair f g]
    :
    IsSplitCoequalizer (powerFunctor.map f) (powerFunctor.map g)
      (powerFunctor.map (coequalizer.π f g)) := by
  letI : IsSplitMono g.unop := IsSplitMono.mk' ⟨(commonSection f g).unop, by
    apply Quiver.Hom.op_inj
    simp⟩
  exact {
    rightSection := powerImage (coequalizer.π f g).unop
    leftSection := powerImage g.unop
    condition := by rw [← Functor.map_comp, ← Functor.map_comp, coequalizer.condition]
    rightSection_π := powerImage_pre _
    leftSection_bottom := powerImage_pre _
    leftSection_top := powerImage_beckChevalley (isPullback_coequalizer_unop f g).flip
  }

/-- The power functor preserves reflexive coequalizers. -/
instance powerPreservesReflexiveCoequalizers :
    Monad.PreservesColimitOfIsReflexivePair (powerFunctor (C := C)) where
  out _ _ f g _ := by
    apply preservesColimit_of_preserves_colimit_cocone (coequalizerIsCoequalizer f g)
    refine (isColimitMapCoconeCoforkEquiv powerFunctor (coequalizer.condition f g)).symm ?_
    exact (powerSplitCoequalizer f g).isCoequalizer

variable [HasSubobjectClassifier C]

/-- Paré's theorem: the contravariant power-object functor is monadic. -/
noncomputable instance powerFunctor_monadic : MonadicRightAdjoint (powerFunctor (C := C)) :=
  Monad.monadicOfHasPreservesReflexiveCoequalizersOfReflectsIsomorphisms powerSelfAdjunction

/-- Once the power functor is monadic, limits in C provide colimits in C. -/
theorem hasColimitsOfShape_of_powerMonadic
    (J : Type w) [Category.{w'} J] [HasLimitsOfShape Jᵒᵖ C] :
    HasColimitsOfShape J C := by
  let := monadicCreatesLimits (powerFunctor (C := C))
  exact ⟨fun F => by
    have : HasLimit F.op := hasLimit_of_created F.op powerFunctor
    exact hasColimit_of_hasLimit_op F⟩

/-- Finite limits, power objects, and a classifier imply finite colimits.
The classifier is used only in the proof of faithfulness. -/
theorem hasFiniteColimits_of_powerObjects : HasFiniteColimits C :=
  ⟨fun J _ _ => hasColimitsOfShape_of_powerMonadic J⟩

end ToposPort.AbstractPower
