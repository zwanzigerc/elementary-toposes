/-
Copyright (c) 2020 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta

Lean 4 adaptation of power preservation by constant slice objects, and
adjoint lifting, from b-mehta/topos/src/power.lean.
-/
import ToposPort.AbstractPowerColimits
import ToposPort.StarProducts
import ToposPort.SubobjectOver
import Mathlib.CategoryTheory.Adjunction.Lifting.Left
import Mathlib.CategoryTheory.Adjunction.Opposites

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
universe v u
namespace ToposPort.AbstractPower
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory
open Opposite
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]
  [HasPowerObjects C]
attribute [local instance] Over.cartesianMonoidalCategory

/-- Inverse image along an isomorphism is an equivalence of subobject types. -/
def subobjectPullbackEquiv {X Y : C} (e : X ≅ Y) : Subobject Y ≃ Subobject X where
  toFun := (Subobject.pullback e.hom).obj
  invFun := (Subobject.pullback e.inv).obj
  left_inv s := by rw [← Subobject.pullback_comp, e.inv_hom_id, Subobject.pullback_id]
  right_inv s := by rw [← Subobject.pullback_comp, e.hom_inv_id, Subobject.pullback_id]

/-- A constant slice power object represents families of subobjects. -/
def powerStarHomEquiv (B A : C) (T : Over B) :
    (T ⟶ (Over.star B).obj (powerObject A)) ≃ Subobject (((Over.star B).obj A) ⊗ T) :=
  ((Over.forgetAdjStar B).homEquiv T (powerObject A)).symm |>.trans
    (powerHomEquiv A T.left) |>.trans
    (subobjectPullbackEquiv (starProductIso B A T)) |>.trans
    (subobjectOverEquiv _).toEquiv.symm

lemma powerStarHomEquiv_apply (B A : C) {T : Over B}
    (g : T ⟶ (Over.star B).obj (powerObject A)) :
    subobjectOverEquiv _ (powerStarHomEquiv B A T g) =
      (Subobject.pullback (starProductIso B A T).hom).obj
        (powerHomEquiv A T.left (((Over.forgetAdjStar B).homEquiv _ _).symm g)) := by
  exact (subobjectOverEquiv _).apply_symm_apply _

lemma powerStarHomEquiv_natural (B A : C) {T T' : Over B} (f : T' ⟶ T)
    (g : T ⟶ (Over.star B).obj (powerObject A)) :
    powerStarHomEquiv B A T' (f ≫ g) =
      (Subobject.pullback (((Over.star B).obj A) ◁ f)).obj (powerStarHomEquiv B A T g) := by
  apply (subobjectOverEquiv _).injective
  rw [powerStarHomEquiv_apply, subobjectOverEquiv_pullback, powerStarHomEquiv_apply,
    (Over.forgetAdjStar B).homEquiv_naturality_left_symm, powerHomEquiv_natural,
    ← Subobject.pullback_comp, ← Subobject.pullback_comp]
  change (Subobject.pullback ((starProductIso B A T').hom ≫ A ◁ f.left)).obj _ = _
  rw [← starProductIso_natural_right]
  rfl

/-- The actual representing property of the constant slice power object. -/
def powerStarRepresentation (B A : C) :
    ((tensorLeft ((Over.star B).obj A)).op ⋙ Subobject.presheaf (Over B)).RepresentableBy
      ((Over.star B).obj (powerObject A)) where
  homEquiv := powerStarHomEquiv B A _
  homEquiv_comp := powerStarHomEquiv_natural B A

lemma powerStarHomEquiv_pre (B : C) {A A' : C} (f : A ⟶ A') {T : Over B}
    (g : T ⟶ (Over.star B).obj (powerObject A')) :
    powerStarHomEquiv B A T (g ≫ (Over.star B).map (powerMap f)) =
      (Subobject.pullback ((Over.star B).map f ▷ T)).obj
        (powerStarHomEquiv B A' T g) := by
  apply (subobjectOverEquiv _).injective
  rw [powerStarHomEquiv_apply, subobjectOverEquiv_pullback, powerStarHomEquiv_apply,
    (Over.forgetAdjStar B).homEquiv_naturality_right_symm, powerHomEquiv_pre,
    ← Subobject.pullback_comp, ← Subobject.pullback_comp,
    ← starProductIso_natural_left]

section Comparison
variable (B : C) [HasPowerObjects (Over B)]

/-- Constant objects preserve power objects. -/
def powerStarIso (A : C) :
    (Over.star B).obj (powerObject A) ≅ powerObject ((Over.star B).obj A) :=
  (powerStarRepresentation B A).uniqueUpToIso
    (HasPowerObjects.representation ((Over.star B).obj A))

lemma powerStarIso_hom (A : C) :
    (powerStarIso B A).hom = powerName (powerStarHomEquiv B A _ (𝟙 _)) := rfl

lemma powerStarIso_hom_fac (A : C) {T : Over B}
    (g : T ⟶ (Over.star B).obj (powerObject A)) :
    powerHomEquiv ((Over.star B).obj A) T (g ≫ (powerStarIso B A).hom) =
      powerStarHomEquiv B A T g := by
  rw [powerStarIso_hom, powerHomEquiv_natural, Equiv.apply_symm_apply,
    ← powerStarHomEquiv_natural, Category.comp_id]

/-- The comparison is natural, hence gives a square of power-object functors. -/
def logicalStar :
    powerFunctor ⋙ Over.star B ≅ (Over.star B).op ⋙ powerFunctor :=
  NatIso.ofComponents (fun A => powerStarIso B A.unop) (by
    intro A A' f
    apply (powerHomEquiv ((Over.star B).obj A'.unop) _).injective
    change powerHomEquiv ((Over.star B).obj A'.unop) _
      ((Over.star B).map (powerMap f.unop) ≫ (powerStarIso B A'.unop).hom) =
      powerHomEquiv ((Over.star B).obj A'.unop) _
        ((powerStarIso B A.unop).hom ≫ powerMap ((Over.star B).map f.unop))
    rw [powerStarIso_hom_fac, powerHomEquiv_pre]
    have h := powerStarIso_hom_fac B A.unop (𝟙 _)
    simp only [Category.id_comp] at h
    rw [h]
    have h' := powerStarHomEquiv_pre B f.unop (𝟙 _)
    simpa only [Category.id_comp] using h')

end Comparison

end ToposPort.AbstractPower
