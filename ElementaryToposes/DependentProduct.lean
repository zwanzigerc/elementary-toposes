/-
Dependent products: for every `f : X ⟶ Y` the change-of-base functor
`Over.pullback f : Over Y ⥤ Over X` has a right adjoint `dependentProduct f`.

Input used: `SlicesCartesianClosed C` (cartesian closure of slices).  The construction along
`f : X ⟶ Y` uses only the closed structure of the codomain slice `Over Y` (`pullbackPiAdjOf`).

Construction (Johnstone A2.3; Mac Lane–Moerdijk ch. IV): work in `D = Over Y`, let `a = Over.mk f`.
The stock sections adjunction `toOver a ⊣ Over.sections a` in the cartesian closed category `D`,
composed with the iterated slice equivalence `Over a ≌ Over X`, gives a right adjoint to
`toOver a ⋙ iteratedSliceForward`, which agrees with `Over.pullback f`.
-/
import ElementaryToposes.Basic
import Mathlib.CategoryTheory.LocallyCartesianClosed.Sections
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

namespace ElementaryToposes

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe w w' v u

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

namespace DependentProduct

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory
attribute [local instance] ChosenPullbacksAlong.ofHasPullbacksAlong

variable {X Y : C} (f : X ⟶ Y)

lemma toOver_iteratedSliceForward_map_left {Z Z' : Over Y} (g : Z ⟶ Z') :
    ((toOver (Over.mk f) ⋙ (Over.mk f).iteratedSliceForward).map g).left =
      ((Over.pullback f).map g).left := by
  change (g ▷ Over.mk f).left = _
  rw [Over.whiskerRight_left]
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    erw [pullback.lift_fst]
    simp
  · rw [pullback.lift_snd]
    erw [pullback.lift_snd]
    simp

/-- `toOver (Over.mk f)` followed by the iterated slice equivalence is the pullback functor
`Over.pullback f` (componentwise the identity). -/
noncomputable def toOverIteratedSliceIso :
    toOver (Over.mk f) ⋙ (Over.mk f).iteratedSliceForward ≅ Over.pullback f :=
  NatIso.ofComponents (fun Z => Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ pullback.snd _ _ = pullback.snd _ _
      exact Category.id_comp _)) (by
    intro Z Z' g
    ext
    change ((toOver (Over.mk f) ⋙ (Over.mk f).iteratedSliceForward).map g).left ≫ 𝟙 _ =
      𝟙 _ ≫ ((Over.pullback f).map g).left
    rw [Category.comp_id, Category.id_comp, toOver_iteratedSliceForward_map_left])

end DependentProduct

open DependentProduct

section BaseSlice

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory
attribute [local instance] ChosenPullbacksAlong.ofHasPullbacksAlong

variable {X Y : C} (f : X ⟶ Y)
  (hY : @MonoidalClosed (Over Y) _ (Over.cartesianMonoidalCategory Y).toMonoidalCategory)

/-- The dependent product along `f : X ⟶ Y`, built from a closed structure on the codomain slice
`Over Y` alone: the object of sections in `Over Y` of the iterated-slice image. -/
noncomputable def dependentProductOf : Over X ⥤ Over Y :=
  letI := hY
  (Over.mk f).iteratedSliceBackward ⋙ Over.sections (Over.mk f)

/-- **Dependent products from the base slice.** If the slice `Over Y` is cartesian closed, then
change of base along any `f : X ⟶ Y` is left adjoint to `dependentProductOf f hY`. -/
noncomputable def pullbackPiAdjOf : Over.pullback f ⊣ dependentProductOf f hY :=
  letI := hY
  ((Over.toOverSectionsAdj (Over.mk f)).comp
    (Over.iteratedSliceEquiv (Over.mk f)).toAdjunction).ofNatIsoLeft
    (toOverIteratedSliceIso f)

end BaseSlice

variable [SlicesCartesianClosed C]

variable {X Y : C} (f : X ⟶ Y)

/-- The dependent product (pushforward) functor along `f : X ⟶ Y`, the right adjoint of
`Over.pullback f`. -/
noncomputable def dependentProduct : Over X ⥤ Over Y :=
  dependentProductOf f (SlicesCartesianClosed.closed Y)

/-- **Dependent products.** Change of base along any `f` is left adjoint to `dependentProduct f`. -/
noncomputable def pullbackPiAdj : Over.pullback f ⊣ dependentProduct f :=
  pullbackPiAdjOf f (SlicesCartesianClosed.closed Y)

/-- Change of base along any morphism is a left adjoint. -/
theorem isLeftAdjoint_pullback : (Over.pullback f).IsLeftAdjoint :=
  (pullbackPiAdj f).isLeftAdjoint

/-- Transposition for dependent products: maps `f^* Z ⟶ W` over `X` correspond to maps
`Z ⟶ Π_f W` over `Y`, naturally in `Z` and `W`. -/
noncomputable def piHomEquiv (Z : Over Y) (W : Over X) :
    ((Over.pullback f).obj Z ⟶ W) ≃ (Z ⟶ (dependentProduct f).obj W) :=
  (pullbackPiAdj f).homEquiv Z W

/-- Evaluation `f^* (Π_f W) ⟶ W`, the counit of the adjunction. -/
noncomputable def piEval (W : Over X) : (Over.pullback f).obj ((dependentProduct f).obj W) ⟶ W :=
  (pullbackPiAdj f).counit.app W

/-- Change of base along any morphism preserves all colimits that exist, in any universes. -/
theorem preservesColimitsOfSize_pullback :
    PreservesColimitsOfSize.{w, w'} (Over.pullback f) :=
  (pullbackPiAdj f).leftAdjoint_preservesColimits

end ElementaryToposes
