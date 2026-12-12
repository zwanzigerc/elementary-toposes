import ElementaryToposes.DependentProduct

/-!
# Change of base and cartesian closure of slices

For `f : A ⟶ B`, the independent library builds the dependent product `Π_f` from a closed
structure on the single slice `Over B` (`ElementaryToposes.pullbackPiAdjOf`): it is the object
of sections, in `Over B`, of the iterated-slice image.  Hence `Over.pullback f` is a left adjoint
whenever `Over B` is cartesian closed for its stock pullback products.

Conversely, if every change-of-base functor is a left adjoint, every slice is cartesian closed:
in `Over B` the product with `X` is `Σ_{X.hom} ∘ X.hom^*`, a composite of left adjoints.  This
gives the input class `ElementaryToposes.SlicesCartesianClosed` of the library from the
hypothesis that all change-of-base functors are left adjoints, so that the library's results
apply under that hypothesis as well.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

namespace ToposPort

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

attribute [local instance] Over.cartesianMonoidalCategory

/-- If the slice `Over B` is cartesian closed, change of base along any `f : A ⟶ B` is a left
adjoint; its right adjoint is the dependent product `ElementaryToposes.dependentProductOf`. -/
theorem pullback_isLeftAdjoint_of_slice_closed {A B : C} (f : A ⟶ B) [MonoidalClosed (Over B)] :
    (Over.pullback f).IsLeftAdjoint :=
  (ElementaryToposes.pullbackPiAdjOf f inferInstance).isLeftAdjoint

/-- In a slice, the product with `X` (stock pullback products) is the composite of change of
base along `X.hom` with its left adjoint `Σ_{X.hom}`. -/
def tensorLeftIsoMapPullback {B : C} (X : Over B) :
    tensorLeft X ≅ Over.pullback X.hom ⋙ Over.map X.hom :=
  NatIso.ofComponents (fun Y => Over.isoMk (pullbackSymmetry X.hom Y.hom) (by simp)) (by
    intro Y Y' g
    ext
    apply pullback.hom_ext
    · simp
      erw [pullback.lift_fst]
      simp
    · simp
      erw [pullback.lift_snd]
      simp)

/-- If every change-of-base functor is a left adjoint, every slice is cartesian closed for its
stock pullback products: this supplies the slice input of the independent library. -/
@[instance_reducible]
def slicesCartesianClosedOfPullbackAdjoints
    (H : ∀ {A B : C} (f : A ⟶ B), (Over.pullback f).IsLeftAdjoint) :
    ElementaryToposes.SlicesCartesianClosed C where
  closed _ := {
    closed X := by
      have := H X.hom
      have := (Over.mapPullbackAdj X.hom).isLeftAdjoint
      have : (tensorLeft X).IsLeftAdjoint :=
        Functor.isLeftAdjoint_of_iso (tensorLeftIsoMapPullback X).symm
      exact ⟨_, Adjunction.ofIsLeftAdjoint (tensorLeft X)⟩ }

end ToposPort
