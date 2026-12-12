/-
The closed reflection preserves finite products.

Let `P` be a subterminal object of a cartesian closed category with pushouts.  The closed
objects form an exponential ideal (`closedObj_ihom`), so the stock exponential-ideal theorem
(`Limits.PreservesFiniteProducts.of_exponentialIdeal`) shows that the closed reflector preserves
finite products.  In particular the product comparison `L (Y ⊗ Z) ⟶ L Y ⊗ L Z` is invertible, and
it restricts along `η_{Y ⊗ Z}` to `η_Y ⊗ η_Z` and carries `L Δ_Y` to the diagonal of `L Y`.

Hypotheses: `[CartesianMonoidalCategory C] [MonoidalClosed C] [HasPushouts C]` and
`IsSubterminal P` only (in an elementary topos, pushouts come from the input
`HasFiniteColimits C`); neither the slice input nor a classifier is used.
-/
import ElementaryToposes.Closed.Reflector
import Mathlib.CategoryTheory.Monoidal.Closed.Ideal

namespace ElementaryToposes

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  [HasPushouts C] {P : C} (hP : IsSubterminal P)

namespace ClosedSubtopos

omit [HasPushouts C] in
/-- The closed objects form an exponential ideal. -/
theorem exponentialIdeal : ExponentialIdeal (closedObj P).ι :=
  ExponentialIdeal.mk' _ fun B A => ⟨⟨_, closedObj_ihom B.property A⟩, ⟨Iso.refl _⟩⟩

omit [MonoidalClosed C] in
/-- `L Δ_Y` followed by the product comparison `L (Y ⊗ Y) ⟶ L Y ⊗ L Y` is the diagonal of
`L Y`: both of its components are `L (Δ_Y ≫ pr_i) = L (𝟙 Y) = 𝟙`. -/
theorem reflMap_diag_comp_lift (Y : C) :
    reflMap (P := P) (lift (𝟙 Y) (𝟙 Y)) ≫ lift (reflMap (fst Y Y)) (reflMap (snd Y Y)) =
      lift (𝟙 _) (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, lift_fst, ← reflMap_comp, lift_fst, reflMap_id]
  · rw [Category.assoc, lift_snd, lift_snd, ← reflMap_comp, lift_snd, reflMap_id]

omit [MonoidalClosed C] in
/-- The product comparison `L (Y ⊗ Z) ⟶ L Y ⊗ L Z` restricts along `η_{Y ⊗ Z}` to
`η_Y ⊗ η_Z` (naturality of `η` in each component). -/
theorem reflUnit_comp_lift (Y Z : C) :
    reflUnit (P := P) (Y ⊗ Z) ≫ lift (reflMap (fst Y Z)) (reflMap (snd Y Z)) =
      reflUnit Y ⊗ₘ reflUnit Z := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, reflUnit_reflMap, tensorHom_fst]
  · rw [Category.assoc, lift_snd, reflUnit_reflMap, tensorHom_snd]

include hP

/-- **The closed reflector preserves finite products** (exponential ideal argument). -/
theorem preservesFiniteProducts_reflector : PreservesFiniteProducts (closedReflector hP) := by
  let _ : Reflective (closedObj P).ι := closedReflective hP
  have _ : ExponentialIdeal (closedObj P).ι := exponentialIdeal
  let _ : BraidedCategory C := BraidedCategory.ofCartesianMonoidalCategory
  -- the stock `reflector (closedObj P).ι` is `closedReflector hP`, by definition of
  -- `closedReflective hP`
  exact Limits.PreservesFiniteProducts.of_exponentialIdeal (closedObj P).ι

/-- The product comparison `L (Y ⊗ Z) ⟶ L Y ⊗ L Z` is invertible. -/
theorem isIso_lift_reflMap_fst_snd (Y Z : C) :
    IsIso (lift (reflMap (P := P) (fst Y Z)) (reflMap (snd Y Z))) := by
  have := preservesFiniteProducts_reflector hP
  -- the inclusion is a right adjoint, hence preserves (binary) products
  have : PreservesLimitsOfSize.{0, 0} (closedObj P).ι :=
    (reflectorAdj hP).rightAdjoint_preservesLimits
  -- the map in question is, by definition, the product comparison of `closedReflector hP ⋙ ι`
  exact isIso_prodComparison_of_preservesLimit_pair (closedReflector hP ⋙ (closedObj P).ι) Y Z

end ClosedSubtopos

end ElementaryToposes
