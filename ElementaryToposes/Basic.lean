/-
Standing conventions and the explicit intermediate hypotheses of the library.

An *elementary topos* is, throughout this library, a category `C` with
* finite limits: `[HasFiniteLimits C]`,
* a cartesian monoidal structure with internal homs:
  `[CartesianMonoidalCategory C] [MonoidalClosed C]` (the monoidal products need only be
  canonically isomorphic to the limit products coming from `HasFiniteLimits C`),
* a subobject classifier: `[HasSubobjectClassifier C]`, or an explicit
  `𝒞 : Subobject.Classifier C` where data is needed.

The proofs in this directory use two intermediate results from `ToposPort.LibraryInputs`
(Johnstone, *Elephant* A2.2.9 and A2.3.2–4, Mac Lane–Moerdijk ch. IV).
We state them here as explicit hypotheses.
* finite colimits: `[HasFiniteColimits C]`;
* cartesian closure of every slice: `[SlicesCartesianClosed C]` (defined below).
-/
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

namespace ElementaryToposes

open CategoryTheory Limits

universe v u

/-- **Intermediate hypothesis.** Every slice `Over B` of `C` is cartesian closed, for the stock cartesian
monoidal structure `Over.cartesianMonoidalCategory B` on `Over B` (given by pullbacks).

This is the slice theorem for elementary toposes (Johnstone, *Elephant* A2.3.2–4), proved in
`ToposPort.LibraryInputs` as `ToposPort.elementaryTopos_slicesCartesianClosed`. -/
class SlicesCartesianClosed (C : Type u) [Category.{v} C] [HasPullbacks C] where
  /-- The closed structure on each slice. -/
  closed (B : C) :
    @MonoidalClosed (Over B) _ (Over.cartesianMonoidalCategory B).toMonoidalCategory

/-- The input does not depend on the choice of products in the slices: cartesian closure of the
slices for *any* family of cartesian monoidal structures gives `SlicesCartesianClosed C`
(closedness transports along the identity equivalence, stock `cartesianClosedOfEquiv`). -/
@[instance_reducible]
noncomputable def SlicesCartesianClosed.ofCartesianMonoidal {C : Type u} [Category.{v} C]
    [HasPullbacks C]
    (S : ∀ B : C, CartesianMonoidalCategory (Over B))
    (H : ∀ B : C, @MonoidalClosed (Over B) _ (S B).toMonoidalCategory) :
    SlicesCartesianClosed C where
  closed B :=
    @cartesianClosedOfEquiv (Over B) _ (S B) (Over B) _ (Over.cartesianMonoidalCategory B)
      (CategoryTheory.Equivalence.refl) (H B)

end ElementaryToposes
