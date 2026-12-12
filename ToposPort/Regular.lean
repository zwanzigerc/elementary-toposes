import ToposPort.PullbackAdjoints
import ElementaryToposes.Regular

/-!
# Stability of epimorphisms and regularity

Both results hold whenever every change-of-base functor is a left adjoint; in an elementary
topos this is the fundamental theorem (`ToposPort/Elementary.lean` discharges it).

* Epimorphisms are stable under base change.  An epimorphism `g` is exactly a morphism whose
  square `g, g, 𝟙, 𝟙` is a pushout.  Every colimit is universal
  (`ElementaryToposes.isUniversalColimit_of_isLeftAdjoint_pullback`, the generic form of the
  library's universality theorem), so this pushout is stable under base change in its cube form
  (`ElementaryToposes.isPushout_of_isUniversalColimit_of_cube`), and the base change of `g` is
  again epic.  No colimits are assumed to exist.
* With finite limits and finite colimits the category is regular: this is
  `ElementaryToposes.regular`, whose slice input is supplied by
  `slicesCartesianClosedOfPullbackAdjoints`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace ToposPort

variable {C : Type u} [Category.{v} C]

/-- If every change-of-base functor is a left adjoint, epimorphisms are stable under pullback. -/
theorem epis_stable_under_base_change [HasPullbacks C] [HasBinaryProducts C]
    [H : ∀ {A B : C} (f : A ⟶ B), (Over.pullback f).IsLeftAdjoint] :
    (MorphismProperty.epimorphisms C).IsStableUnderBaseChange := by
  constructor
  intro X Y Y' S f g f' g' sq hg
  rw [MorphismProperty.epimorphisms.iff] at hg ⊢
  have hpo : IsPushout g g (𝟙 S) (𝟙 S) :=
    IsPushout.of_isColimit (PushoutCocone.isColimitMkIdId g)
  have hu : IsUniversalColimit hpo.cocone :=
    ElementaryToposes.isUniversalColimit_of_isLeftAdjoint_pullback (fun f => H f)
      hpo.isColimit
  have hid : IsPullback (𝟙 X) f f (𝟙 S) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have h' : IsPushout g' g' (𝟙 X) (𝟙 X) :=
    ElementaryToposes.isPushout_of_isUniversalColimit_of_cube hpo hu rfl sq.flip sq.flip hid hid
  exact PushoutCocone.epi_of_isColimitMkIdId g' h'.isColimit

/-- A category with finite limits and finite colimits in which every change-of-base functor is a
left adjoint is regular. -/
theorem regularOfClassifierAndPullbackAdjoints [HasFiniteLimits C] [HasFiniteColimits C]
    [H : ∀ {A B : C} (f : A ⟶ B), (Over.pullback f).IsLeftAdjoint] : Regular C :=
  letI := slicesCartesianClosedOfPullbackAdjoints (C := C) (fun f => H f)
  ElementaryToposes.regular

end ToposPort
