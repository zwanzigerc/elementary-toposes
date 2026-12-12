import ToposPort.LibraryInputs
import ElementaryToposes.MonoPushout
import ElementaryToposes.Extensive

/-!
# Universality and pushouts along monomorphisms in an elementary topos

These are the inputs of the general van Kampen upgrade (`ToposPort/VanKampen.lean`,
`ToposPort/VanKampenCube.lean`, after Garner and Lack):

* every colimit is universal, i.e. stable under base change;
* in a pushout square along a monomorphism `m : A ⟶ B`, pushed out along any `f : A ⟶ C`, the
  coprojection out of `C` is a monomorphism and the square is a pullback;
* in particular the two coproduct inclusions intersect in the initial object.

They are the results `ElementaryToposes.isUniversalColimit`,
`ElementaryToposes.mono_of_isPushout_of_mono` and
`ElementaryToposes.isPullback_of_isPushout_of_mono` (and, for coproducts,
`ElementaryToposes.isPullback_initial_of_isColimit`) of the independent library, for an
elementary topos, with the library's slice input discharged by the fundamental theorem
(`elementaryTopos_slicesCartesianClosed`).  Only finite limits, cartesian closure and a subobject
classifier are assumed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w' v u

namespace ToposPort

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  [HasSubobjectClassifier C] [HasFiniteLimits C]

/-- Every colimit in an elementary topos, indexed in any universes, is universal: it is stable
under pullback along every morphism into its vertex. -/
theorem elementaryTopos_isUniversalColimit {J : Type w} [Category.{w'} J] {F : J ⥤ C}
    (c : Cocone F) (hc : IsColimit c) : IsUniversalColimit c :=
  letI := elementaryTopos_slicesCartesianClosed (C := C)
  ElementaryToposes.isUniversalColimit hc

/-- In an elementary topos, a mono `f : W ⟶ X` pushed out along any `g : W ⟶ Y` gives a mono
`i : Y ⟶ Z` out of `Y`. -/
theorem elementaryTopos_mono_pushout {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z}
    {i : Y ⟶ Z} (sq : IsPushout f g h i) [Mono f] : Mono i :=
  letI := elementaryTopos_slicesCartesianClosed (C := C)
  ElementaryToposes.mono_of_isPushout_of_mono sq

/-- In an elementary topos, a pushout square along a monomorphism is also a pullback square. -/
theorem elementaryTopos_isPullback_of_mono_pushout {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y}
    {h : X ⟶ Z} {i : Y ⟶ Z} (sq : IsPushout f g h i) [Mono f] : IsPullback f g h i :=
  letI := elementaryTopos_slicesCartesianClosed (C := C)
  ElementaryToposes.isPullback_of_isPushout_of_mono sq

/-- The two coproduct inclusions of an elementary topos intersect in the initial object. -/
theorem isPullback_coprod_initial [HasInitial C] [HasBinaryCoproducts C] (X Y : C) :
    IsPullback (initial.to X) (initial.to Y) (coprod.inl : X ⟶ X ⨿ Y) coprod.inr :=
  letI := elementaryTopos_hasFiniteColimits (C := C)
  letI := elementaryTopos_slicesCartesianClosed (C := C)
  ElementaryToposes.isPullback_initial_of_isColimit (colimit.isColimit (pair X Y))

end ToposPort
