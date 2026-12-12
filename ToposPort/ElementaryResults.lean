import ToposPort.Elementary
import ToposPort.Extensive
import ToposPort.ClosedEqualizers
import ToposPort.ClosedTopos
import ToposPort.VanKampenCube

/-!
# The independent library's results for an elementary topos

Consequences for an elementary topos given only by finite
limits, a cartesian closed monoidal structure and a subobject classifier, with arbitrary object
and hom universes, where the client uses would otherwise leave them implicit.  The two inputs of
the independent library are discharged by the retained power-object development
(`ToposPort/LibraryInputs.lean`): `elementaryTopos_hasFiniteColimits` (Paré's theorem) and
`elementaryTopos_slicesCartesianClosed` (the fundamental theorem).

The remaining statements are already instantiated where the clients use them:

* change of base is a left adjoint: `elementaryTopos_pullback_isLeftAdjoint`;
  epimorphisms are stable under base change: `elementaryTopos_epis_stable_under_base_change`;
  regularity: `elementaryTopos_regular` (`ToposPort/Elementary.lean`);
* universality of colimits in all universes: `elementaryTopos_isUniversalColimit`; pushouts along
  monomorphisms: `elementaryTopos_mono_pushout`, `elementaryTopos_isPullback_of_mono_pushout`;
  disjointness of coproduct inclusions: `isPullback_coprod_initial` (`ToposPort/Adhesive.lean`);
* finitary extensivity and strictness of the initial object: `elementaryTopos_finitaryExtensive`,
  `strictInitialObjects` (`ToposPort/UniversalCoproducts.lean`), monic inclusions
  (`ToposPort/Extensive.lean`);
* the van Kampen upgrade: `elementaryTopos_adhesive` (`ToposPort/VanKampenCube.lean`);
* predicates for the chosen classifier: `ToposPort/ClassifierLogic.lean`;
* the closed complement of a subterminal `P`: truth values above `P` with their factorization
  property, and the classifier with object `omega P` (`ToposPort/ClosedClassifier.lean`); the
  reflection `X ↦ X ⨿_{P × X} P` with unit the coprojection out of `X`
  (`ToposPort/ClosedSubtopos.lean`); finite limits, cartesian closure and classifier of the
  closed complement (`ToposPort/ClosedTopos.lean`);
* the general equalizer/pullback lemma: `isPullback_coequalizer_unop`
  (`ToposPort/CoreflexivePullback.lean`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace ToposPort

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  [HasSubobjectClassifier C] [HasFiniteLimits C]

section DependentProducts

/-- The dependent product along `f` in an elementary topos. -/
def elementaryTopos_dependentProduct {X Y : C} (f : X ⟶ Y) : Over X ⥤ Over Y :=
  letI := elementaryTopos_slicesCartesianClosed (C := C)
  ElementaryToposes.dependentProduct f

/-- In an elementary topos change of base along any `f` is left adjoint to the dependent
product along `f`. -/
def elementaryTopos_pullbackPiAdj {X Y : C} (f : X ⟶ Y) :
    Over.pullback f ⊣ elementaryTopos_dependentProduct f :=
  letI := elementaryTopos_slicesCartesianClosed (C := C)
  ElementaryToposes.pullbackPiAdj f

end DependentProducts

section Colimits

/-- Pushouts in an elementary topos are stable under base change, in cube form. -/
theorem elementaryTopos_isPushout_of_cube {A B X D : C} {m : A ⟶ B} {g : A ⟶ X}
    {i : B ⟶ D} {n : X ⟶ D} (h : IsPushout m g i n)
    {A' B' X' D' : C} {m' : A' ⟶ B'} {g' : A' ⟶ X'} {i' : B' ⟶ D'} {n' : X' ⟶ D'}
    (w' : m' ≫ i' = g' ≫ n') {a : A' ⟶ A} {b : B' ⟶ B} {x : X' ⟶ X} {d : D' ⟶ D}
    (hm : IsPullback m' a b m) (hg : IsPullback g' a x g)
    (hi : IsPullback i' b d i) (hn : IsPullback n' x d n) :
    IsPushout m' g' i' n' :=
  letI := elementaryTopos_slicesCartesianClosed (C := C)
  ElementaryToposes.isPushout_of_cube h w' hm hg hi hn

/-- Binary coproducts in an elementary topos are van Kampen colimits. -/
theorem elementaryTopos_isVanKampenColimit_binaryCofan {X Y : C} {c : BinaryCofan X Y}
    (hc : IsColimit c) : IsVanKampenColimit c :=
  letI := elementaryTopos_hasFiniteColimits (C := C)
  letI := elementaryTopos_slicesCartesianClosed (C := C)
  ElementaryToposes.isVanKampenColimit_of_isColimit_binaryCofan hc

end Colimits

section Epimorphisms

/-- In an elementary topos the edge opposite an epimorphism in a pullback square is an
epimorphism. -/
theorem elementaryTopos_epi_of_isPullback {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) [Epi g] : Epi fst :=
  letI := elementaryTopos_hasFiniteColimits (C := C)
  letI := elementaryTopos_slicesCartesianClosed (C := C)
  ElementaryToposes.epi_of_isPullback h

/-- In an elementary topos every epimorphism is regular. -/
theorem elementaryTopos_isRegularEpi_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] : IsRegularEpi f :=
  letI := elementaryTopos_hasFiniteColimits (C := C)
  letI := elementaryTopos_slicesCartesianClosed (C := C)
  ElementaryToposes.isRegularEpi_of_epi f

/-- In an elementary topos every epimorphism is effective. -/
theorem elementaryTopos_effectiveEpi_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] : EffectiveEpi f :=
  letI := elementaryTopos_hasFiniteColimits (C := C)
  letI := elementaryTopos_slicesCartesianClosed (C := C)
  ElementaryToposes.effectiveEpi_of_epi f

end Epimorphisms

section Closed

/-- **Left exactness of the client closed reflection** in an elementary topos, for every
subterminal `P`; the pushouts are those of the topos. -/
theorem elementaryTopos_functor_preservesFiniteLimits [HasPushouts C] (P : C)
    (hP : IsSubterminal P) : PreservesFiniteLimits (ClosedSubtopos.functor P) :=
  letI : Adhesive C := elementaryTopos_adhesive
  ClosedSubtopos.functor_preservesFiniteLimits P hP

/-- The client closed reflector of an elementary topos, with values in the closed objects, is left
exact. -/
theorem elementaryTopos_reflector_leftExact [HasPushouts C] (P : C) (hP : IsSubterminal P) :
    PreservesFiniteLimits (ClosedSubtopos.reflector P hP) :=
  letI : Adhesive C := elementaryTopos_adhesive
  ClosedSubtopos.reflector_leftExact P hP

end Closed

end ToposPort
