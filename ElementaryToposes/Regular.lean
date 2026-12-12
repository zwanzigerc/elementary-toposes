/-
Regularity of an elementary topos and stability of epimorphisms under pullback.

Inputs used: universality of colimits (hence `SlicesCartesianClosed C`), and, for the existence of
coequalizers of kernel pairs, `HasFiniteColimits C`.  The classifier is used to pass from regular
epimorphisms to all epimorphisms.

Proof sketch.
* If `e : E ⟶ B` is a coequalizer of `r s : R ⇉ E` and `g : T ⟶ B`, then by universality
  `T ×_B R ⇉ T ×_B E ⟶ T` is a coequalizer; so regular epis are stable under base change.
* A mono which is also epi is invertible (the category is balanced, since every mono is regular
  in the presence of a classifier).  For an epi `k`, the regular factorisation
  `k = e ≫ m` (`Regular.strongEpiMonoFactorisation`) has `m` epi and mono, hence invertible,
  so `k` is regular.
-/
import ElementaryToposes.Universal
import Mathlib.CategoryTheory.RegularCategory.Basic
import Mathlib.CategoryTheory.Subobject.Classifier.Defs
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono

namespace ElementaryToposes

open CategoryTheory Limits

universe v u

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] [SlicesCartesianClosed C]

/-- Regular epimorphisms are stable under base change (uses universality of coequalizers). -/
theorem regularEpi_isStableUnderBaseChange :
    (MorphismProperty.regularEpi C).IsStableUnderBaseChange := by
  constructor
  intro X Y Y' S f g f' g' sq hg
  rw [MorphismProperty.regularEpi_iff] at hg ⊢
  -- `g` is the coequalizer of a pair `R.left, R.right : R.W ⇉ Y`.
  obtain ⟨R⟩ := hg.regularEpi
  -- Pull back the object of relations along `f`: `W' = R.W ×_S X`, where `R.W` lies over `S`
  -- through `R.left ≫ g = R.right ≫ g`.
  let a : pullback (R.left ≫ g) f ⟶ R.W := pullback.fst _ _
  let b : pullback (R.left ≫ g) f ⟶ X := pullback.snd _ _
  have hab : a ≫ R.left ≫ g = b ≫ f := pullback.condition
  -- The two pulled-back relations `l, r : W' ⇉ Y'`, induced through the square `sq`.
  let l : pullback (R.left ≫ g) f ⟶ Y' := sq.lift (a ≫ R.left) b (by rw [Category.assoc, hab])
  let r : pullback (R.left ≫ g) f ⟶ Y' :=
    sq.lift (a ≫ R.right) b (by rw [Category.assoc, ← R.w, hab])
  have hl₁ : l ≫ f' = a ≫ R.left := sq.lift_fst _ _ _
  have hl₂ : l ≫ g' = b := sq.lift_snd _ _ _
  have hr₁ : r ≫ f' = a ≫ R.right := sq.lift_fst _ _ _
  have hr₂ : r ≫ g' = b := sq.lift_snd _ _ _
  have w' : l ≫ g' = r ≫ g' := hl₂.trans hr₂.symm
  -- The comparison map from the pulled-back parallel pair to the original one.
  let α : parallelPair l r ⟶ parallelPair R.left R.right :=
    parallelPairHom l r R.left R.right a f' hl₁ hr₁
  -- The squares over the two objects of the indexing category are pullbacks.
  have h₀ : IsPullback (l ≫ g') a f (R.left ≫ g) := by
    rw [hl₂]
    exact (IsPullback.of_hasPullback (R.left ≫ g) f).flip
  have h₀' : IsPullback (r ≫ g') a f (R.right ≫ g) := by
    rw [← w', ← R.w]
    exact h₀
  have h₁ : IsPullback g' f' f g := sq.flip
  -- `α` is compatible with the two coforks.
  have hα : α ≫ (Cofork.ofπ g R.w).ι = (Cofork.ofπ g' w').ι ≫ (Functor.const _).map f := by
    ext j
    cases j
    · -- over `zero`: `W' ⟶ R.W ⟶ S` against `W' ⟶ Y' ⟶ X ⟶ S`
      change a ≫ R.left ≫ g = (l ≫ g') ≫ f
      rw [hl₂, hab]
    · -- over `one`: the given square
      change f' ≫ g = g' ≫ f
      exact sq.w
  -- `α` is equifibered: its naturality squares are pullbacks, by cancellation of pullbacks.
  have hαe : NatTrans.Equifibered α := by
    rintro _ _ (_ | _ | _)
    · exact IsPullback.of_right h₀ hl₁ h₁
    · exact IsPullback.of_right h₀' hr₁ h₁
    · exact IsPullback.id_horiz _
  -- By universality of the coequalizer, the pulled-back cofork is a coequalizer.
  obtain ⟨hc⟩ := isUniversalColimit R.isColimit (Cofork.ofπ g' w') α f hα hαe (by
    rintro (_ | _)
    · exact h₀
    · exact h₁)
  exact ⟨⟨{ W := _, left := l, right := r, w := w', isColimit := hc }⟩⟩

/-- A regular epimorphism is stable under pullback, stated for an arbitrary pullback square. -/
theorem isRegularEpi_of_isPullback {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (h : IsPullback fst snd f g) [IsRegularEpi g] : IsRegularEpi fst :=
  regularEpi_isStableUnderBaseChange.of_isPullback h.flip (by
    rw [MorphismProperty.regularEpi_iff]; infer_instance)

variable [HasFiniteColimits C]

/-- **An elementary topos is a regular category** (in the sense of `CategoryTheory.Regular`;
uses both inputs: coequalizers of kernel pairs and universality). -/
theorem regular : Regular C where
  hasCoequalizer_of_isKernelPair _ := inferInstance
  regularEpiIsStableUnderBaseChange := regularEpi_isStableUnderBaseChange

/-- An elementary topos has images (from the regular epi–mono factorisations; uses both
inputs); in particular the
stock join on `Subobject X` is available. -/
theorem hasImages : HasImages C := by
  have : Regular C := regular
  infer_instance

variable [HasSubobjectClassifier C]

/-- In an elementary topos every epimorphism is regular (uses both inputs and the classifier). -/
theorem isRegularEpi_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] : IsRegularEpi f := by
  have : Regular C := regular
  -- The regular factorisation `f = e ≫ m`: `e` coequalizes the kernel pair of `f`, `m` is mono.
  have hfac := (Regular.strongEpiMonoFactorisation f).fac
  -- `m` is also epi, since `f` is; the category is balanced (the classifier makes every mono
  -- regular), so `m` is invertible.
  have : Epi (Regular.strongEpiMonoFactorisation f).m := epi_of_epi_fac hfac
  have : IsIso (Regular.strongEpiMonoFactorisation f).m :=
    isIso_of_mono_of_epi (Regular.strongEpiMonoFactorisation f).m
  -- Hence `f` is a regular epi followed by an isomorphism.
  rw [← MorphismProperty.regularEpi_iff, ← hfac]
  exact MorphismProperty.RespectsIso.postcomp _ _ _
    ((MorphismProperty.regularEpi_iff _).2 inferInstance)

/-- In an elementary topos every epimorphism is regular (uses both inputs and the classifier). -/
theorem isRegularEpiCategory : IsRegularEpiCategory C where
  regularEpiOfEpi f _ := isRegularEpi_of_epi f

/-- In an elementary topos every epimorphism is effective (uses both inputs and the classifier). -/
theorem effectiveEpi_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] : EffectiveEpi f := by
  have := isRegularEpi_of_epi f
  infer_instance

/-- **Epimorphisms are stable under pullback** in an elementary topos (uses both inputs and the
classifier). -/
theorem epimorphisms_isStableUnderBaseChange :
    (MorphismProperty.epimorphisms C).IsStableUnderBaseChange := by
  constructor
  intro X Y Y' S f g f' g' sq hg
  rw [MorphismProperty.epimorphisms.iff] at hg ⊢
  -- `g` is a regular epi, hence so is its base change `g'`, which is therefore epi.
  have : IsRegularEpi g := isRegularEpi_of_epi g
  have : IsRegularEpi g' := regularEpi_isStableUnderBaseChange.of_isPullback sq
    ((MorphismProperty.regularEpi_iff _).2 inferInstance)
  exact (IsRegularEpi.getStruct g').epi

/-- **Epimorphisms are stable under pullback**, for an arbitrary pullback square: the edge
opposite an epimorphism is an epimorphism. -/
theorem epi_of_isPullback {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (h : IsPullback fst snd f g) [Epi g] : Epi fst := by
  -- `g` is regular epi, so is its base change `fst`, hence `fst` is epi.
  have : IsRegularEpi g := isRegularEpi_of_epi g
  have : IsRegularEpi fst := isRegularEpi_of_isPullback h
  exact (IsRegularEpi.getStruct fst).epi

/-- Variant of `epi_of_isPullback` for the other projection. -/
theorem epi_snd_of_isPullback {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (h : IsPullback fst snd f g) [Epi f] : Epi snd :=
  epi_of_isPullback h.flip

end ElementaryToposes
