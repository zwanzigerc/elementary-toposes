/-
Client tests.

* The main results instantiate from the three elementary-topos
  assumptions together with the two explicit inputs, for a category in arbitrary object and hom
  universes `u₁ v₁`: dependent products with transposition and evaluation; universality;
  regularity; regular, effective and pullback-stable epis; pushouts along monos (for an
  arbitrary pushout square and for chosen pushouts) and their base change; extensivity and
  disjoint coproducts; effective unions and their stability; predicates and their connectives;
  the closed classifier (factorization through `Ω_{≥p}`, truth map, classifying maps); the
  closed reflection, equations (1) and (2), the equalizer comparison and left exactness; the
  closed complement as a topos.
* Universality is used for diagrams in further independent universes `u₂ v₂`, for a diagram
  indexed by the topos itself, and for the empty diagram.
* The boundary cases `P` initial / `P` terminal of the closed complement instantiate.
* Projection quantification is reindexed along a non-identity parameter map.
* The predicate interpretation applies to stock presheaf and sheaf toposes with their own
  abstract classifiers (`Presheaf.classifier`, `Sheaf.classifier`), which are not the
  `HasSubobjectClassifier` choice.
-/
import ElementaryToposes.Main
import Mathlib.CategoryTheory.Topos.Sheaf
import Mathlib.CategoryTheory.Sites.CartesianMonoidal

noncomputable section

namespace ElementaryToposes.Tests

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open ElementaryToposes ElementaryToposes.ClosedSubtopos

universe u₁ v₁ u₂ v₂

section Topos

variable {𝓔 : Type u₁} [Category.{v₁} 𝓔] [HasFiniteLimits 𝓔] [CartesianMonoidalCategory 𝓔]
  [MonoidalClosed 𝓔] [HasSubobjectClassifier 𝓔]
  -- the two explicit intermediate hypotheses
  [HasFiniteColimits 𝓔] [SlicesCartesianClosed 𝓔]

/-! Dependent products, with transposition and evaluation. -/

example {X Y : 𝓔} (f : X ⟶ Y) : Over.pullback f ⊣ dependentProduct f := pullbackPiAdj f

example {X Y : 𝓔} (f : X ⟶ Y) (Z : Over Y) (W : Over X) :
    ((Over.pullback f).obj Z ⟶ W) ≃ (Z ⟶ (dependentProduct f).obj W) :=
  piHomEquiv f Z W

example {X Y : 𝓔} (f : X ⟶ Y) (W : Over X) :
    (Over.pullback f).obj ((dependentProduct f).obj W) ⟶ W :=
  piEval f W

/-! Universality in independent universes. -/

example {J : Type u₂} [Category.{v₂} J] {F : J ⥤ 𝓔} {c : Cocone F} (hc : IsColimit c) :
    IsUniversalColimit c :=
  isUniversalColimit hc

example {F : 𝓔 ⥤ 𝓔} {c : Cocone F} (hc : IsColimit c) : IsUniversalColimit c :=
  isUniversalColimit hc

example {F : Discrete PEmpty.{u₂ + 1} ⥤ 𝓔} {c : Cocone F} (hc : IsColimit c) :
    IsUniversalColimit c :=
  isUniversalColimit hc

/-! Regularity, epimorphisms, extensivity. -/

example : Regular 𝓔 := regular

example : IsRegularEpiCategory 𝓔 := isRegularEpiCategory

example {P X Y Z : 𝓔} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) [Epi g] : Epi fst :=
  epi_of_isPullback h

example {X Y : 𝓔} (f : X ⟶ Y) [Epi f] : EffectiveEpi f := effectiveEpi_of_epi f

example : FinitaryExtensive 𝓔 := finitaryExtensive

example {X Y : 𝓔} {c : BinaryCofan X Y} (hc : IsColimit c) :
    Mono c.inl ∧ IsPullback (initial.to X) (initial.to Y) c.inl c.inr :=
  ⟨mono_inl_of_isColimit hc, isPullback_initial_of_isColimit hc⟩

example : HasStrictInitialObjects 𝓔 := hasStrictInitialObjects

/-! Pushouts along monos. -/

example {A B X : 𝓔} (m : A ⟶ B) [Mono m] (g : A ⟶ X) :
    Mono (pushout.inr m g) ∧ IsPullback m g (pushout.inl m g) (pushout.inr m g) ∧
      IsUniversalColimit (IsPushout.of_hasPushout m g).cocone :=
  ElementaryToposes.pushout_along_mono m g

-- an arbitrary pushout square along a mono, and its base change (cube form)
example {A B X D : 𝓔} {m : A ⟶ B} {g : A ⟶ X} {i : B ⟶ D} {n : X ⟶ D}
    (h : IsPushout m g i n) [Mono m] : Mono n ∧ IsPullback m g i n :=
  ⟨mono_of_isPushout_of_mono h, isPullback_of_isPushout_of_mono h⟩

example {A B X D : 𝓔} {m : A ⟶ B} {g : A ⟶ X} {i : B ⟶ D} {n : X ⟶ D} (h : IsPushout m g i n)
    {A' B' X' D' : 𝓔} {m' : A' ⟶ B'} {g' : A' ⟶ X'} {i' : B' ⟶ D'} {n' : X' ⟶ D'}
    (w' : m' ≫ i' = g' ≫ n') {a : A' ⟶ A} {b : B' ⟶ B} {x : X' ⟶ X} {d : D' ⟶ D}
    (hm : IsPullback m' a b m) (hg : IsPullback g' a x g)
    (hi : IsPullback i' b d i) (hn : IsPullback n' x d n) : IsPushout m' g' i' n' :=
  isPushout_of_cube h w' hm hg hi hn

/-! Unions. -/

example {X : 𝓔} (A B S : Subobject X) : union A B ≤ S ↔ A ≤ S ∧ B ≤ S := union_le_iff A B S

example {X Y : 𝓔} (f : Y ⟶ X) (A B : Subobject X) :
    (Subobject.pullback f).obj (union A B) =
      union ((Subobject.pullback f).obj A) ((Subobject.pullback f).obj B) :=
  pullback_union f A B

example : HasImages 𝓔 := hasImages

example {X Y : 𝓔} (f : Y ⟶ X) (A B : Subobject X) :
    haveI := hasImages (C := 𝓔)
    (Subobject.pullback f).obj (A ⊔ B) =
      (Subobject.pullback f).obj A ⊔ (Subobject.pullback f).obj B :=
  haveI := hasImages (C := 𝓔)
  pullback_sup f A B

/-! Predicates in the topos (any classifier), and projection quantification reindexed along a
non-identity map. -/

example (𝒞 : Subobject.Classifier 𝓔) (X : 𝓔) : (X ⟶ 𝒞.Ω) ≃ Subobject X :=
  Predicate.equivSubobject 𝒞 X

example (𝒞 : Subobject.Classifier 𝓔) {X Y : 𝓔} (h : Y ⟶ X) (A B : Subobject X) :
    (Subobject.pullback h).obj (Predicate.himp 𝒞 A B) =
      Predicate.himp 𝒞 ((Subobject.pullback h).obj A) ((Subobject.pullback h).obj B) :=
  Predicate.pullback_himp 𝒞 h A B

example (𝒞 : Subobject.Classifier 𝓔) {D X Z : 𝓔} (R : Subobject (D ⊗ X)) :
    (Subobject.pullback (fst X Z)).obj (Predicate.forallSnd 𝒞 D R) =
      Predicate.forallSnd 𝒞 D ((Subobject.pullback (D ◁ fst X Z)).obj R) :=
  Predicate.pullback_forallSnd 𝒞 (fst X Z) R

example (𝒞 : Subobject.Classifier 𝓔) {D X Z : 𝓔} (r : D ⊗ X ⟶ 𝒞.Ω) :
    fst X Z ≫ curry r ≫ Predicate.all 𝒞 D = Predicate.tru 𝒞 (X ⊗ Z) ↔
      (D ◁ fst X Z) ≫ r = Predicate.tru 𝒞 (D ⊗ (X ⊗ Z)) :=
  Predicate.comp_curry_all_eq_tru_iff 𝒞 r (fst X Z)

/-! The closed complement of the open determined by a subterminal `P`. -/

section Closed

variable {P : 𝓔} (hP : IsSubterminal P)

example : closedReflector hP ⊣ (closedObj P).ι := reflectorAdj hP

example (X : 𝓔) : ((closedReflector hP).obj X).obj = pushout (snd P X) (fst P X) := rfl

example (X : 𝓔) : (reflectorAdj hP).unit.app X = pushout.inl (snd P X) (fst P X) :=
  reflectorAdj_unit_app hP X

example (𝒞 : Subobject.Classifier 𝓔) : (closedClassifier 𝒞 hP).Ω.obj = OmegaGe 𝒞 hP := rfl

example (𝒞 : Subobject.Classifier 𝓔) {T : 𝓔} (φ : T ⟶ 𝒞.Ω) :
    (∃ ψ : T ⟶ OmegaGe 𝒞 hP, ψ ≫ OmegaGe.ι 𝒞 hP = φ) ↔
      haveI := mono_snd hP T
      Subobject.mk (snd P T) ≤ Predicate.sub 𝒞 φ :=
  factors_OmegaGe_iff 𝒞 hP φ

example (𝒞 : Subobject.Classifier 𝓔) :
    (closedClassifier 𝒞 hP).truth.hom ≫ OmegaGe.ι 𝒞 hP = 𝒞.truth :=
  OmegaGe.truth_ι 𝒞 hP

example (𝒞 : Subobject.Classifier 𝓔) {A Z : ClosedComplement P} (m : A ⟶ Z) [Mono m] :
    haveI := mono_hom_of_mono m
    ((closedClassifier 𝒞 hP).χ m).hom ≫ OmegaGe.ι 𝒞 hP = 𝒞.χ m.hom :=
  closedClassifier_χ_hom_ι 𝒞 hP m

example (𝒞 : Subobject.Classifier 𝓔) (𝒞' : Subobject.Classifier (ClosedComplement P)) :
    (closedClassifier 𝒞 hP).Ω ≅ 𝒞'.Ω :=
  closedClassifierIso 𝒞 hP 𝒞'

example (𝒞 : Subobject.Classifier 𝓔) :
    HasFiniteLimits (ClosedComplement P) ∧ Nonempty (MonoidalClosed (ClosedComplement P)) ∧
      HasSubobjectClassifier (ClosedComplement P) ∧
      (closedClassifier 𝒞 hP).Ω.obj = OmegaGe 𝒞 hP :=
  isElementaryTopos hP 𝒞

/-- (1) on a mono. -/
example {A X : 𝓔} (a : A ⟶ X) [Mono a] :
    haveI := mono_reflMap hP a
    haveI := mono_snd hP X
    (Subobject.pullback (reflUnit X)).obj (Subobject.mk (reflMap (P := P) a)) =
        union (Subobject.mk a) (Subobject.mk (snd P X)) ∧
      (Subobject.pullback (reflSect X)).obj (Subobject.mk (reflMap (P := P) a)) = ⊤ :=
  ⟨pullback_reflUnit_mk_reflMap hP a, pullback_reflSect_mk_reflMap hP a⟩

/-- (2) on the diagonal. -/
example (Y : 𝓔) :
    haveI := mono_snd hP (Y ⊗ Y)
    (Subobject.pullback (reflUnit (P := P) Y ⊗ₘ reflUnit Y)).obj
        (Subobject.mk (lift (𝟙 (reflObj (P := P) Y)) (𝟙 _))) =
      union (Subobject.mk (lift (𝟙 Y) (𝟙 Y))) (Subobject.mk (snd P (Y ⊗ Y))) :=
  pullback_tensorHom_reflUnit_diag hP Y

/-- The equalizer comparison over `L X`. -/
example {X Y : 𝓔} (f g : X ⟶ Y) :
    haveI := mono_reflMap hP (equalizer.ι f g)
    Subobject.mk (reflMap (P := P) (equalizer.ι f g)) =
      Subobject.mk (equalizer.ι (reflMap (P := P) f) (reflMap g)) :=
  mk_reflMap_equalizer_ι hP f g

example {X Y : 𝓔} (f g : X ⟶ Y) :
    IsLimit (Fork.ofι (reflMap (P := P) (equalizer.ι f g))
      (by rw [← reflMap_comp, equalizer.condition, reflMap_comp]) :
        Fork (reflMap (P := P) f) (reflMap g)) :=
  isLimitForkReflMap hP f g

example : PreservesFiniteProducts (closedReflector hP) := preservesFiniteProducts_reflector hP

example : PreservesFiniteLimits (closedReflector hP) := preservesFiniteLimits_reflector hP

end Closed

/-! Boundary cases. -/

example {P : 𝓔} (hP0 : IsInitial P) (X : 𝓔) : IsIso (reflUnit (P := P) X) :=
  isIso_reflUnit_of_isInitial hP0 X

example {P : 𝓔} (hP1 : IsTerminal P) (X : 𝓔) : Nonempty (IsTerminal (reflObj (P := P) X)) :=
  isTerminal_reflObj_of_isTerminal hP1 X

example (𝒞 : Subobject.Classifier 𝓔) {P : 𝓔} (hP0 : IsInitial P) :
    IsIso (OmegaGe.ι 𝒞 (isSubterminal_of_isInitial hP0)) :=
  isIso_OmegaGe_ι_of_isInitial 𝒞 hP0 _

example (𝒞 : Subobject.Classifier 𝓔) {P : 𝓔} (hP1 : IsTerminal P) :
    Nonempty (IsTerminal (OmegaGe 𝒞 (isSubterminal_of_isTerminal hP1))) :=
  isTerminal_OmegaGe_of_isTerminal 𝒞 hP1 _

end Topos

/-! The predicate interpretation for stock presheaf and sheaf toposes, with their own abstract
classifiers. -/

section Presheaf

variable (C : Type u₁) [Category.{v₁} C]

example (X : Cᵒᵖ ⥤ Type (max u₁ v₁)) :
    (X ⟶ (Presheaf.classifier C).Ω) ≃ Subobject X :=
  Predicate.equivSubobject (Presheaf.classifier C) X

example {X : Cᵒᵖ ⥤ Type (max u₁ v₁)} (φ ψ : X ⟶ (Presheaf.classifier C).Ω) :
    Predicate.sub (Presheaf.classifier C) (lift φ ψ ≫ Predicate.conj (Presheaf.classifier C)) =
      Predicate.sub (Presheaf.classifier C) φ ⊓ Predicate.sub (Presheaf.classifier C) ψ :=
  Predicate.sub_conj _ φ ψ

end Presheaf

section Sheaf

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)

example (X : Sheaf J (Type (max u₁ v₁))) :
    (X ⟶ (Sheaf.classifier J).Ω) ≃ Subobject X :=
  Predicate.equivSubobject (Sheaf.classifier J) X

example {X : Sheaf J (Type (max u₁ v₁))} (S : Subobject X) (φ ψ : X ⟶ (Sheaf.classifier J).Ω) :
    S ≤ Predicate.sub (Sheaf.classifier J) (lift φ ψ ≫ Predicate.impl (Sheaf.classifier J)) ↔
      S ⊓ Predicate.sub (Sheaf.classifier J) φ ≤ Predicate.sub (Sheaf.classifier J) ψ :=
  Predicate.le_sub_impl_iff _ S φ ψ

end Sheaf

end ElementaryToposes.Tests

end
